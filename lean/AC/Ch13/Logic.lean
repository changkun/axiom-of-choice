import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import AC.Ch07.Logic
import AC.Ch13.Coloring

/-!
# 定理 13.7 的正文证明：紧致性定理

本文件的一阶逻辑建立在 Foundation 上，与第 0.1 节和第 7 章的 `AC.Ch07.Logic` 相同。Foundation
和 Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean 没有检查选择公理的
使用。紧致性定理（定理 0.1.5）是显式假设 `AC.Ch07.CompactnessTheorem`。

照正文的证明：语言 `colLang X k` 有每个 `x ∈ X` 的常元 `e_x` 和一元关系符号 `P_i`
（`i < k`），以及等号。理论 `colTheory G k` 由两类句子组成：`P_0(e_x) ∨ ⋯ ∨ P_{k-1}(e_x)`，
以及对每个满足 `{x, y} ∈ E` 的有序对 `(x, y)` 和每个 `i`，`¬(P_i(e_x) ∧ P_i(e_y))`。
有限子集的模型以 `X` 为论域，`P_i` 解释为 `W` 中颜色为 `i` 的顶点，`X \ W` 放进 `P_0`。
-/

namespace AC.Ch13

open FFL FFL.FirstOrder SimpleGraph

universe u

/-- 定理 13.7 的证明中语言的函数符号：每个 `x ∈ X` 有一个常元 `e_x`。 -/
inductive ColFunc (X : Type u) : ℕ → Type u
  | const : X → ColFunc X 0

/-- 定理 13.7 的证明中语言的关系符号：等号和一元关系符号 `P_i`，`i < k`。 -/
inductive ColRel (k : ℕ) : ℕ → Type u
  | eq : ColRel k 2
  | col : Fin k → ColRel k 1

/-- 定理 13.7 的证明中的语言 `L`。 -/
def colLang (X : Type u) (k : ℕ) : Language.{u} := ⟨ColFunc X, ColRel.{u} k⟩

/-- 定理 13.7 的证明：`colLang X k` 的等号是 `ColRel.eq`。 -/
instance (X : Type u) (k : ℕ) : (colLang X k).Eq := ⟨ColRel.eq⟩

/-- 定理 13.7 的证明：常元 `e_x`。 -/
def colConst {X : Type u} {k : ℕ} (x : X) : Semiterm (colLang X k) Empty 0 :=
  Semiterm.func (L := colLang X k) (ColFunc.const x) ![]

/-- 定理 13.7 的证明：句子 `P_i(e_x)`，读作"`x` 的颜色是 `i`"。 -/
def colP {X : Type u} {k : ℕ} (i : Fin k) (x : X) : Sentence (colLang X k) :=
  Semiformula.rel (L := colLang X k) (ColRel.col i : (colLang X k).Rel 1) ![colConst x]

/-- 定理 13.7 的证明：理论 `T` 的两类句子。 -/
def colTheory {X : Type u} (G : SimpleGraph X) (k : ℕ) : Theory (colLang X k) :=
  {σ | (∃ x, σ = (List.finRange k).disj' fun i => colP i x) ∨
    ∃ x y i, G.Adj x y ∧ σ = ∼(colP i x ⋏ colP i y)}

/-- 定理 13.7 的证明：论域为 `X`，`e_x` 解释为 `x`，`P_i` 解释为 `{x | Q i x}`。 -/
@[instance_reducible]
def colStructure {X : Type u} {k : ℕ} (Q : Fin k → X → Prop) :
    Tarski.Structure (colLang X k) X where
  func := fun _ f _ => match f with
    | ColFunc.const x => x
  rel := fun _ r v => match r with
    | ColRel.eq => v 0 = v 1
    | ColRel.col i => Q i (v 0)

/-- 定理 13.7 的证明：结构 `colStructure Q` 把等号解释为相等。 -/
theorem colStructure_eq {X : Type u} {k : ℕ} (Q : Fin k → X → Prop) :
    @Tarski.Structure.Eq (colLang X k) X (colStructure Q) _ := by
  let _ := colStructure Q
  refine ⟨fun a b => ?_⟩
  simp only [Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq]
  exact Iff.rfl

/-- 定理 13.7 的证明：在 `colStructure Q` 中，`P_i(e_x)` 成立当且仅当 `Q i x`。 -/
theorem colStructure_models_colP {X : Type u} [Nonempty X] {k : ℕ} (Q : Fin k → X → Prop)
    (i : Fin k) (x : X) : (colStructure Q).toStruc ⊧ colP i x ↔ Q i x :=
  Iff.rfl

/-- 定理 13.7（正文的证明）：设紧致性定理（定理 0.1.5）成立，`k` 是正整数，`G` 是图。如果 `G`
的每个有限子图都可以 `k` 着色，那么 `G` 可以 `k` 着色。 -/
theorem deBruijnErdos_of_compactness (hC : Ch07.CompactnessTheorem.{u}) {k : ℕ} (hk : 0 < k)
    {X : Type u} (G : SimpleGraph X)
    (h : ∀ H : G.Subgraph, H.verts.Finite → H.coe.Colorable k) : G.Colorable k := by
  classical
  -- `X = ∅` 时无需证明。设 `X` 非空。
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨Coloring.mk (fun x => (hX.false x).elim) fun {x} => (hX.false x).elim⟩
  -- `T` 的每个有限子集 `Δ` 有模型。
  have hfin : ∀ Δ : Finset (Sentence (colLang X k)), ↑Δ ⊆ colTheory G k →
      ∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure (colLang X k) M)
        (_ : Tarski.Structure.Eq (colLang X k) M),
          M↓[colLang X k] ⊧* (Δ : Theory (colLang X k)) := by
    intro Δ hΔ
    -- `W`：`Δ` 中出现的常元 `e_x` 的 `x`。
    let pts : Sentence (colLang X k) → Finset X := fun σ =>
      (if h1 : ∃ x, σ = (List.finRange k).disj' fun i => colP i x then {h1.choose} else ∅) ∪
      (if h2 : ∃ x y i, G.Adj x y ∧ σ = ∼(colP i x ⋏ colP i y) then
        {h2.choose, h2.choose_spec.choose} else ∅)
    let W : Finset X := Δ.biUnion pts
    -- `G` 在 `W` 上的子图有 `k` 着色 `d`。
    obtain ⟨d, hd⟩ := exists_coloring_on (G := G) hk (↑W) (h _ W.finite_toSet)
    -- `P_i` 解释为 `{x ∈ W | d x = i}`，`X \ W` 全部放进 `P_0`。
    let Q : Fin k → X → Prop := fun i x => (x ∈ W ∧ d x = i) ∨ (x ∉ W ∧ i = ⟨0, hk⟩)
    refine ⟨X, hX, colStructure Q, colStructure_eq Q, ⟨fun σ hσ => ?_⟩⟩
    show (colStructure Q).toStruc ⊧ σ
    have hσW : ∀ x ∈ pts σ, x ∈ W := fun x hx => Finset.mem_biUnion.2 ⟨σ, hσ, hx⟩
    rcases hΔ hσ with h1 | h2
    · -- 第 1 类句子：`x ∈ W` 时 `P_{d x}(e_x)` 成立，否则 `P_0(e_x)` 成立。
      have hσ' := h1.choose_spec
      rw [hσ', Semantics.models_list_disj']
      by_cases hxW : h1.choose ∈ W
      · exact ⟨d h1.choose, List.mem_finRange _, Or.inl ⟨hxW, rfl⟩⟩
      · exact ⟨⟨0, hk⟩, List.mem_finRange _, Or.inr ⟨hxW, rfl⟩⟩
    · -- 第 2 类句子：边的两端都在 `W` 中，`d` 在它们处的值不同。
      obtain ⟨hadj, hσ'⟩ := h2.choose_spec.choose_spec.choose_spec
      have h2mem : h2.choose ∈ pts σ ∧ h2.choose_spec.choose ∈ pts σ := by
        constructor <;> refine Finset.mem_union_right _ ?_ <;> rw [dite_eq_left h2] <;> simp
      have hx : h2.choose ∈ W := hσW _ h2mem.1
      have hy : h2.choose_spec.choose ∈ W := hσW _ h2mem.2
      rw [hσ']
      simp only [models_iff, LogicalConnective.HomClass.map_neg,
        LogicalConnective.HomClass.map_and]
      rintro ⟨hPx, hPy⟩
      change Q _ _ at hPx
      change Q _ _ at hPy
      rcases hPx with ⟨-, hdx⟩ | ⟨hxW, -⟩
      · rcases hPy with ⟨-, hdy⟩ | ⟨hyW, -⟩
        · exact hd _ hx _ hy hadj (hdx.trans hdy.symm)
        · exact hyW hy
      · exact hxW hx
  -- 紧致性定理只用在这一步：`T` 有模型 `𝓝`。
  obtain ⟨M, _, _, _, hM⟩ := hC (colLang X k) (colTheory G k) hfin
  have hT : ∀ σ ∈ colTheory G k, M↓[colLang X k] ⊧ σ := fun σ hσ => hM.models_set hσ
  -- 由第 1 类句子，每个 `x` 有使 `𝓝 ⊧ P_i(e_x)` 的 `i`；`c x` 是其中最小的一个。
  have hex : ∀ x, ∃ i, M↓[colLang X k] ⊧ colP i x := by
    intro x
    have := hT _ (Or.inl ⟨x, rfl⟩)
    rw [Semantics.models_list_disj'] at this
    obtain ⟨i, -, hi⟩ := this
    exact ⟨i, hi⟩
  let c : X → Fin k := fun x => wellFounded_lt.min {i | M↓[colLang X k] ⊧ colP i x} (hex x)
  have hc : ∀ x, M↓[colLang X k] ⊧ colP (c x) x := fun x =>
    wellFounded_lt.min_mem {i | M↓[colLang X k] ⊧ colP i x} (hex x)
  -- 由第 2 类句子，相邻的顶点颜色不同。
  refine ⟨Coloring.mk c fun {x y} hxy hcxy => ?_⟩
  have := hT _ (Or.inr ⟨x, y, c x, hxy, rfl⟩)
  simp only [models_iff, LogicalConnective.HomClass.map_neg,
    LogicalConnective.HomClass.map_and] at this
  exact this ⟨hc x, hcxy ▸ hc y⟩

end AC.Ch13
