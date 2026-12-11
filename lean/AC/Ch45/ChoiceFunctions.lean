import AC.Defs
import AC.Ch03
import AC.Ch38.Countable

/-!
# 外延选择函数（定义 45.3，定理 45.5，命题 45.1，定理 45.8，命题 45.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

非空集合 `E` 写成类型 `E`，`E` 的子集写成 `Set E`。`CF E` 是定义 45.3 的 `CF(E)`：从 `E` 的子集到 `E`
的函数 `Φ`，对每个非空子集 `X` 满足 `Φ X ∈ X`，在空集上的值不受限制。

* 定理 45.5：`CFNonempty` 是它的命题。正方向以 `AC.AxiomOfChoice` 为假设，反方向以它为结论，
  两个方向都按正文的论证。
* 命题 45.1：一个方向取最小元；另一个方向是定理 6.1 的证明，选择函数取 `Φ` 在非空子集上的限制
  （第 3 章的 `AC.Ch03.exists_wellOrder_of_choice`，即定理 3.2 的第一种证明）。可数的情形用命题 3.1。
* 定理 45.8：按正文，`f` 由 `g` 改动一个值得到（Mathlib 的 `Function.update`）。
* 命题 45.2：`CF(E)` 有限，按它与某个 `n` 的双射取编号最小的元素，这是第 38 章命题 38.1
  （`AC.Ch38.choice_of_isCountable`）在有限情形中的取法。
-/

namespace AC.Ch45

universe u v

/-- 定义 45.3：非空集合 `E` 上的外延选择函数组成的集合 `CF(E)`：从 `E` 的子集到 `E` 的函数 `Φ`，
对每个非空子集 `X` 满足 `Φ X ∈ X`；`Φ ∅` 是 `E` 的某个元素，没有别的要求。 -/
def CF (E : Type u) : Set (Set E → E) := {Φ | ∀ X : Set E, X.Nonempty → Φ X ∈ X}

/-- 定理 45.5 的命题：对每个非空集合 `E`，`CF(E)` 非空。 -/
def CFNonempty : Prop := ∀ (E : Type u), Nonempty E → (CF E).Nonempty

/-- 定理 45.5：设选择公理成立，则对每个非空集合 `E`，`CF(E)` 非空。由选择公理，`E` 的全体非空子集
组成的集合有选择函数 `g`；令 `Φ(X) = g(X)`（`X` 非空），`Φ(∅) = g(E)`。 -/
theorem cfNonempty_of_ac : AxiomOfChoice.{u} → CFNonempty.{u} := by
  intro hAC E ⟨e⟩
  classical
  obtain ⟨g, hg⟩ := hAC (fun X : {X : Set E // X.Nonempty} => X.1) (fun X => X.2)
  refine ⟨fun X => if h : X.Nonempty then g ⟨X, h⟩ else g ⟨Set.univ, e, trivial⟩, fun X hX => ?_⟩
  simp only [hX, ↓reduceDIte]
  exact hg ⟨X, hX⟩

/-- 定理 45.5 反方向：设对每个非空集合 `E`，`CF(E)` 非空，则选择公理成立。指标集 `I` 是空集时，
空函数就是选择函数；否则 `E = ⋃ S i` 非空，取 `Φ ∈ CF(E)`，`Φ` 在 `S i` 上的值属于 `S i`。
`S i` 作为 `E` 的子集写成它在 `E` 中的原像。 -/
theorem ac_of_cfNonempty : CFNonempty.{u} → AxiomOfChoice.{u} := by
  intro h I α S hS
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨isEmptyElim, isEmptyElim⟩
  obtain ⟨i₀⟩ := hI
  have hE : Nonempty (⋃ i, S i) := by
    obtain ⟨x, hx⟩ := hS i₀
    exact ⟨⟨x, Set.mem_iUnion.2 ⟨i₀, hx⟩⟩⟩
  obtain ⟨Φ, hΦ⟩ := h (⋃ i, S i) hE
  refine ⟨fun i => (Φ (Subtype.val ⁻¹' S i)).1, fun i => ?_⟩
  obtain ⟨x, hx⟩ := hS i
  exact hΦ (Subtype.val ⁻¹' S i) ⟨⟨x, Set.mem_iUnion.2 ⟨i, hx⟩⟩, hx⟩

/-- 命题 45.1 中"仅当"的方向：设 `Φ ∈ CF(E)`，则 `E` 可良序化。这是定理 6.1 的证明，其中的选择函数取 `Φ` 在
非空子集上的限制（第 3 章的 `AC.Ch03.exists_wellOrder_of_choice`，即定理 3.2 的第一种证明）。 -/
theorem wellOrderable_of_cf_nonempty (E : Type u) (h : (CF E).Nonempty) :
    AC.Ch03.WellOrderable E := by
  obtain ⟨Φ, hΦ⟩ := h
  obtain ⟨r, hr, -⟩ :=
    AC.Ch03.exists_wellOrder_of_choice (fun A => Φ A.1) (fun A => hΦ A.1 A.2)
  exact ⟨r, hr⟩

/-- 命题 45.1 中"当"的方向：设 `E` 非空并且可良序化，则 `CF(E)` 非空：`Φ(X)` 是非空子集 `X` 的最小元，
`Φ(∅)` 是 `E` 的最小元。最小元是 Mathlib 的 `WellFounded.min`。 -/
theorem cf_nonempty_of_wellOrderable (E : Type u) [Nonempty E] (h : AC.Ch03.WellOrderable E) :
    (CF E).Nonempty := by
  classical
  obtain ⟨r, hr⟩ := h
  refine ⟨fun X => if h : X.Nonempty then hr.wf.min X h else hr.wf.min Set.univ Set.univ_nonempty,
    fun X hX => ?_⟩
  simp only [hX, ↓reduceDIte]
  exact hr.wf.min_mem X hX

/-- 命题 45.1：设 `E` 非空。`CF(E)` 非空当且仅当 `E` 可良序化（定义 3.1）。 -/
theorem cf_nonempty_iff_wellOrderable (E : Type u) [Nonempty E] :
    (CF E).Nonempty ↔ AC.Ch03.WellOrderable E :=
  ⟨wellOrderable_of_cf_nonempty E, cf_nonempty_of_wellOrderable E⟩

/-- 命题 45.1 特别地：`E` 非空并且可数（定义 0.5.3）时，`CF(E)` 非空。由命题 3.1，可数集可良序化。 -/
theorem cf_nonempty_of_isCountable (E : Type u) [Nonempty E] (hE : AC.Sec05.IsCountable E) :
    (CF E).Nonempty :=
  cf_nonempty_of_wellOrderable E (AC.Ch03.wellOrderable_of_isCountable hE)

/-- 定理 45.8 第 1 条：设 `E` 非空，`CF(E)` 非空，`A`、`B` 是 `E` 的子集，`A` 非空。存在 `f ∈ CF(E)` 使
`f(A) ∈ B`，当且仅当 `A ∩ B` 非空。反方向取 `a ∈ A ∩ B` 和 `g ∈ CF(E)`，`f` 在 `A` 处取值 `a`，
在其余子集处与 `g` 相同。 -/
theorem exists_cf_mem_iff {E : Type u} [Nonempty E] (hCF : (CF E).Nonempty) {A B : Set E}
    (hA : A.Nonempty) : (∃ f ∈ CF E, f A ∈ B) ↔ (A ∩ B).Nonempty := by
  classical
  constructor
  · rintro ⟨f, hf, hfB⟩
    exact ⟨f A, hf A hA, hfB⟩
  · rintro ⟨a, haA, haB⟩
    obtain ⟨g, hg⟩ := hCF
    refine ⟨Function.update g A a, fun X hX => ?_, by simpa using haB⟩
    by_cases hXA : X = A
    · subst hXA
      simpa using haA
    · rw [Function.update_of_ne hXA]
      exact hg X hX

/-- 定理 45.8 第 2 条：设 `E` 非空，`CF(E)` 非空，`B` 是 `E` 的子集。存在 `f ∈ CF(E)` 使 `f(∅) ∈ B`，
当且仅当 `B` 非空。反方向取 `b ∈ B` 和 `g ∈ CF(E)`，`f` 在 `∅` 处取值 `b`，其余与 `g` 相同。 -/
theorem exists_cf_empty_mem_iff {E : Type u} [Nonempty E] (hCF : (CF E).Nonempty) {B : Set E} :
    (∃ f ∈ CF E, f ∅ ∈ B) ↔ B.Nonempty := by
  classical
  constructor
  · rintro ⟨f, -, hfB⟩
    exact ⟨f ∅, hfB⟩
  · rintro ⟨b, hb⟩
    obtain ⟨g, hg⟩ := hCF
    refine ⟨Function.update g ∅ b, fun X hX => ?_, by simpa using hb⟩
    rw [Function.update_of_ne hX.ne_empty]
    exact hg X hX

/-- 命题 45.2：设 `E` 是非空有限集，`X` 是任意集合，`F x` 是一族 `CF(E)` 的非空子集，则有函数
`g : X → CF(E)`，对每个 `x` 都有 `g x ∈ F x`。`CF(E)` 有限，由它与某个 `n` 的双射，`g x` 取 `F x` 中
编号最小的元素（`AC.Ch38.choice_of_isCountable` 的有限情形，最小的编号由 `Nat.find` 给出）。 -/
theorem cf_selector_of_finite (E : Type u) [Nonempty E] [Finite E] {X : Type v} (F : X → Set (CF E))
    (hF : ∀ x, (F x).Nonempty) : ∃ g : X → CF E, ∀ x, g x ∈ F x :=
  (AC.Ch38.choice_of_isCountable (Or.inl inferInstance)).2 F hF

end AC.Ch45
