import AC.Sec01
import AC.Ch07.Principles

/-!
# 紧致性定理与超滤子引理、线序原理（定理 7.11、7.12、7.17）

本文件的一阶逻辑建立在数理逻辑库 Foundation 上，与第 0.1 节的 `AC.Sec01` 相同：语言
`Language`，句子 `Sentence L`，理论 `Theory L`，结构 `Tarski.Structure L M`，模型 `M↓[L] ⊧* T`。
Foundation 不把等号算作逻辑符号，语言带一个等号符号（`[L.Eq]`），模型把它解释为相等
（`Tarski.Structure.Eq`），这也照第 0.1 节。Foundation 和 Mathlib 到处使用 Lean 内置的
选择公理 `Classical.choice`，所以这里 Lean 没有检查选择公理的使用。

* `CompletenessTheorem`、`CompactnessTheorem`：定理 0.1.3 和定理 0.1.5 的命题，与
  `AC.Sec01.completeness`、`AC.Sec01.compactness` 的陈述相同（后者的有限子集的模型
  可以在任何一层，这里取语言所在的一层）。`completenessTheorem`、`compactnessTheorem`
  说明这一点。
* 定理 7.11 只写陈述 `UltrafilterImpliesCompleteness`。
* 定理 7.12：按正文的证明。语言 `ufLang X` 有一元关系符号 `U` 和每个 `A ⊆ X` 的常元 `c_A`，
  有限子集的模型以 `𝒫(X)` 为论域，把 `U` 解释为含有 `p` 的集合。
* 定理 7.17 第一句：按正文的证明。语言 `ordLang X` 有二元关系符号 `<` 和每个 `x ∈ X` 的
  常元 `c_x`，有限子集的模型是排成一列的有限多个点。
-/

namespace AC.Ch07

open FFL FFL.FirstOrder

universe u

/-! ## 完备性定理与紧致性定理的命题 -/

/-- 定理 0.1.3 的命题（任意语言的完备性定理）：每个相容的理论都有模型。 -/
def CompletenessTheorem : Prop :=
  ∀ (L : Language.{u}) [L.Eq] (T : Theory L) [𝗘𝗤 L ⪯ T], Entailment.Consistent T →
    ∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure L M) (_ : Tarski.Structure.Eq L M),
      M↓[L] ⊧* T

/-- 定理 0.1.5 的命题（任意语言的紧致性定理）：每个有限子集都有模型的理论有模型。 -/
def CompactnessTheorem : Prop :=
  ∀ (L : Language.{u}) [L.Eq] (T : Theory L),
    (∀ T₀ : Finset (Sentence L), ↑T₀ ⊆ T →
      ∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure L M) (_ : Tarski.Structure.Eq L M),
        M↓[L] ⊧* (T₀ : Theory L)) →
    ∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure L M) (_ : Tarski.Structure.Eq L M),
      M↓[L] ⊧* T

/-- 定理 0.1.3：`CompletenessTheorem` 就是第 0.1 节的 `AC.Sec01.completeness`。 -/
theorem completenessTheorem : CompletenessTheorem.{u} :=
  fun _ _ T _ hT => Sec01.completeness T hT

/-- 定理 0.1.5：`CompactnessTheorem` 是第 0.1 节的 `AC.Sec01.compactness` 的特例。 -/
theorem compactnessTheorem : CompactnessTheorem.{u} :=
  fun _ _ T h => Sec01.compactness T h

/-- 定理 7.11 的陈述：在 ZF 中，超滤子引理推出任意语言的完备性定理和紧致性定理。 -/
def UltrafilterImpliesCompleteness : Prop :=
  UltrafilterLemma.{u} → CompletenessTheorem.{u} ∧ CompactnessTheorem.{u}

/-! ## 定理 7.12 -/

/-- 定理 7.12 的语言的函数符号：每个 `A ⊆ X` 有一个常元 `c_A`。 -/
inductive UFFunc (X : Type u) : ℕ → Type u
  | const : Set X → UFFunc X 0

/-- 定理 7.12 的语言的关系符号：等号和一元关系符号 `U`。 -/
inductive UFRel : ℕ → Type u
  | eq : UFRel 2
  | mem : UFRel 1

/-- 定理 7.12 的语言：一元关系符号 `U`，每个 `A ⊆ X` 的常元 `c_A`，以及等号。 -/
def ufLang (X : Type u) : Language.{u} := ⟨UFFunc X, UFRel.{u}⟩

/-- 定理 7.12 的证明：`ufLang X` 的等号是 `UFRel.eq`。 -/
instance (X : Type u) : (ufLang X).Eq := ⟨UFRel.eq⟩

/-- 定理 7.12 的证明：常元 `c_A`。 -/
def ufConst {X : Type u} (A : Set X) : Semiterm (ufLang X) Empty 0 :=
  Semiterm.func (L := ufLang X) (UFFunc.const A) ![]

/-- 定理 7.12 的证明：句子 `U(c_A)`。 -/
def ufU {X : Type u} (A : Set X) : Sentence (ufLang X) :=
  Semiformula.rel (L := ufLang X) (UFRel.mem : (ufLang X).Rel 1) ![ufConst A]

/-- 定理 7.12 的证明：理论 `T` 的四类句子。 -/
def ufTheory {X : Type u} (F : Filter X) : Theory (ufLang X) :=
  {σ | (∃ A ∈ F, σ = ufU A) ∨ σ = ∼ufU ∅ ∨ (∃ A C : Set X, σ = (ufU A ⋏ ufU C 🡒 ufU (A ∩ C))) ∨
    ∃ A : Set X, σ = (ufU A ⋎ ufU Aᶜ)}

/-- 定理 7.12 的证明：以 `𝒫(X)` 为论域，`c_A` 解释为 `A`，`U` 解释为含有 `p` 的集合。 -/
@[instance_reducible]
def ufStructure {X : Type u} (p : X) : Tarski.Structure (ufLang X) (Set X) where
  func := fun _ f _ => match f with
    | UFFunc.const A => A
  rel := fun _ r v => match r with
    | UFRel.eq => v 0 = v 1
    | UFRel.mem => p ∈ v 0

/-- 定理 7.12 的证明：结构 `ufStructure p` 把等号解释为相等。 -/
theorem ufStructure_eq {X : Type u} (p : X) :
    @Tarski.Structure.Eq (ufLang X) (Set X) (ufStructure p) _ := by
  let _ := ufStructure p
  refine ⟨fun a b => ?_⟩
  simp only [Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq]
  exact Iff.rfl

/-- 定理 7.12 的证明：在 `ufStructure p` 中，`U(c_A)` 成立当且仅当 `p ∈ A`。 -/
theorem ufStructure_models_ufU {X : Type u} (p : X) (A : Set X) :
    (ufStructure p).toStruc ⊧ ufU A ↔ p ∈ A :=
  Iff.rfl

/-- 定理 7.12：在 ZF 中，任意语言的紧致性定理（定理 0.1.5）推出超滤子引理。 -/
theorem ultrafilter_of_compactness : CompactnessTheorem.{u} → UltrafilterLemma.{u} := by
  intro hC X F hF
  classical
  -- `T` 的每个有限子集 `T₀` 都有模型。
  have hfin : ∀ T₀ : Finset (Sentence (ufLang X)), ↑T₀ ⊆ ufTheory F →
      ∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure (ufLang X) M)
        (_ : Tarski.Structure.Eq (ufLang X) M), M↓[ufLang X] ⊧* (T₀ : Theory (ufLang X)) := by
    intro T₀ hT₀
    -- `T₀` 中第 1 类句子 `U(c_{A_j})` 只有有限多个，`D = A_1 ∩ ⋯ ∩ A_k` 属于 `F`，取 `p ∈ D`。
    let a : Sentence (ufLang X) → Set X := fun σ =>
      if h : ∃ A ∈ F, σ = ufU A then h.choose else Set.univ
    have ha : ∀ σ, a σ ∈ F := fun σ => by
      by_cases h : ∃ A ∈ F, σ = ufU A
      · simp only [a, h, dite_true]
        exact h.choose_spec.1
      · simp only [a, h, dite_false]
        exact Filter.univ_mem
    have hD : (⋂ σ ∈ T₀, a σ) ∈ F := (Filter.biInter_finset_mem T₀).2 fun σ _ => ha σ
    obtain ⟨p, hp⟩ := Filter.nonempty_of_mem hD
    -- 以 `𝒫(X)` 为论域，`c_A` 解释为 `A`，`U` 解释为 `{A | p ∈ A}`。
    refine ⟨Set X, inferInstance, ufStructure p, ufStructure_eq p, ⟨fun σ hσ => ?_⟩⟩
    show (ufStructure p).toStruc ⊧ σ
    rcases hT₀ hσ with ⟨A, hA, rfl⟩ | rfl | ⟨A, C, rfl⟩ | ⟨A, rfl⟩
    · -- 第 1 类：`p ∈ D ⊆ a (U(c_A)) = A`。
      have h : ∃ A' ∈ F, ufU A = ufU A' := ⟨A, hA, rfl⟩
      have hpa : p ∈ a (ufU A) := Set.mem_iInter₂.1 hp _ hσ
      simp only [a, h, dite_true] at hpa
      rw [h.choose_spec.2]
      exact (ufStructure_models_ufU p _).2 hpa
    · -- 第 2 类：`p ∉ ∅`。
      simp only [models_iff, LogicalConnective.HomClass.map_neg]
      exact fun h => ((ufStructure_models_ufU p ∅).1 h).elim
    · -- 第 3 类：`p ∈ A`、`p ∈ C` 推出 `p ∈ A ∩ C`。
      simp only [models_iff, LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_and]
      intro h
      exact (ufStructure_models_ufU p _).2
        ⟨(ufStructure_models_ufU p A).1 h.1, (ufStructure_models_ufU p C).1 h.2⟩
    · -- 第 4 类：`p ∈ A` 或 `p ∈ X \ A`。
      simp only [models_iff, LogicalConnective.HomClass.map_or]
      rcases em (p ∈ A) with h | h
      · exact Or.inl ((ufStructure_models_ufU p A).2 h)
      · exact Or.inr ((ufStructure_models_ufU p Aᶜ).2 h)
  -- 紧致性定理只用在这一步：`T` 有模型 `𝓜`。
  obtain ⟨M, _, _, _, hM⟩ := hC (ufLang X) (ufTheory F) hfin
  have hT : ∀ σ ∈ ufTheory F, M↓[ufLang X] ⊧ σ := fun σ hσ => hM.models_set hσ
  -- `𝓤 = {A | 𝓜 ⊧ U(c_A)}`。
  let 𝒰 : Set (Set X) := {A | M↓[ufLang X] ⊧ ufU A}
  have hFU : ∀ A ∈ F, A ∈ 𝒰 := fun A hA => hT _ (Or.inl ⟨A, hA, rfl⟩)
  have hempty : ∅ ∉ 𝒰 := by
    have h := hT _ (Or.inr (Or.inl rfl) : ∼ufU (∅ : Set X) ∈ ufTheory F)
    simp only [models_iff, LogicalConnective.HomClass.map_neg] at h
    exact h
  have hinter : ∀ A ∈ 𝒰, ∀ C ∈ 𝒰, A ∩ C ∈ 𝒰 := by
    intro A hA C hC
    have h := hT _ (Or.inr (Or.inr (Or.inl ⟨A, C, rfl⟩)) :
      (ufU A ⋏ ufU C 🡒 ufU (A ∩ C)) ∈ ufTheory F)
    simp only [models_iff, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_and] at h
    exact h ⟨hA, hC⟩
  have hcompl : ∀ A : Set X, A ∈ 𝒰 ∨ Aᶜ ∈ 𝒰 := by
    intro A
    have h := hT _ (Or.inr (Or.inr (Or.inr ⟨A, rfl⟩)) : (ufU A ⋎ ufU Aᶜ) ∈ ufTheory F)
    simp only [models_iff, LogicalConnective.HomClass.map_or] at h
    exact h
  -- `𝓤` 对超集封闭：若 `A ∈ 𝓤`、`A ⊆ C` 而 `C ∉ 𝓤`，则 `X \ C ∈ 𝓤`，`∅ = A ∩ (X \ C) ∈ 𝓤`。
  have hsup : ∀ A ∈ 𝒰, ∀ C, A ⊆ C → C ∈ 𝒰 := by
    intro A hA C hAC
    by_contra hC
    have hCc := (hcompl C).resolve_left hC
    have h := hinter A hA _ hCc
    have hAC' : A ∩ Cᶜ = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx => hx.2 (hAC hx.1)
    rw [hAC'] at h
    exact hempty h
  have hU : IsUltrafilterSets 𝒰 :=
    ⟨⟨hFU _ Filter.univ_mem, hempty, hinter, hsup⟩, hcompl⟩
  exact ⟨hU.toUltrafilter, fun A hA => hFU A hA⟩

/-! ## 定理 7.17 -/

/-- 定理 7.17 的语言的函数符号：每个 `x ∈ X` 有一个常元 `c_x`。 -/
inductive OrdFunc (X : Type u) : ℕ → Type u
  | const : X → OrdFunc X 0

/-- 定理 7.17 的语言的关系符号：等号和二元关系符号 `<`。 -/
inductive OrdRel : ℕ → Type u
  | eq : OrdRel 2
  | lt : OrdRel 2

/-- 定理 7.17 的语言：二元关系符号 `<`，每个 `x ∈ X` 的常元 `c_x`，以及等号。 -/
def ordLang (X : Type u) : Language.{u} := ⟨OrdFunc X, OrdRel.{u}⟩

/-- 定理 7.17 的证明：`ordLang X` 的等号是 `OrdRel.eq`。 -/
instance (X : Type u) : (ordLang X).Eq := ⟨OrdRel.eq⟩

/-- 定理 7.17 的证明：`ordLang X` 的 `<` 是 `OrdRel.lt`。 -/
instance (X : Type u) : (ordLang X).LT := ⟨OrdRel.lt⟩

/-- 定理 7.17 的证明：常元 `c_x`。 -/
def ordConst {X : Type u} (x : X) : Semiterm (ordLang X) Empty 0 :=
  Semiterm.func (L := ordLang X) (OrdFunc.const x) ![]

/-- 定理 7.17 的证明：严格线序的三条公理和全部句子 `c_x ≠ c_y`（`x ≠ y`）。 -/
def ordTheory (X : Type u) : Theory (ordLang X) :=
  {“∀ x, ¬x < x”, “∀ x y z, x < y → y < z → x < z”, “∀ x y, x < y ∨ x = y ∨ y < x”} ∪
    {σ | ∃ x y : X, x ≠ y ∧ σ = “!!(ordConst x) ≠ !!(ordConst y)”}

/-- 定理 7.17 的证明：句子 `c_x ≠ c_y` 确定 `x` 和 `y`。 -/
theorem ordNe_inj {X : Type u} {x y x' y' : X}
    (h : (“!!(ordConst x) ≠ !!(ordConst y)” : Sentence (ordLang X)) =
      “!!(ordConst x') ≠ !!(ordConst y')”) : x = x' ∧ y = y' := by
  have hc : ∀ {a b : X}, ordConst a = ordConst b → a = b := by
    intro a b hab
    unfold ordConst at hab
    injection hab with _ hf _
    injection hf
  simp only [Semiformula.neg_inj] at h
  have h' : ordConst x = ordConst x' ∧ ordConst y = ordConst y' := by simpa using h
  exact ⟨hc h'.1, hc h'.2⟩

open Classical in
/-- 定理 7.17 的证明：有限多个点 `S` 排成一列，作为论域；`c_x` 在 `x ∈ S` 时解释为 `x`，
否则解释为 `S` 中的点 `x₀`；`<` 解释为由双射 `e : S ≃ Fin n` 得到的顺序。 -/
@[instance_reducible]
noncomputable def ordStructure {X : Type u} (S : Finset X) (x₀ : X) (hx₀ : x₀ ∈ S) :
    Tarski.Structure (ordLang X) S where
  func := fun _ f _ => match f with
    | OrdFunc.const x => if hx : x ∈ S then ⟨x, hx⟩ else ⟨x₀, hx₀⟩
  rel := fun _ r v => match r with
    | OrdRel.eq => v 0 = v 1
    | OrdRel.lt => S.equivFin (v 0) < S.equivFin (v 1)

/-- 定理 7.17 的证明：结构 `ordStructure` 把等号解释为相等。 -/
theorem ordStructure_eq {X : Type u} (S : Finset X) (x₀ : X) (hx₀ : x₀ ∈ S) :
    @Tarski.Structure.Eq (ordLang X) S (ordStructure S x₀ hx₀) _ := by
  let _ := ordStructure S x₀ hx₀
  refine ⟨fun a b => ?_⟩
  simp only [Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq]
  exact Iff.rfl

/-- 定理 7.17：在 ZF 中，任意语言的紧致性定理（定理 0.1.5）推出线序原理。 -/
theorem ordering_of_compactness : CompactnessTheorem.{u} → OrderingPrinciple.{u} := by
  intro hC X
  classical
  -- 空集显然可线序化。
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · refine ⟨fun _ _ => True, ?_⟩
    exact
      { refl := fun _ => trivial
        trans := fun _ _ _ _ _ => trivial
        antisymm := fun a _ _ _ => (hX.false a).elim
        total := fun _ _ => Or.inl trivial }
  -- `T` 的每个有限子集 `T₀` 都有模型。
  have hfin : ∀ T₀ : Finset (Sentence (ordLang X)), ↑T₀ ⊆ ordTheory X →
      ∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure (ordLang X) M)
        (_ : Tarski.Structure.Eq (ordLang X) M), M↓[ordLang X] ⊧* (T₀ : Theory (ordLang X)) := by
    intro T₀ hT₀
    -- `S`：`T₀` 提到的常元 `c_x` 的 `x`，再加上 `x₀`。
    let pts : Sentence (ordLang X) → Finset X := fun σ =>
      if h : ∃ x y : X, x ≠ y ∧ σ = “!!(ordConst x) ≠ !!(ordConst y)” then
        {h.choose, h.choose_spec.choose} else ∅
    let S : Finset X := insert x₀ (T₀.biUnion pts)
    have hx₀ : x₀ ∈ S := Finset.mem_insert_self _ _
    let _ := ordStructure S x₀ hx₀
    have _ := ordStructure_eq S x₀ hx₀
    refine ⟨S, ⟨⟨x₀, hx₀⟩⟩, ordStructure S x₀ hx₀, ordStructure_eq S x₀ hx₀, ⟨fun σ hσ => ?_⟩⟩
    have hlt : ∀ a b : S, (@Semiformula.Operator.LT.lt (ordLang X) _).val ![a, b] ↔
        S.equivFin a < S.equivFin b := by
      intro a b
      simp only [Semiformula.Operator.val, Semiformula.Operator.LT.sentence_eq]
      exact Iff.rfl
    rcases hT₀ hσ with (rfl | rfl | rfl) | ⟨x, y, hxy, rfl⟩
    · -- 反自反。
      simp only [models_iff]
      simp [-Subtype.forall, hlt]
    · -- 传递。
      simp only [models_iff]
      simp only [Semiformula.eval_all]
      simp [-Subtype.forall, hlt]
      exact fun a b c hab hbc => hab.trans hbc
    · -- 任意两个元素可比较。
      simp only [models_iff]
      simp [-Subtype.forall, hlt]
      intro a b
      rcases lt_trichotomy (S.equivFin a) (S.equivFin b) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (S.equivFin.injective h))
      · exact Or.inr (Or.inr h)
    · -- `c_x ≠ c_y`：`x`、`y` 都在 `S` 中，解释为两个不同的点。
      have h : ∃ x' y' : X, x' ≠ y' ∧
          (“!!(ordConst x) ≠ !!(ordConst y)” : Sentence (ordLang X)) =
            “!!(ordConst x') ≠ !!(ordConst y')” := ⟨x, y, hxy, rfl⟩
      have hxy' := ordNe_inj h.choose_spec.choose_spec.2
      have hpts : x ∈ pts “!!(ordConst x) ≠ !!(ordConst y)” ∧
          y ∈ pts “!!(ordConst x) ≠ !!(ordConst y)” := by
        simp only [pts, h, dite_true]
        exact ⟨Finset.mem_insert.2 (Or.inl hxy'.1),
          Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 hxy'.2))⟩
      have hxS : x ∈ S := Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨_, hσ, hpts.1⟩)
      have hyS : y ∈ S := Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨_, hσ, hpts.2⟩)
      have hv : ∀ z (hz : z ∈ S),
          Semiterm.val (M := S) ![] Empty.elim (ordConst z) = (⟨z, hz⟩ : S) := by
        intro z hz
        exact dite_eq_left_of_eq_true (eq_true hz)
      simp only [models_iff]
      simp
      rw [hv x hxS, hv y hyS]
      exact fun he => hxy (congrArg Subtype.val he)
  -- 紧致性定理只用在这一步：`T` 有模型 `𝓜`。
  obtain ⟨M, _, s, _, hM⟩ := hC (ordLang X) (ordTheory X) hfin
  have hT : ∀ σ ∈ ordTheory X, M↓[ordLang X] ⊧ σ := fun σ hσ => hM.models_set hσ
  -- `c x` 是 `c_x` 在 `𝓜` 中的解释，`x ≺ y` 当且仅当 `𝓜 ⊧ c_x < c_y`。
  let c : X → M := fun x => Semiterm.val ![] Empty.elim (ordConst x)
  let lt : M → M → Prop := fun a b => (@Semiformula.Operator.LT.lt (ordLang X) _).val ![a, b]
  have hirr : ∀ a, ¬ lt a a := by
    have h := hT “∀ x, ¬x < x” (Or.inl (Or.inl rfl))
    simpa [models_iff] using h
  have htrans : ∀ a b d, lt a b → lt b d → lt a d := by
    have h := hT “∀ x y z, x < y → y < z → x < z” (Or.inl (Or.inr (Or.inl rfl)))
    simpa [models_iff] using h
  have htot : ∀ a b, lt a b ∨ a = b ∨ lt b a := by
    have h := hT “∀ x y, x < y ∨ x = y ∨ y < x” (Or.inl (Or.inr (Or.inr rfl)))
    simpa [models_iff] using h
  -- `x ↦ c_x^𝓜` 是单射。
  have hinj : ∀ x y, c x = c y → x = y := by
    intro x y hxy
    by_contra hne
    have h := hT _ (Or.inr ⟨x, y, hne, rfl⟩)
    simp [models_iff] at h
    exact h hxy
  -- `x ≤ y` 当且仅当 `c_x^𝓜 < c_y^𝓜` 或 `x = y`，这是 `X` 上的线序。
  refine ⟨fun x y => lt (c x) (c y) ∨ x = y, ?_⟩
  exact
    { refl := fun x => Or.inr rfl
      trans := by
        rintro x y z (hxy | rfl) (hyz | rfl)
        · exact Or.inl (htrans _ _ _ hxy hyz)
        · exact Or.inl hxy
        · exact Or.inl hyz
        · exact Or.inr rfl
      antisymm := by
        rintro x y (hxy | rfl) (hyx | hyx)
        · exact (hirr _ (htrans _ _ _ hxy hyx)).elim
        · exact hyx.symm
        · rfl
        · rfl
      total := by
        intro x y
        rcases htot (c x) (c y) with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (hinj x y h))
        · exact Or.inr (Or.inl h) }

end AC.Ch07
