import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Order.RelIso.Set
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Basic.Real.Basic
import AC.Ch06.WellOrdering

/-!
# 沿良序挑出基，Hamel 基（命题 8.1、定理 8.2、推论 8.3）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

基写成第 6 章的样子：子集 `B` 线性无关（`LinearIndepOn K id B`）并且张成 `V`
（`Submodule.span K B = ⊤`）。`S` 上的良序 `≺` 是 `V` 上的一个关系 `r`，`r t s` 读作 `t ≺ s`，
它限制在 `S` 上是良序：`IsWellOrder S (fun a b : S => r a b)`。

* `wellOrderBasis_isBasis` 按正文的证明：线性无关对有限子集归纳，每次加入最大的元素；
  张成取不在 `span B` 中的最小元。
* `hamelBasis_of_wellOrder` 是 `S = ℝ` 的情形。
* `exists_hamelBasis_of_ac` 按正文的证明，由选择公理经过良序定理（`AC.Ch06.wellOrdering_of_ac`）；
  `exists_hamelBasis` 引用 Mathlib 的 `exists_linearIndependent`。
-/

namespace AC.Ch08

universe u v

open Submodule

/-- 命题 8.1 中的集合 `B`：`S` 中不属于 `span {t ∈ S : t ≺ s}` 的元素 `s`，这里 `r t s` 读作 `t ≺ s`。 -/
def wellOrderBasis (K : Type u) {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (S : Set V) (r : V → V → Prop) : Set V :=
  {s | s ∈ S ∧ s ∉ span K {t | t ∈ S ∧ r t s}}

/-- 命题 8.1：`S` 张成 `V`，`r` 限制在 `S` 上是良序，则 `wellOrderBasis K S r` 是 `V` 的基。 -/
theorem wellOrderBasis_isBasis (K : Type u) {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (S : Set V) (hS : span K S = ⊤) (r : V → V → Prop) [IsWellOrder S (fun a b : S => r a b)] :
    LinearIndepOn K id (wellOrderBasis K S r) ∧ span K (wellOrderBasis K S r) = ⊤ := by
  classical
  set B := wellOrderBasis K S r with hBdef
  constructor
  · -- `B` 线性无关：只需看 `B` 的有限子集 `t`。
    refine linearIndepOn_of_finite B fun t htB htfin => ?_
    let _ : LinearOrder S := IsWellOrder.linearOrder (fun a b : S => r a b)
    -- 对 `S` 的有限子集 `T` 归纳，每次加入 `T` 中最大的元素 `a`。前面的元素都在
    -- `{s ∈ S : s ≺ a}` 中，而 `a ∈ B` 不属于它们张成的子空间。
    have key : ∀ T : Finset S, (∀ x ∈ T, (x : V) ∈ B) →
        LinearIndepOn K id (Subtype.val '' (T : Set S)) := by
      intro T
      induction T using Finset.induction_on_max with
      | empty => intro _; simp [linearIndepOn_empty]
      | insert a s hlt ih =>
        intro hB
        rw [Finset.coe_insert, Set.image_insert_eq]
        refine (ih fun x hx => hB x (Finset.mem_insert_of_mem hx)).id_insert ?_
        intro hspan
        apply (hB a (Finset.mem_insert_self a s)).2
        refine span_mono ?_ hspan
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x.2, hlt x hx⟩
    -- `t` 是 `S` 的有限子集 `T` 的像。
    let T : Finset S := (htfin.preimage Subtype.val_injective.injOn).toFinset
    have hT : Subtype.val '' (T : Set S) = t := by
      ext v
      simp only [T, Set.Finite.coe_toFinset, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxv⟩ => hxv ▸ hx, fun hv => ⟨⟨v, (htB hv).1⟩, hv, rfl⟩⟩
    rw [← hT]
    refine key T fun x hx => htB ?_
    simpa [T] using hx
  · -- `B` 张成 `V`：只需证 `S ⊆ span B`。
    rw [eq_top_iff, ← hS, span_le]
    intro v hvS
    by_contra hv
    -- 假设不然，在 `S` 中不属于 `span B` 的元素里取 `≺` 下的最小元 `s`。
    obtain ⟨s, hs, hmin⟩ := (inferInstance : WellFounded (fun a b : S => r a b)).has_min
      {x : S | (x : V) ∉ span K B} ⟨⟨v, hvS⟩, hv⟩
    -- `s ∉ B`，否则 `s ∈ span B`。由 `B` 的定义，`s ∈ span {t ∈ S : t ≺ s}`。
    have hsB : (s : V) ∉ B := fun h => hs (subset_span h)
    have hs' : (s : V) ∈ span K {t | t ∈ S ∧ r t s} := by
      by_contra h
      exact hsB ⟨s.2, h⟩
    -- 由 `s` 的最小性，每个 `t ≺ s` 都属于 `span B`，所以 `s ∈ span B`，矛盾。
    apply hs
    refine span_le.2 ?_ hs'
    rintro t ⟨htS, hts⟩
    by_contra ht
    exact hmin ⟨t, htS⟩ ht hts

/-- 定义 8.2：`B ⊆ ℝ` 是 Hamel 基，即 `ℝ` 作为 `ℚ` 上的向量空间的基。 -/
def IsHamelBasis (B : Set ℝ) : Prop :=
  LinearIndepOn ℚ id B ∧ span ℚ B = ⊤

/-- 定理 8.2：`r` 是 `ℝ` 上的良序，则 `{x ∈ ℝ : x ∉ span {y : y ≺ x}}` 是 Hamel 基。 -/
theorem hamelBasis_of_wellOrder (r : ℝ → ℝ → Prop) [IsWellOrder ℝ r] :
    IsHamelBasis {x : ℝ | x ∉ span ℚ {y | r y x}} := by
  -- 在命题 8.1 中取 `K = ℚ`，`V = S = ℝ`。
  have : IsWellOrder (Set.univ : Set ℝ) (fun a b : (Set.univ : Set ℝ) => r a b) :=
    inferInstanceAs (IsWellOrder _ (Subrel r (· ∈ Set.univ)))
  have h := wellOrderBasis_isBasis ℚ (Set.univ : Set ℝ) span_univ r
  have hB : wellOrderBasis ℚ (Set.univ : Set ℝ) r = {x : ℝ | x ∉ span ℚ {y | r y x}} := by
    ext x
    simp [wellOrderBasis]
  rw [hB] at h
  exact h

/-- 推论 8.3（正文的证明）：设选择公理成立，则 `ℝ` 有 Hamel 基。由良序定理（定理 6.1）
`ℝ` 上有良序，再用定理 8.2。 -/
theorem exists_hamelBasis_of_ac (hAC : AxiomOfChoice.{0}) : ∃ B : Set ℝ, IsHamelBasis B := by
  obtain ⟨r, hr⟩ := Ch06.wellOrdering_of_ac hAC ℝ
  exact ⟨_, hamelBasis_of_wellOrder r⟩

/-- 推论 8.3：`ℝ` 有 Hamel 基。 -/
theorem exists_hamelBasis : ∃ B : Set ℝ, IsHamelBasis B := by
  obtain ⟨B, -, hspan, hli⟩ := exists_linearIndependent ℚ (Set.univ : Set ℝ)
  exact ⟨B, hli, by rw [hspan, span_univ]⟩

end AC.Ch08
