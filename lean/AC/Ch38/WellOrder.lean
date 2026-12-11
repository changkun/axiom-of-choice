import AC.Ch03
import AC.Ch07.Principles
import AC.Ch10.Baire
import AC.Ch10.Bernstein
import AC.Ch10.Vitali
import AC.Ch21.Formulations
import AC.Ch38.Countable

/-!
# 良序与正则性质（定理 38.1、38.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* "`ℝ` 可以良序化"是第 7 章的 `AC.Ch07.RealsWellOrderable`，即 `∃ r : ℝ → ℝ → Prop, IsWellOrder ℝ r`。
  它在 Lean 中可以证明（第 6 章的 `AC.Ch06.wellOrdering`）；这里的证明只把它用在正文用它的地方。
* 可数是第 0.5 节的 `AC.Sec05.IsCountable`，完全集是第 0.6 节的 `AC.Sec06.IsPerfectSet`，Baire 性质是第 0.6 节的
  `AC.Sec06.HasBaireProperty`，`ℝ \ B` 写成补集 `Bᶜ`。`ω₁` 与第 21 章一样写成比它小的序数组成的集合
  `Set.Iio ω₁`。
* 定理 38.1 第 1 条：Bernstein 集由第 10 章定理 10.4 的论证 `AC.Ch10.exists_bernstein_of_wellOrder` 从假设中的
  良序得到，没有 Baire 性质是命题 10.3（`AC.Ch10.IsBernstein.not_hasBaireProperty`），不可数由命题 38.2。
* 定理 38.1 第 2 条：照正文，`T` 由每个有理差的等价类在良序下的最小元组成（例 3.6），
  `V = {t - ⌊t⌋ | t ∈ T}`（`Int.fract`），再用定理 10.2（`AC.Ch10.IsVitali.not_mem`）。
* 定理 38.2：照正文。非空完全集与 `ℝ` 等势是引理 10.4 第 1 条（`AC.Ch10.equiv_real_of_isPerfectSet`），
  `ω₁` 不可数是第 21 章的 `AC.Ch21.not_isCountable_omega_one`，良序沿单射搬回是命题 3.1
  （`AC.Ch03.isWellOrder_of_injective`）。假设"`ℝ` 的每个不可数子集都包含非空完全集"在 Lean 中不成立
  （`not_perfectSubsets`）；证明不用这一点，假设像正文一样用于 `j[ω₁]` 和定理 38.1 第 1 条给出的集合。
-/

namespace AC.Ch38

open Set AC.Sec05 Ordinal
open AC.Sec06 (IsPerfectSet HasBaireProperty)
open AC.Ch10 (ratClass IsVitali IsBernstein)
open scoped ENNReal

/-! ## 定理 38.1 -/

/-- 定理 38.1 第 1 条：设 `ℝ` 可以良序化。则存在 `B ⊆ ℝ`，使 `B` 与 `ℝ \ B` 都不可数，都不包含非空完全集，
都没有 Baire 性质。 -/
theorem exists_irregular_of_wellOrderable (h : AC.Ch07.RealsWellOrderable) :
    ∃ B : Set ℝ, (¬ IsCountable B ∧ ¬ IsCountable (Bᶜ : Set ℝ)) ∧
      (¬ ∃ P ⊆ B, P.Nonempty ∧ IsPerfectSet P) ∧ (¬ ∃ P ⊆ Bᶜ, P.Nonempty ∧ IsPerfectSet P) ∧
      ¬ HasBaireProperty B ∧ ¬ HasBaireProperty Bᶜ := by
  -- 定理 10.4 的论证：良序由假设给出，于是有 Bernstein 集 `B`；`ℝ \ B` 也是 Bernstein 集。
  obtain ⟨B, hB⟩ := AC.Ch10.exists_bernstein_of_wellOrder h
  have hBc : IsBernstein Bᶜ := hB.compl
  -- 按定义，Bernstein 集与每个非空完全集的补集相交，所以不包含非空完全集。
  have hP : ∀ B' : Set ℝ, IsBernstein B' → ¬ ∃ P ⊆ B', P.Nonempty ∧ IsPerfectSet P := by
    rintro B' hB' ⟨P, hPB, hne, hP⟩
    obtain ⟨y, hyP, hyB⟩ := (hB' P hP hne).2
    exact hyB (hPB hyP)
  -- 由命题 10.3，两者都没有 Baire 性质；由命题 38.2，可数的实数集有 Baire 性质，所以两者都不可数。
  have hnB := hB.not_hasBaireProperty
  have hnBc := hBc.not_hasBaireProperty
  exact ⟨B, ⟨fun hc => hnB (isCountable_regular hc).2.2.2.1,
    fun hc => hnBc (isCountable_regular hc).2.2.2.1⟩, hP B hB, hP Bᶜ hBc, hnB, hnBc⟩

/-- 定理 38.1 第 2 条的证明：`t - ⌊t⌋` 与 `t` 属于同一个有理差的等价类。 -/
theorem fract_mem_ratClass (t : ℝ) : Int.fract t ∈ ratClass t :=
  AC.Ch10.mem_ratClass.2 ⟨-⌊t⌋, by rw [Int.fract]; push_cast; ring⟩

/-- 定理 38.1 第 2 条的证明：`ℝ` 上的良序 `r` 给出 Vitali 集。`T` 由每个等价类在 `r` 下的最小元组成（例 3.6），
`V = {t - ⌊t⌋ | t ∈ T}`。 -/
theorem isVitali_fract_of_wellOrder (r : ℝ → ℝ → Prop) [IsWellOrder ℝ r] :
    IsVitali (Int.fract '' {x | ∀ y ∈ ratClass x, ¬ r y x}) := by
  have hwf : WellFounded r := IsWellOrder.wf
  -- 同一个等价类中两个在 `r` 下最小的元素相等。
  have huniq : ∀ x t m, t ∈ ratClass x → m ∈ ratClass x → (∀ y ∈ ratClass t, ¬ r y t) →
      (∀ y ∈ ratClass m, ¬ r y m) → t = m := by
    intro x t m ht hm htT hmT
    have htm : ratClass t = ratClass m := by
      rw [AC.Ch10.ratClass_eq_of_mem ht, AC.Ch10.ratClass_eq_of_mem hm]
    have h1 : ¬ r m t := htT m (htm ▸ AC.Ch10.self_mem_ratClass m)
    have h2 : ¬ r t m := hmT t (htm ▸ AC.Ch10.self_mem_ratClass t)
    rcases trichotomous_of r t m with h | h | h
    · exact absurd h h2
    · exact h
    · exact absurd h h1
  refine ⟨?_, fun x => ?_⟩
  · -- `t - ⌊t⌋ ∈ [0, 1)`。
    rintro _ ⟨t, -, rfl⟩
    exact ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  -- `m` 是 `x + ℚ` 在 `r` 下的最小元，`m ∈ T`。
  obtain ⟨m, hm, hmin⟩ := hwf.has_min (ratClass x) ⟨x, AC.Ch10.self_mem_ratClass x⟩
  have hmT : ∀ y ∈ ratClass m, ¬ r y m := by
    rw [AC.Ch10.ratClass_eq_of_mem hm]
    exact hmin
  have hvx : Int.fract m ∈ ratClass x := by
    rw [← AC.Ch10.ratClass_eq_of_mem hm]
    exact fract_mem_ratClass m
  refine ⟨Int.fract m, ⟨⟨m, hmT, rfl⟩, hvx⟩, ?_⟩
  -- `T` 的不同元素属于不同的类：`t - ⌊t⌋ ∈ x + ℚ` 推出 `t ∈ x + ℚ`，所以 `t = m`。
  rintro _ ⟨⟨t, htT, rfl⟩, htx⟩
  have ht : t ∈ ratClass x := by
    have h1 := AC.Ch10.ratClass_eq_of_mem (fract_mem_ratClass t)
    have h2 := AC.Ch10.ratClass_eq_of_mem htx
    rw [← h2, h1]
    exact AC.Ch10.self_mem_ratClass t
  rw [huniq x t m ht hm htT hmT]

/-- 定理 38.1 第 2 条：设 `ℝ` 可以良序化。则不存在 `𝒫(ℝ)` 上解决测度问题的测度（定义 10.1）。 -/
theorem not_solvesMeasureProblem_of_wellOrderable (h : AC.Ch07.RealsWellOrderable) :
    ¬ ∃ μ : Set ℝ → ℝ≥0∞, AC.Ch10.SolvesMeasureProblem univ μ := by
  obtain ⟨r, hr⟩ := h
  rintro ⟨μ, hμ⟩
  -- 由定理 10.2，Vitali 集 `V` 不属于任何解的定义域，而 `V ∈ 𝒫(ℝ)`。
  exact (isVitali_fract_of_wellOrder r).not_mem hμ (mem_univ _)

/-! ## 定理 38.2 -/

/-- 定理 38.2：设 `ℝ` 的每个不可数子集都包含非空完全集。则不存在从 `ω₁` 到 `ℝ` 的单射，也不存在从 `ℝ` 到 `ω₁`
的单射。特别地，`ℝ` 不能良序化。 -/
theorem no_omegaOne_of_perfectSubsets
    (h : ∀ B : Set ℝ, ¬ IsCountable B → ∃ P ⊆ B, P.Nonempty ∧ IsPerfectSet P) :
    ¬ Nonempty (Set.Iio (ω₁ : Ordinal.{0}) ↪ ℝ) ∧ ¬ Nonempty (ℝ ↪ Set.Iio (ω₁ : Ordinal.{0})) ∧
      ¬ AC.Ch07.RealsWellOrderable := by
  -- `ℝ` 可以良序化时，由定理 38.1 第 1 条，有不可数而不包含非空完全集的实数集，与假设矛盾。
  have hW : ¬ AC.Ch07.RealsWellOrderable := by
    intro hwo
    obtain ⟨B, ⟨hBu, -⟩, hBP, -⟩ := exists_irregular_of_wellOrderable hwo
    exact hBP (h B hBu)
  -- 单射 `ℝ → ω₁` 沿 `ω₁` 的良序给出 `ℝ` 的良序（命题 3.1）。
  have hR : ¬ Nonempty (ℝ ↪ Set.Iio (ω₁ : Ordinal.{0})) := by
    rintro ⟨f⟩
    have : IsWellOrder (Set.Iio (ω₁ : Ordinal.{0})) (· < ·) := isWellOrder_lt
    exact hW ⟨_, AC.Ch03.isWellOrder_of_injective (· < ·) f f.injective⟩
  refine ⟨?_, hR, hW⟩
  rintro ⟨j⟩
  -- `W = j[ω₁]` 与 `ω₁` 等势，不可数，由假设包含非空完全集 `P`。
  let eW : Set.Iio (ω₁ : Ordinal.{0}) ≃ range j := Equiv.ofInjective j j.injective
  have hWu : ¬ IsCountable (range j) := fun hc =>
    AC.Ch21.not_isCountable_omega_one (isCountable_of_embedding ⟨eW.toEmbedding⟩ hc)
  obtain ⟨P, hPW, hne, hP⟩ := h _ hWu
  -- 由引理 10.4 第 1 条，`P ≈ ℝ`，所以 `ℝ` 单射进 `W`，再单射进 `ω₁`。
  obtain ⟨eP⟩ := AC.Ch10.equiv_real_of_isPerfectSet hP hne
  exact hR ⟨(eP.symm.toEmbedding.trans ⟨inclusion hPW, inclusion_injective hPW⟩).trans
    eW.symm.toEmbedding⟩

/-- 定理 38.2 之后：定理 38.2 的假设在 Lean 中不成立。Lean 中 `ℝ` 可以良序化（第 6 章的
`AC.Ch06.wellOrdering`），由定理 38.1 第 1 条，有不可数而不包含非空完全集的实数集。 -/
theorem not_perfectSubsets :
    ¬ ∀ B : Set ℝ, ¬ IsCountable B → ∃ P ⊆ B, P.Nonempty ∧ IsPerfectSet P := fun h =>
  (no_omegaOne_of_perfectSubsets h).2.2 (AC.Ch06.wellOrdering ℝ)

end AC.Ch38
