import AC.Ch40.Bell

/-!
# 第 40 章的 Lean 题（习题 40.9）的解答

推论 40.1 的 Lean 证明 `AC.Ch40.no_singletModel` 取 0 度、45 度、90 度、-45 度四个方向。这里改用
习题 40.7 第 2 条的四个方向：`a` 在 0 度、`b` 在 30 度、`a'` 在 60 度、`b'` 在 -30 度。量子力学的
预言值是 `E(AB) = E(AB') = E(A'B) = -cos 30° = -√3/2`，`E(A'B') = -cos 90° = 0`，
命题 40.4 的左边是 `-3√3/2`，绝对值大于 `2`（`chsh_value_thirty`）。由它再次得到推论 40.1
（`no_singletModel_thirty`）。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch40.Exercises

universe u

open MeasureTheory

/-- 习题 40.9：单态的量子力学预言 `E(a, b) = -cos (a - b)` 在 `a`、`b`、`a'`、`b'` 依次为 0 度、30 度、
60 度、-30 度时代入命题 40.4 的左边，得到 `-3√3/2`，它的绝对值大于 `2`。 -/
theorem chsh_value_thirty :
    let E : ℝ → ℝ → ℝ := fun a b => -Real.cos (a - b)
    E 0 (Real.pi / 6) + E 0 (-(Real.pi / 6)) + E (Real.pi / 3) (Real.pi / 6) -
        E (Real.pi / 3) (-(Real.pi / 6)) = -(3 * √3 / 2) ∧ 2 < |-(3 * √3 / 2)| := by
  intro E
  have e1 : Real.cos (0 - Real.pi / 6) = √3 / 2 := by
    rw [zero_sub, Real.cos_neg, Real.cos_pi_div_six]
  have e2 : Real.cos (0 - -(Real.pi / 6)) = √3 / 2 := by
    rw [zero_sub, neg_neg, Real.cos_pi_div_six]
  have e3 : Real.cos (Real.pi / 3 - Real.pi / 6) = √3 / 2 := by
    rw [show Real.pi / 3 - Real.pi / 6 = Real.pi / 6 by ring, Real.cos_pi_div_six]
  have e4 : Real.cos (Real.pi / 3 - -(Real.pi / 6)) = 0 := by
    rw [show Real.pi / 3 - -(Real.pi / 6) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  refine ⟨?_, ?_⟩
  · simp only [E, e1, e2, e3, e4]
    ring
  · -- `√3 > 4/3`，因为 `3 > 16/9`。
    have hs : (4 / 3 : ℝ) < √3 := by
      rw [show (4 / 3 : ℝ) = √(16 / 9) by
        rw [show (16 / 9 : ℝ) = (4 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [abs_neg, abs_of_pos (by positivity)]
    linarith

/-- 习题 40.9：由 `chsh_value_thirty`、命题 40.4 的 `chsh` 和 `corr_of_isSingletModel` 再次得到
推论 40.1，不引用 `no_singletModel`。 -/
theorem no_singletModel_thirty :
    ¬ ∃ (Λ : Type u) (_ : MeasurableSpace Λ) (ρ : Measure Λ) (A B : ℝ → Λ → ℤ),
      IsSingletModel ρ A B := by
  rintro ⟨Λ, _, ρ, A, B, h⟩
  have := h.1
  have hc := chsh ρ (h.2.1 0) (h.2.1 (Real.pi / 3)) (h.2.2.1 (Real.pi / 6))
    (h.2.2.1 (-(Real.pi / 6)))
  rw [corr_of_isSingletModel h, corr_of_isSingletModel h, corr_of_isSingletModel h,
    corr_of_isSingletModel h] at hc
  obtain ⟨hv, hgt⟩ := chsh_value_thirty
  simp only at hv
  rw [hv] at hc
  linarith

end AC.Ch40.Exercises
