import AC.Ch29.Lagarias
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# 第 29 章的 Lean 题（习题 29.8）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

习题 29.8 是习题 29.1 的 Lean 写法：`σ(2) ≤ H_2 + exp(H_2) log H_2`。`exp` 的下界取级数的前四项
（Mathlib 的 `Real.sum_le_exp_of_nonneg`），`log` 的下界取命题 29.2 证明中的级数
`log x = 2 ∑ y^{2j+1}/(2j+1)`（`Real.hasSum_log_sub_log_of_abs_lt_one`）的第一项。
-/

namespace AC.Ch29.Exercises

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- 习题 29.8 的第一步：`exp(3/2) ≥ 1 + 3/2 + (3/2)^2/2 + (3/2)^3/6 = 67/16`。 -/
theorem exp_three_halves_ge : (67 / 16 : ℝ) ≤ Real.exp (3 / 2) := by
  have h := Real.sum_le_exp_of_nonneg (x := (3 / 2 : ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- 习题 29.8 的第二步：`x = 3/2` 时 `y = (x-1)/(x+1) = 1/5`，`log(3/2) ≥ 2y = 2/5`。
级数的各项非负，部分和不超过级数的和。 -/
theorem log_three_halves_ge : (2 / 5 : ℝ) ≤ Real.log (3 / 2) := by
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (x := (1 / 5 : ℝ)) (by norm_num [abs_of_pos])
  have hle := sum_le_hasSum (Finset.range 1) (fun i _ => by positivity) h
  have hlog : Real.log (1 + 1 / 5) - Real.log (1 - 1 / 5) = Real.log (3 / 2) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [hlog] at hle
  norm_num at hle
  linarith

/-- 习题 29.8：`σ(2) ≤ H_2 + exp(H_2) log H_2`，即定理 29.7 第 2 条在 `n = 2` 时成立。
`σ(2) = 3`，`H_2 = 3/2`，`B(2) ≥ 3/2 + (67/16)(2/5) > 3`。 -/
theorem sigma_two_le : (σ 1 2 : ℝ) ≤ lagariasBound 2 := by
  have hσ : (σ 1 2 : ℝ) = 3 := by
    rw [sigma_one_apply]
    norm_num [show Nat.divisors 2 = {1, 2} by decide]
  have hH : ((harmonic 2 : ℚ) : ℝ) = 3 / 2 := by
    norm_num [harmonic, Finset.sum_range_succ]
  rw [hσ, lagariasBound, hH]
  have h1 := exp_three_halves_ge
  have h2 := log_three_halves_ge
  nlinarith

end AC.Ch29.Exercises
