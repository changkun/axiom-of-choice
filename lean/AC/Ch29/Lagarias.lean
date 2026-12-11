import AC.Ch29.Continuation
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Defs

/-!
# 第 29 章：因数之和、调和数与 Lagarias 判据（29.4 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 定义 29.6：`σ(n)` 是 Mathlib 的 `σ 1 n`（`ArithmeticFunction.sigma`，正因数的一次幂之和），
  `H_n` 是 Mathlib 的 `harmonic n`，一个有理数。
* 例 29.6：`lagariasBound n` 是 `B(n) = H_n + exp(H_n) log H_n`。
* 定理 29.7：`LagariasCriterion`，只有陈述。

定理 29.6、命题 29.2、推论 29.1、定理 29.8 和推论 29.2 说的是 ZF 的可证性和算术句子的形式，
没有 Lean 声明。
-/

namespace AC.Ch29

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- 定义 29.6：`σ(n)` 是 `n` 的全部正因数之和，即 Mathlib 的 `σ 1 n`（`sigma_one_apply`）。 -/
theorem sigma_one_eq_sum_divisors (n : ℕ) : σ 1 n = ∑ d ∈ n.divisors, d :=
  sigma_one_apply n

/-- 定义 29.6：第 `n` 个调和数 `H_n = ∑_{j=1}^{n} 1/j`，即 Mathlib 的 `harmonic n`。 -/
theorem harmonic_eq_sum (n : ℕ) : harmonic n = ∑ j ∈ Finset.range n, (1 : ℚ) / (j + 1) := by
  simp [harmonic]

/-- 例 29.6 中的 `B(n) = H_n + exp(H_n) log H_n`。`exp` 和 `log` 是 Mathlib 的 `Real.exp` 和 `Real.log`。 -/
noncomputable def lagariasBound (n : ℕ) : ℝ :=
  (harmonic n : ℝ) + Real.exp (harmonic n) * Real.log (harmonic n)

/-- 定理 29.7 第 2 条：对每个正整数 `n`，`σ(n) ≤ H_n + exp(H_n) log H_n`。 -/
def LagariasInequality : Prop :=
  ∀ n : ℕ, 0 < n → (σ 1 n : ℝ) ≤ lagariasBound n

/-- 定理 29.7 第 3 条：第 2 条成立，并且等号只在 `n = 1` 时成立。 -/
def LagariasInequalityStrict : Prop :=
  LagariasInequality ∧ ∀ n : ℕ, 0 < n → (σ 1 n : ℝ) = lagariasBound n → n = 1

/-- 定理 29.7（Lagarias 判据）：黎曼猜想（定义 29.5）、第 2 条和第 3 条三者等价。
`List.TFAE` 说列表中的命题两两等价。尚无 Lean 形式化证明：缺 Robin 关于 `σ(n)` 与 `e^γ n log log n` 的两个结果
（它们建立在 ζ 的零点和素数分布的估计上）、Lagarias 的两个引理和 `n ≤ 5040` 的计算。 -/
def LagariasCriterion : Prop :=
  List.TFAE [RiemannHypothesisStrip, LagariasInequality, LagariasInequalityStrict]

/-- 例 29.6：`n = 1` 时 `B(1) = 1 = σ(1)`，等号成立。 -/
theorem lagariasBound_one : lagariasBound 1 = 1 ∧ (σ 1 1 : ℝ) = 1 := by
  refine ⟨by simp [lagariasBound], by simp⟩

end AC.Ch29
