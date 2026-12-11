import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Basic

/-!
# 第 35 章 非构造性存在证明

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。Mathlib 的实数也经过它，所以命题 35.1 的两个证明的
公理报告相同，报告分不出哪一个是构造性的。

* 命题 35.1：两个证明。`exists_irrational_rpow_rat` 验证所举的例子 `a = √2`，`b = log₂ 9`，
  按正文证明 `log₂ 9` 是无理数、`√2 ^ log₂ 9 = 3`；`exists_irrational_rpow_rat_of_cases` 是例 35.2
  的证明，先证明两对候选中有一对满足要求（`sqrt_two_cases`），不说是哪一对。
* 命题 35.2：第 1 条引用 Mathlib 的 Hilbert 基定理 `MvPolynomial.isNoetherianRing`，第 2 条按正文
  由第 1 条推出。
* `Exercises`：习题 35.8 的解答。
-/

namespace AC.Ch35

universe u

open Real

/-! ## 命题 35.1 -/

/-- 命题 35.1 的第二个证明：`log₂ 9` 是无理数。设它等于有理数 `q = p / d`，`d > 0`；由 `2 ^ q = 9`，
两边取 `d` 次方得 `2 ^ p = 9 ^ d`，左边是偶数，右边是奇数，矛盾。 -/
theorem irrational_logb_two_nine : Irrational (logb 2 9) := by
  -- `Irrational x` 是"`x` 不等于任何有理数"，证明设 `x = q` 而推出矛盾。
  rintro ⟨q, hq⟩
  have hpos : (0 : ℝ) < q := hq ▸ logb_pos (by norm_num) (by norm_num)
  -- `2 ^ q = 9`。
  have h9 : (2 : ℝ) ^ (q : ℝ) = 9 := by
    rw [hq]
    exact rpow_logb (by norm_num) (by norm_num) (by norm_num)
  -- `q = p / d`，`p = q.num > 0`，`d = q.den > 0`。
  have hnum : 0 < q.num := Rat.num_pos.2 (by exact_mod_cast hpos)
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = q.num := ⟨q.num.toNat, Int.toNat_of_nonneg hnum.le⟩
  have hp1 : 1 ≤ p := by omega
  have hqd : (q : ℝ) * q.den = p := by
    have := Rat.mul_den_eq_num q
    rw [← hp] at this
    exact_mod_cast this
  -- 两边取 `d` 次方：`2 ^ p = 9 ^ d`。
  have hpow : (2 : ℝ) ^ p = 9 ^ q.den := by
    rw [← h9, ← rpow_natCast ((2 : ℝ) ^ (q : ℝ)), ← rpow_mul (by norm_num), hqd, rpow_natCast]
  have hnat : 2 ^ p = 9 ^ q.den := by exact_mod_cast hpow
  -- 左边是偶数，右边是奇数。
  have hodd : Odd (9 ^ q.den) := (by decide : Odd 9).pow
  rw [← hnat] at hodd
  exact Nat.not_even_iff_odd.2 hodd ((Nat.even_pow' (by omega)).2 even_two)

/-- 命题 35.1 的第二个证明：`√2 ^ log₂ 9 = 2 ^ (½ log₂ 9) = 2 ^ log₂ 3 = 3`。 -/
theorem sqrt_two_rpow_logb_two_nine : √2 ^ logb 2 9 = 3 := by
  have h93 : logb 2 9 = 2 * logb 2 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, logb_pow]
    norm_num
  rw [sqrt_eq_rpow, ← rpow_mul (by norm_num), h93, ← mul_assoc]
  norm_num [rpow_logb]

/-- 命题 35.1：存在无理数 `a`、`b`（`a > 0`，实数的乘方 `a ^ b` 在 `a > 0` 时按通常的方式定义），
使 `a ^ b` 是有理数。这是第二个证明：验证所举的例子 `a = √2`，`b = log₂ 9`，`a ^ b = 3`。 -/
theorem exists_irrational_rpow_rat :
    ∃ a b : ℝ, 0 < a ∧ Irrational a ∧ Irrational b ∧ ∃ q : ℚ, a ^ b = q :=
  ⟨√2, logb 2 9, by positivity, irrational_sqrt_two, irrational_logb_two_nine, 3, by
    rw [sqrt_two_rpow_logb_two_nine]; norm_num⟩

/-- 命题 35.1 的第一个证明，即例 35.2 的论证：对"`√2 ^ √2` 是有理数"用排中律，得到两种情形之一。
第一种情形中 `(√2, √2)` 满足要求；第二种情形中 `√2 ^ √2` 是无理数，`(√2 ^ √2) ^ √2 = 2`，
`(√2 ^ √2, √2)` 满足要求。证明不说是哪一种。 -/
theorem sqrt_two_cases :
    (∃ q : ℚ, √2 ^ √2 = q) ∨ (Irrational (√2 ^ √2) ∧ (√2 ^ √2) ^ √2 = 2) := by
  by_cases h : Irrational (√2 ^ √2)
  · -- `(√2 ^ √2) ^ √2 = √2 ^ (√2 · √2) = √2 ^ 2 = 2`。
    refine Or.inr ⟨h, ?_⟩
    rw [← rpow_mul (sqrt_nonneg 2), mul_self_sqrt (by norm_num)]
    norm_num
  · -- `√2 ^ √2` 不是无理数，即等于某个有理数。
    left
    unfold Irrational at h
    push Not at h
    obtain ⟨q, hq⟩ := h
    exact ⟨q, hq.symm⟩

/-- 命题 35.1 的第一个证明（例 35.2）：由 `sqrt_two_cases` 的两种情形分别给出 `a`、`b`。 -/
theorem exists_irrational_rpow_rat_of_cases :
    ∃ a b : ℝ, 0 < a ∧ Irrational a ∧ Irrational b ∧ ∃ q : ℚ, a ^ b = q := by
  rcases sqrt_two_cases with ⟨q, hq⟩ | ⟨h, h2⟩
  · exact ⟨√2, √2, by positivity, irrational_sqrt_two, irrational_sqrt_two, q, hq⟩
  · exact ⟨√2 ^ √2, √2, by positivity, h, irrational_sqrt_two, 2, by rw [h2]; norm_num⟩

/-! ## 命题 35.2 -/

/-- 命题 35.2 第 1 条（Hilbert 有限基定理）：域 `K` 上 `n` 个变量的多项式环
`K[x_1, …, x_n]`（Mathlib 的 `MvPolynomial (Fin n) K`）的每个理想都是有限生成的，即它是 Noether 环
（定义 8.6）。引用 Mathlib 的 `MvPolynomial.isNoetherianRing` 和 `isNoetherianRing_iff_ideal_fg`。 -/
theorem ideal_fg (K : Type u) [Field K] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)) : I.FG :=
  (isNoetherianRing_iff_ideal_fg _).1 inferInstance I

/-- 命题 35.2 第 2 条的证明：由全体 `φ k` 生成的理想中的每个元素是有限和
`a_1 φ_{k_1} + ⋯ + a_r φ_{k_r}`，所以属于前 `m` 项生成的理想，`m` 大于出现的每个下标。 -/
theorem exists_mem_span_initial {R : Type u} [CommRing R] (φ : ℕ → R) {x : R}
    (hx : x ∈ Ideal.span (Set.range φ)) : ∃ m, x ∈ Ideal.span (φ '' Set.Iio m) := by
  -- 前 `a` 项生成的理想包含于前 `b` 项生成的理想，`a ≤ b`。
  have mono : ∀ {a b : ℕ}, a ≤ b → Ideal.span (φ '' Set.Iio a) ≤ Ideal.span (φ '' Set.Iio b) :=
    fun hab => Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio hab))
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨i + 1, Ideal.subset_span ⟨i, Nat.lt_succ_self i, rfl⟩⟩
  | zero => exact ⟨0, Ideal.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨max a b, Ideal.add_mem _ (mono (le_max_left a b) ha) (mono (le_max_right a b) hb)⟩
  | smul c x _ hx =>
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, Ideal.mul_mem_left _ c hm⟩

/-- 命题 35.2 第 2 条：对 `K[x_1, …, x_n]` 中的每个序列 `φ`，存在 `m`，使每个 `φ k` 都属于前 `m` 项
生成的理想。Lean 的序列从 `φ 0` 开始，正文的 `φ_k` 是 `φ (k - 1)`，`(φ_1, …, φ_m)` 是
`Ideal.span (φ '' Set.Iio m)`。按正文：全体 `φ k` 生成的理想 `J` 由第 1 条有限生成，
对每个生成元取一个表示，`m` 取这些表示中的最大下标。 -/
theorem exists_mem_span_iio (K : Type u) [Field K] (n : ℕ) (φ : ℕ → MvPolynomial (Fin n) K) :
    ∃ m, ∀ k, φ k ∈ Ideal.span (φ '' Set.Iio m) := by
  classical
  -- 由第 1 条，`J = (g_1, …, g_t)`。
  obtain ⟨s, hs⟩ := ideal_fg K n (Ideal.span (Set.range φ))
  -- 对有限多个生成元逐个取表示，`m` 取最大的下标。
  have hm : ∀ t : Finset (MvPolynomial (Fin n) K), (∀ g ∈ t, g ∈ Ideal.span (Set.range φ)) →
      ∃ m, ∀ g ∈ t, g ∈ Ideal.span (φ '' Set.Iio m) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ => ⟨0, by simp⟩
    | insert g t _ ih =>
      intro ht
      obtain ⟨a, ha⟩ := ih (fun x hx => ht x (Finset.mem_insert_of_mem hx))
      obtain ⟨b, hb⟩ := exists_mem_span_initial φ (ht g (Finset.mem_insert_self g t))
      refine ⟨max a b, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio (le_max_right a b))) hb
      · exact Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio (le_max_left a b))) (ha x hx)
  obtain ⟨m, hm⟩ := hm s (fun g hg => hs ▸ Submodule.subset_span (Finset.mem_coe.2 hg))
  -- `J = (g_1, …, g_t) ⊆ (φ_1, …, φ_m)`。
  refine ⟨m, fun k => ?_⟩
  have hk : φ k ∈ Ideal.span (Set.range φ) := Ideal.subset_span ⟨k, rfl⟩
  rw [← hs] at hk
  exact (Ideal.span_le.2 fun g hg => hm g hg) hk

namespace Exercises

/-- 习题 35.8 第 1 问（习题 35.2 第 1 小题）：`k ≥ 3` 是奇数时，`log₂ k²` 是无理数。
改写 `irrational_logb_two_nine` 的证明：`2 ^ p = (k ^ 2) ^ d`，左边是偶数，右边是奇数。 -/
theorem irrational_logb_two_sq {k : ℕ} (hk : Odd k) (h3 : 3 ≤ k) :
    Irrational (Real.logb 2 ((k : ℝ) ^ 2)) := by
  rintro ⟨q, hq⟩
  have hk1 : (1 : ℝ) < (k : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast h3
    nlinarith
  have hpos : (0 : ℝ) < q := hq ▸ logb_pos (by norm_num) hk1
  have hK : (2 : ℝ) ^ (q : ℝ) = (k : ℝ) ^ 2 := by
    rw [hq]
    exact rpow_logb (by norm_num) (by norm_num) (by positivity)
  have hnum : 0 < q.num := Rat.num_pos.2 (by exact_mod_cast hpos)
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = q.num := ⟨q.num.toNat, Int.toNat_of_nonneg hnum.le⟩
  have hqd : (q : ℝ) * q.den = p := by
    have := Rat.mul_den_eq_num q
    rw [← hp] at this
    exact_mod_cast this
  have hpow : (2 : ℝ) ^ p = ((k : ℝ) ^ 2) ^ q.den := by
    rw [← hK, ← rpow_natCast ((2 : ℝ) ^ (q : ℝ)), ← rpow_mul (by norm_num), hqd, rpow_natCast]
  have hnat : 2 ^ p = (k ^ 2) ^ q.den := by exact_mod_cast hpow
  -- 右边是奇数的幂，是奇数；左边是偶数。
  have hodd : Odd ((k ^ 2) ^ q.den) := (hk.pow).pow
  rw [← hnat] at hodd
  exact Nat.not_even_iff_odd.2 hodd ((Nat.even_pow' (by omega)).2 even_two)

/-- 习题 35.8 第 2 问（习题 35.2 第 1 小题）：`k > 0` 时 `√2 ^ log₂ k² = k`。 -/
theorem sqrt_two_rpow_logb_two_sq {k : ℕ} (hk : 0 < k) :
    √2 ^ Real.logb 2 ((k : ℝ) ^ 2) = k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [logb_pow, sqrt_eq_rpow, ← rpow_mul (by norm_num)]
  rw [show (1 : ℝ) / 2 * ((2 : ℕ) * logb 2 k) = logb 2 k by push_cast; ring]
  exact rpow_logb (by norm_num) (by norm_num) hk'

end Exercises

end AC.Ch35
