import AC.Ch29.Lagarias
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Order.Floor

/-!
# 第 29 章：命题 29.2 证明中的有理上界（29.4 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

命题 29.2 说的是 ZF 的可证性和 `Π⁰₁` 句子，没有 Lean 声明。这里是它的证明中关于实数的部分：
有理数 `E(x, k)`、`G(x, k)`、`U(n, k)` 由有限次有理运算算出（`expUpper`、`logUpper`、`lagariasUpper`），
`exp x ≤ E(x, k) ≤ exp x + 2x^{k+1}/(k+1)!`，`log x ≤ G(x, k) ≤ log x + 2y^{2k+1}/(1 - y^2)`，
并且定理 29.7 第 2 条等价于"对每个正整数 `n` 和每个 `k`，`σ(n) ≤ U(n, k)`"。
"这是一个 `Π⁰₁` 句子"和"ZF 证明这个等价"没有形式化。
-/

namespace AC.Ch29

open ArithmeticFunction Filter Finset Topology
open scoped ArithmeticFunction.sigma Nat

/-- 命题 29.2 的证明中的 `E(x, k) = ∑_{j=0}^{k} x^j/j! + 2x^{k+1}/(k+1)!`。 -/
def expUpper (x : ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ range (k + 1), x ^ j / j ! + 2 * x ^ (k + 1) / (k + 1) !

/-- 命题 29.2 的证明中的 `G(x, k) = 2∑_{j<k} y^{2j+1}/(2j+1) + 2y^{2k+1}/(1-y^2)`，`y = (x-1)/(x+1)`。 -/
def logUpper (x : ℚ) (k : ℕ) : ℚ :=
  2 * ∑ j ∈ range k, ((x - 1) / (x + 1)) ^ (2 * j + 1) / (2 * j + 1) +
    2 * ((x - 1) / (x + 1)) ^ (2 * k + 1) / (1 - ((x - 1) / (x + 1)) ^ 2)

/-- 命题 29.2 的证明中的 `U(n, k) = H_n + E(H_n, k + 2n) G(H_n, k)`，一个有理数。 -/
def lagariasUpper (n k : ℕ) : ℚ :=
  harmonic n + expUpper (harmonic n) (k + 2 * n) * logUpper (harmonic n) k

/-- 命题 29.2 的证明：`E(x, k)` 作为实数。 -/
lemma expUpper_cast (x : ℚ) (k : ℕ) : (expUpper x k : ℝ) =
    ∑ j ∈ range (k + 1), (x : ℝ) ^ j / j ! + 2 * (x : ℝ) ^ (k + 1) / (k + 1) ! := by
  simp [expUpper]

/-- 命题 29.2 的证明：`G(x, k)` 作为实数。 -/
lemma logUpper_cast (x : ℚ) (k : ℕ) : (logUpper x k : ℝ) =
    2 * ∑ j ∈ range k, (((x : ℝ) - 1) / ((x : ℝ) + 1)) ^ (2 * j + 1) / (2 * j + 1) +
      2 * (((x : ℝ) - 1) / ((x : ℝ) + 1)) ^ (2 * k + 1) / (1 - (((x : ℝ) - 1) / ((x : ℝ) + 1)) ^ 2) := by
  simp [logUpper]

/-- 命题 29.2 的证明：对 `x ≥ 0` 和满足 `k ≥ 2x` 的 `k`，`exp x ≤ E(x, k) ≤ exp x + 2x^{k+1}/(k+1)!`。
`exp x` 中第 `k` 项以后的部分不超过 `2x^{k+1}/(k+1)!`（Mathlib 的 `Complex.exp_bound'`），
前 `k + 1` 项之和不超过 `exp x`（`Real.sum_le_exp_of_nonneg`）。 -/
lemma exp_le_expUpper {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 2 * x ≤ k) :
    Real.exp x ≤ ∑ j ∈ range (k + 1), x ^ j / j ! + 2 * x ^ (k + 1) / (k + 1) ! ∧
      ∑ j ∈ range (k + 1), x ^ j / j ! + 2 * x ^ (k + 1) / (k + 1) ! ≤
        Real.exp x + 2 * x ^ (k + 1) / (k + 1) ! := by
  have hcond : ‖(x : ℂ)‖ / ((k + 1).succ : ℕ) ≤ 1 / 2 := by
    rw [Complex.norm_of_nonneg hx, div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have hb := Complex.exp_bound' hcond
  have hreal : Complex.exp (x : ℂ) - ∑ m ∈ range (k + 1), (x : ℂ) ^ m / m ! =
      ((Real.exp x - ∑ m ∈ range (k + 1), x ^ m / m ! : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_exp]
    rfl
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, Complex.norm_of_nonneg hx] at hb
  have hS := Real.sum_le_exp_of_nonneg hx (k + 1)
  have hT : x ^ (k + 1) / (k + 1) ! * 2 = 2 * x ^ (k + 1) / (k + 1) ! := by ring
  rw [hT] at hb
  constructor
  · linarith [(abs_le.1 hb).2]
  · linarith

/-- 命题 29.2 的证明：对 `x ≥ 1`，`y = (x-1)/(x+1)`，`log x ≤ G(x, k) ≤ log x + 2y^{2k+1}/(1-y^2)`。
由 `log x = 2∑_{j≥0} y^{2j+1}/(2j+1)`（Mathlib 的 `Real.hasSum_log_sub_log_of_abs_lt_one`），
第 `k` 项以后的部分非负，并且不超过 `2∑_{j≥k} y^{2j+1} = 2y^{2k+1}/(1-y^2)`。 -/
lemma log_le_logUpper {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    Real.log x ≤ 2 * ∑ j ∈ range k, ((x - 1) / (x + 1)) ^ (2 * j + 1) / (2 * j + 1) +
        2 * ((x - 1) / (x + 1)) ^ (2 * k + 1) / (1 - ((x - 1) / (x + 1)) ^ 2) ∧
      2 * ∑ j ∈ range k, ((x - 1) / (x + 1)) ^ (2 * j + 1) / (2 * j + 1) +
        2 * ((x - 1) / (x + 1)) ^ (2 * k + 1) / (1 - ((x - 1) / (x + 1)) ^ 2) ≤
        Real.log x + 2 * ((x - 1) / (x + 1)) ^ (2 * k + 1) / (1 - ((x - 1) / (x + 1)) ^ 2) := by
  set y := (x - 1) / (x + 1) with hy
  have hx1 : 0 < x + 1 := by linarith
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hx1.le
  have hy1 : y < 1 := by rw [hy, div_lt_one hx1]; linarith
  have hy2 : y ^ 2 < 1 := by nlinarith
  have hy2' : 0 < 1 - y ^ 2 := by linarith
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (x := y) (by rw [abs_of_nonneg hy0]; exact hy1)
  have hlog : Real.log (1 + y) - Real.log (1 - y) = Real.log x := by
    rw [← Real.log_div (by linarith) (by linarith)]
    congr 1
    rw [hy]
    field_simp
    ring
  rw [hlog] at h
  set f : ℕ → ℝ := fun j => 2 * (1 / (2 * j + 1)) * y ^ (2 * j + 1) with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j => by positivity
  -- 前 `k` 项之和与尾部。
  have hsplit := h.summable.sum_add_tsum_nat_add k
  rw [h.tsum_eq] at hsplit
  have hP : ∑ j ∈ range k, f j = 2 * ∑ j ∈ range k, y ^ (2 * j + 1) / (2 * j + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [hf]
    ring
  set T := ∑' j, f (j + k) with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun j => hf0 (j + k)
  have hTR : T ≤ 2 * y ^ (2 * k + 1) / (1 - y ^ 2) := by
    have hg : Summable fun j : ℕ => 2 * y ^ (2 * k + 1) * (y ^ 2) ^ j :=
      (summable_geometric_of_lt_one (by positivity) hy2).mul_left _
    have hle : ∀ j, f (j + k) ≤ 2 * y ^ (2 * k + 1) * (y ^ 2) ^ j := by
      intro j
      simp only [hf]
      have hpow : y ^ (2 * (↑(j + k) : ℕ) + 1) = y ^ (2 * k + 1) * (y ^ 2) ^ j := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
      have hpow' : y ^ (2 * ((j + k : ℕ) : ℝ) + 1) = y ^ (2 * k + 1) * (y ^ 2) ^ j := by
        exact_mod_cast hpow
      have hinv : 1 / (2 * ((j + k : ℕ) : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ ((j + k : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hA : 0 ≤ y ^ (2 * k + 1) * (y ^ 2) ^ j := by positivity
      calc 2 * (1 / (2 * ((j + k : ℕ) : ℝ) + 1)) * y ^ (2 * (j + k) + 1)
          = 2 * (1 / (2 * ((j + k : ℕ) : ℝ) + 1)) * (y ^ (2 * k + 1) * (y ^ 2) ^ j) := by
            rw [← hpow]
        _ ≤ 2 * 1 * (y ^ (2 * k + 1) * (y ^ 2) ^ j) := by gcongr
        _ = 2 * y ^ (2 * k + 1) * (y ^ 2) ^ j := by ring
    calc T ≤ ∑' j : ℕ, 2 * y ^ (2 * k + 1) * (y ^ 2) ^ j :=
          ((summable_nat_add_iff k).2 h.summable).tsum_le_tsum hle hg
      _ = 2 * y ^ (2 * k + 1) / (1 - y ^ 2) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hy2, div_eq_mul_inv]
  rw [← hP]
  constructor <;> linarith

/-- 命题 29.2 的证明：对正整数 `n`，`1 ≤ H_n`。 -/
lemma one_le_harmonic {n : ℕ} (hn : 0 < n) : (1 : ℚ) ≤ harmonic n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [harmonic_succ]
    have : (0 : ℚ) ≤ (↑(m + 1))⁻¹ := by positivity
    linarith

/-- 命题 29.2 的证明：`H_n ≤ n`。 -/
lemma harmonic_le_self (n : ℕ) : harmonic n ≤ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ]
    have : ((↑(m + 1) : ℚ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos m)
    push_cast at this ⊢
    linarith

/-- 命题 29.2 的证明：`U(n, k) ≥ B(n)`，由上面的两个估计，`E ≥ exp H_n ≥ 0`，`G ≥ log H_n ≥ 0`。 -/
lemma lagariasBound_le_upper {n : ℕ} (hn : 0 < n) (k : ℕ) :
    lagariasBound n ≤ (lagariasUpper n k : ℝ) := by
  have hH1 : (1 : ℝ) ≤ harmonic n := by exact_mod_cast one_le_harmonic hn
  have hHn : (harmonic n : ℝ) ≤ n := by exact_mod_cast harmonic_le_self n
  have hk : 2 * (harmonic n : ℝ) ≤ ((k + 2 * n : ℕ) : ℝ) := by push_cast; nlinarith
  obtain ⟨hE, -⟩ := exp_le_expUpper (by linarith) hk
  obtain ⟨hG, -⟩ := log_le_logUpper hH1 k
  rw [lagariasBound, lagariasUpper]
  push_cast [expUpper_cast, logUpper_cast]
  have hlog0 := Real.log_nonneg hH1
  have hexp0 := Real.exp_pos (harmonic n : ℝ)
  nlinarith [mul_le_mul hE hG hlog0 (hexp0.le.trans hE)]

/-- 命题 29.2 的证明：`k` 增大时 `U(n, k)` 趋于 `B(n)`。 -/
lemma tendsto_lagariasUpper {n : ℕ} (hn : 0 < n) :
    Tendsto (fun k => (lagariasUpper n k : ℝ)) atTop (𝓝 (lagariasBound n)) := by
  have hH1 : (1 : ℝ) ≤ harmonic n := by exact_mod_cast one_le_harmonic hn
  have hHn : (harmonic n : ℝ) ≤ n := by exact_mod_cast harmonic_le_self n
  set H : ℝ := ((harmonic n : ℚ) : ℝ) with hHdef
  set y := (H - 1) / (H + 1) with hy
  have hx1 : 0 < H + 1 := by linarith
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hx1.le
  have hy1 : y < 1 := by rw [hy, div_lt_one hx1]; linarith
  have hy2' : 0 < 1 - y ^ 2 := by nlinarith
  -- `E(H_n, k + 2n)` 趋于 `exp H_n`。
  have hEt : Tendsto (fun k : ℕ => (expUpper (harmonic n) (k + 2 * n) : ℝ)) atTop
      (𝓝 (Real.exp H)) := by
    have hT : Tendsto (fun k : ℕ => 2 * (H ^ (k + 2 * n + 1) / (k + 2 * n + 1) !)) atTop (𝓝 0) := by
      have := ((FloorSemiring.tendsto_pow_div_factorial_atTop H).comp
        (tendsto_add_atTop_nat (2 * n + 1))).const_mul 2
      simpa [Function.comp_def, add_assoc] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := Real.exp H)).add hT) (fun k => ?_) (fun k => ?_)
    · have hk : 2 * H ≤ ((k + 2 * n : ℕ) : ℝ) := by push_cast; nlinarith
      have := (exp_le_expUpper (by linarith) hk).1
      rw [expUpper_cast]
      exact this
    · have hk : 2 * H ≤ ((k + 2 * n : ℕ) : ℝ) := by push_cast; nlinarith
      have := (exp_le_expUpper (by linarith) hk).2
      rw [expUpper_cast]
      simp only
      rw [← mul_div_assoc]
      exact this
  -- `G(H_n, k)` 趋于 `log H_n`。
  have hGt : Tendsto (fun k : ℕ => (logUpper (harmonic n) k : ℝ)) atTop (𝓝 (Real.log H)) := by
    have hR : Tendsto (fun k : ℕ => 2 * y ^ (2 * k + 1) / (1 - y ^ 2)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
        tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) tendsto_id
      have := (((tendsto_pow_atTop_nhds_zero_of_lt_one hy0 hy1).comp h2).const_mul 2).div_const
        (1 - y ^ 2)
      simpa [Function.comp_def] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := Real.log H)).add hR) (fun k => ?_) (fun k => ?_)
    · rw [logUpper_cast]
      exact (log_le_logUpper hH1 k).1
    · rw [logUpper_cast]
      exact (log_le_logUpper hH1 k).2
  have := (tendsto_const_nhds (x := H)).add (hEt.mul hGt)
  refine this.congr' (Eventually.of_forall fun k => ?_)
  simp [lagariasUpper, H]

/-- 命题 29.2 证明中的等价：定理 29.7 第 2 条（对每个正整数 `n`，`σ(n) ≤ H_n + exp(H_n) log H_n`）成立，
当且仅当对每个正整数 `n` 和每个 `k`，`σ(n) ≤ U(n, k)`。右边只比较自然数 `σ(n)` 和有理数 `U(n, k)`。
证明按正文：从左到右由 `U ≥ B`；如果某个 `n` 使 `σ(n) > B(n)`，取 `k` 使 `U(n, k) < σ(n)`。 -/
theorem lagariasInequality_iff_upper :
    LagariasInequality ↔ ∀ n k : ℕ, 0 < n → (σ 1 n : ℚ) ≤ lagariasUpper n k := by
  constructor
  · intro h n k hn
    have h1 := h n hn
    have h2 := lagariasBound_le_upper hn k
    have : ((σ 1 n : ℚ) : ℝ) ≤ ((lagariasUpper n k : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · intro h n hn
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ := ((tendsto_lagariasUpper hn).eventually (gt_mem_nhds hlt)).exists
    have := h n k hn
    have : ((σ 1 n : ℚ) : ℝ) ≤ ((lagariasUpper n k : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith

end AC.Ch29
