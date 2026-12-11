import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# 第 29 章：级数、幂与 η 函数（29.1 节、29.2 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 定义 29.1：Mathlib 的复数幂 `(x : ℂ) ^ (-s)` 对正实数 `x` 就是 `exp (-s log x)`（`ofReal_cpow_neg`）。
* 定义 29.2：`zetaSeries`，实部大于 1 时的级数。
* 定理 29.1：`zetaSeries_summable_norm`，按正文把 `2^k ≤ n < 2^{k+1}` 的项分为一组。
* 定理 29.2：`norm_cpow_sub_cpow_le`（第 1 条，用积分），`eta_tendsto` 和 `norm_eta_sub_le`
  （第 2 条，把相邻两项配成一对；`eta_eq_tsum_conditional` 说 `η(s)` 也是 Mathlib 按部分和求的和），
  `eta_eq_mul_zetaSeries`（第 3 条）。

级数的第 `n` 项在正文中是 `n^{-s}`，`n` 从 `1` 起；这里写成 `(n + 1)^{-s}`，`n` 从 `0` 起。
-/

namespace AC.Ch29

open Complex Filter Finset Topology

/-- 定义 29.1：对正实数 `x` 和复数 `s`，Mathlib 的复数幂 `(x : ℂ) ^ (-s)` 等于 `exp (-s log x)`，
即正文的 `x^{-s}`。 -/
theorem ofReal_cpow_neg {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (-s) = Complex.exp (-s * Real.log x) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le, mul_comm]

/-- 定义 29.2：实部大于 1 时，`ζ(s) = ∑_{n≥1} n^{-s}`。第 `n` 项写成 `(n + 1)^{-s}`。
Mathlib 的 `∑'` 对不收敛的级数取值 `0`，这个定义只在实部大于 1 时使用。 -/
noncomputable def zetaSeries (s : ℂ) : ℂ := ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-s)

/-- 定理 29.1 的证明用到：正整数 `n` 的 `-s` 次幂的模是 `n^{-Re s}`。 -/
lemma norm_natCast_cpow_neg {n : ℕ} (hn : 0 < n) (s : ℂ) :
    ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
  rw [norm_natCast_cpow_of_pos hn, Complex.neg_re]

/-- 定理 29.1 的证明用到：`2^k` 个 `(2^k)^{-u}` 之和是 `q^k`，`q = 2^{1-u}`。 -/
lemma two_pow_mul_rpow_neg (u : ℝ) (k : ℕ) :
    (2 : ℝ) ^ k * (((2 ^ k : ℕ) : ℝ) ^ (-u)) = ((2 : ℝ) ^ (1 - u)) ^ k := by
  have h2 : (0 : ℝ) < 2 := two_pos
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul h2.le,
    ← Real.rpow_natCast (2 ^ (1 - u)), ← Real.rpow_mul h2.le, ← Real.rpow_add h2]
  congr 1
  ring

/-- 定理 29.1 的证明：前 `N` 项的模之和不超过 `1/(1-q)`。前 `N` 项都在前 `2^N - 1` 项之中；
`2^k ≤ n < 2^{k+1}` 的 `2^k` 项每项不超过 `2^{-ku}`，这一组的和不超过 `q^k`
（Mathlib 的 `Finset.le_sum_condensed'`）；再对 `k < N` 求和。 -/
lemma sum_range_norm_cpow_le {s : ℂ} (hs : 1 < s.re) (N : ℕ) :
    ∑ n ∈ range N, ‖((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / (1 - (2 : ℝ) ^ (1 - s.re)) := by
  set u := s.re with hu
  set q : ℝ := (2 : ℝ) ^ (1 - u) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set f : ℕ → ℝ := fun m => (m : ℝ) ^ (-u) with hf
  have hf0 : ∀ m, 0 ≤ f m := fun m => Real.rpow_nonneg (Nat.cast_nonneg m) _
  -- `f` 在正整数上单调减少。
  have hfmono : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → f n ≤ f m := by
    intro m n hm hmn
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hm) (by exact_mod_cast hmn)
      (by linarith)
  -- 前 `N` 项的模之和是 `∑_{1 ≤ m < N + 1} f m`。
  have h1 : ∑ n ∈ range N, ‖((n + 1 : ℕ) : ℂ) ^ (-s)‖ = ∑ m ∈ Ico 1 (N + 1), f m := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [norm_natCast_cpow_neg (Nat.succ_pos n), add_comm 1 n]
  -- 它不超过前 `2^N - 1` 项之和。
  have h2 : ∑ m ∈ Ico 1 (N + 1), f m ≤ ∑ m ∈ Ico 1 (2 ^ N), f m :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_right (Nat.lt_two_pow_self)) (fun m _ _ => hf0 m)
  -- 分组：第 `k` 组的和不超过 `q^k`。
  have h3 : ∑ m ∈ Ico 1 (2 ^ N), f m ≤ ∑ k ∈ range N, q ^ k := by
    refine (Finset.le_sum_condensed' hfmono N).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, hq, ← two_pow_mul_rpow_neg u k]
  -- 几何级数：`∑_{k<N} q^k < 1/(1-q)`。
  have h4 : ∑ k ∈ range N, q ^ k ≤ 1 / (1 - q) := by
    rw [one_div, ← tsum_geometric_of_lt_one hq0 hq1]
    exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ (fun k _ => pow_nonneg hq0 k)
  rw [h1]
  exact h2.trans (h3.trans h4)

/-- 定理 29.1：设 `Re s > 1`。则级数 `∑_{n≥1} n^{-s}` 绝对收敛，即 `∑ |n^{-s}|` 收敛，并且
`∑_{n≥1} |n^{-s}| ≤ 1/(1 - 2^{1 - Re s})`。证明按正文：部分和单调增加，有这个上界。 -/
theorem zetaSeries_summable_norm {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖((n + 1 : ℕ) : ℂ) ^ (-s)‖) ∧
      ∑' n : ℕ, ‖((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ 1 / (1 - (2 : ℝ) ^ (1 - s.re)) :=
  ⟨summable_of_sum_range_le (fun _ => norm_nonneg _) (sum_range_norm_cpow_le hs),
    Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (sum_range_norm_cpow_le hs)⟩

/-- 定理 29.2 第 1 条：设 `u = Re s > 0`，`a < b` 是正整数。则
`|a^{-s} - b^{-s}| ≤ (|s|/u)(a^{-u} - b^{-u})`。证明按正文：由微积分基本定理，
`a^{-s} - b^{-s} = s ∫_a^b x^{-s-1} dx`（Mathlib 的 `integral_cpow`），
积分的模不超过模的积分（`intervalIntegral.norm_integral_le_integral_norm`），
而 `∫_a^b x^{-u-1} dx = (a^{-u} - b^{-u})/u`（`integral_rpow`）。 -/
theorem norm_cpow_sub_cpow_le {s : ℂ} (hs : 0 < s.re) {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    ‖(a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)‖ ≤ ‖s‖ / s.re * ((a : ℝ) ^ (-s.re) - (b : ℝ) ^ (-s.re)) := by
  set u := s.re with hu
  have hs0 : s ≠ 0 := fun h => by simp [h] at hu; linarith
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  have h0 : (0 : ℝ) ∉ Set.uIcc (a : ℝ) b := by
    rw [Set.uIcc_of_le hab', Set.mem_Icc, not_and_or, not_le]
    exact Or.inl ha'
  -- 微积分基本定理。
  have hint : (a : ℂ) ^ (-s) - (b : ℂ) ^ (-s) = s * ∫ x : ℝ in (a : ℝ)..b, (x : ℂ) ^ (-s - 1) := by
    have hr : -s - 1 ≠ -1 := fun h => hs0 (by linear_combination -h)
    rw [integral_cpow (Or.inr ⟨hr, h0⟩)]
    simp only [Complex.ofReal_natCast, sub_add_cancel]
    field_simp
    ring
  -- 被积函数的模是 `x^{-u-1}`，它的积分是 `(a^{-u} - b^{-u})/u`。
  have hnorm : ∫ x : ℝ in (a : ℝ)..b, ‖(x : ℂ) ^ (-s - 1)‖ = ((a : ℝ) ^ (-u) - (b : ℝ) ^ (-u)) / u := by
    have hcongr : Set.EqOn (fun x : ℝ => ‖(x : ℂ) ^ (-s - 1)‖) (fun x : ℝ => x ^ (-u - 1))
        (Set.uIcc (a : ℝ) b) := by
      intro x hx
      rw [Set.uIcc_of_le hab'] at hx
      simp only
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (ha'.trans_le hx.1)]
      simp [hu]
    rw [intervalIntegral.integral_congr hcongr, integral_rpow (Or.inr ⟨by linarith, h0⟩)]
    rw [show -u - 1 + 1 = -u by ring]
    field_simp
    ring
  rw [hint, norm_mul]
  calc ‖s‖ * ‖∫ x : ℝ in (a : ℝ)..b, (x : ℂ) ^ (-s - 1)‖
      ≤ ‖s‖ * ∫ x : ℝ in (a : ℝ)..b, ‖(x : ℂ) ^ (-s - 1)‖ :=
        mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hab')
          (norm_nonneg s)
    _ = ‖s‖ / u * ((a : ℝ) ^ (-u) - (b : ℝ) ^ (-u)) := by rw [hnorm]; ring

/-- 定理 29.2 第 2 条：交错级数 `∑_{n≥1} (-1)^{n-1} n^{-s}` 的前 `N` 项之和，第 `n` 项写成 `(-1)^n (n+1)^{-s}`。 -/
noncomputable def etaPartial (s : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ range N, (-1 : ℂ) ^ n * ((n + 1 : ℕ) : ℂ) ^ (-s)

/-- 定理 29.2 第 2 条中的 `η(s)`：交错级数的和，即部分和的极限。Mathlib 的 `limUnder` 在极限不存在时
取一个没有意义的值；`eta_tendsto` 证明实部为正时极限存在。 -/
noncomputable def eta (s : ℂ) : ℂ := limUnder atTop (etaPartial s)

/-- 定理 29.2 第 2 条的证明中的 `p_j = (2j-1)^{-s} - (2j)^{-s}`，这里 `j` 从 `0` 起。 -/
noncomputable def etaPair (s : ℂ) (j : ℕ) : ℂ :=
  ((2 * j + 1 : ℕ) : ℂ) ^ (-s) - ((2 * j + 2 : ℕ) : ℂ) ^ (-s)

/-- 定理 29.2 第 2 条的证明：前 `2N` 项的部分和正是 `∑_{j<N} p_j`。 -/
lemma etaPartial_two_mul (s : ℂ) (N : ℕ) : etaPartial s (2 * N) = ∑ j ∈ range N, etaPair s j := by
  induction N with
  | zero => simp [etaPartial]
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, etaPartial, sum_range_succ, sum_range_succ,
      ← etaPartial, ih, sum_range_succ, etaPair, pow_succ, pow_mul]
    norm_num
    ring_nf

/-- 定理 29.2 第 2 条的证明：`|p_j| ≤ (|s|/u)((2j+1)^{-u} - (2j+3)^{-u})`，由第 1 条和
`(2j+2)^{-u} ≥ (2j+3)^{-u}`。 -/
lemma norm_etaPair_le {s : ℂ} (hs : 0 < s.re) (j : ℕ) :
    ‖etaPair s j‖ ≤ ‖s‖ / s.re *
      (((2 * j + 1 : ℕ) : ℝ) ^ (-s.re) - ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (-s.re)) := by
  refine (norm_cpow_sub_cpow_le hs (Nat.succ_pos _) (by omega)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (norm_nonneg s) hs.le)
  have : ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (-s.re) ≤ ((2 * j + 2 : ℕ) : ℝ) ^ (-s.re) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
  linarith

/-- 定理 29.2 第 2 条的证明：右边逐项相消，`∑_{N ≤ j < N + M} |p_j|` 不超过
`(|s|/u)((2N+1)^{-u} - (2(N+M)+1)^{-u})`，从而不超过 `(|s|/u)(2N+1)^{-u}`。 -/
lemma sum_norm_etaPair_le {s : ℂ} (hs : 0 < s.re) (N M : ℕ) :
    ∑ j ∈ range M, ‖etaPair s (j + N)‖ ≤ ‖s‖ / s.re * ((2 * N + 1 : ℕ) : ℝ) ^ (-s.re) := by
  set C := ‖s‖ / s.re
  set g : ℕ → ℝ := fun j => ((2 * (j + N) + 1 : ℕ) : ℝ) ^ (-s.re)
  have hC : 0 ≤ C := div_nonneg (norm_nonneg s) hs.le
  have hle : ∀ j, ‖etaPair s (j + N)‖ ≤ C * (g j - g (j + 1)) := by
    intro j
    have := norm_etaPair_le hs (j + N)
    simp only [g]
    rwa [show j + 1 + N = j + N + 1 by ring]
  calc ∑ j ∈ range M, ‖etaPair s (j + N)‖ ≤ ∑ j ∈ range M, C * (g j - g (j + 1)) :=
        sum_le_sum fun j _ => hle j
    _ = C * (g 0 - g M) := by rw [← mul_sum, sum_range_sub']
    _ ≤ C * g 0 := by
        have : 0 ≤ g M := Real.rpow_nonneg (Nat.cast_nonneg _) _
        nlinarith
    _ = C * ((2 * N + 1 : ℕ) : ℝ) ^ (-s.re) := by simp [g]

/-- 定理 29.2 第 2 条的证明：`∑_j p_j` 绝对收敛。 -/
lemma summable_norm_etaPair {s : ℂ} (hs : 0 < s.re) : Summable fun j => ‖etaPair s j‖ :=
  summable_of_sum_range_le (fun _ => norm_nonneg _) fun M => by
    simpa using sum_norm_etaPair_le hs 0 M

/-- 定理 29.2 第 2 条的证明：第 `n` 项的模 `(n+1)^{-u}` 趋于 `0`。 -/
lemma tendsto_norm_cpow_neg {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => ‖((n + 1 : ℕ) : ℂ) ^ (-s)‖) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop hs).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [norm_natCast_cpow_neg (Nat.succ_pos n)]

/-- 定理 29.2 第 2 条，收敛：设 `Re s > 0`，则交错级数的部分和收敛到 `η(s)`。
证明按正文：前 `2N` 项的部分和是绝对收敛的级数 `∑ p_j` 的部分和；前 `2N+1` 项多出的一项趋于 `0`。 -/
theorem eta_tendsto {s : ℂ} (hs : 0 < s.re) : Tendsto (etaPartial s) atTop (𝓝 (eta s)) := by
  obtain ⟨L, hL⟩ : Summable (etaPair s) := (summable_norm_etaPair hs).of_norm
  have heven : Tendsto (fun N => etaPartial s (2 * N)) atTop (𝓝 L) := by
    simp_rw [etaPartial_two_mul]
    exact hL.tendsto_sum_nat
  have hodd : Tendsto (fun N => etaPartial s (2 * N + 1)) atTop (𝓝 L) := by
    have hterm : Tendsto (fun N : ℕ => (-1 : ℂ) ^ (2 * N) * ((2 * N + 1 : ℕ) : ℂ) ^ (-s)) atTop
        (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h2 : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
        tendsto_id.const_mul_atTop' (by norm_num)
      refine ((tendsto_norm_cpow_neg hs).comp h2).congr fun N => ?_
      simp [pow_mul]
    simpa [etaPartial, sum_range_succ] using heven.add hterm
  have hlim : Tendsto (etaPartial s) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop] at heven hodd ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := heven ε hε
    obtain ⟨N₂, hN₂⟩ := hodd ε hε
    refine ⟨2 * N₁ + 2 * N₂ + 1, fun n hn => ?_⟩
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact hN₁ k (by omega)
    · exact hN₂ k (by omega)
  rwa [eta, hlim.limUnder_eq]

/-- 定理 29.2 第 2 条：`η(s)` 也是 Mathlib 按部分和求的级数和 `∑'[SummationFilter.conditional ℕ]`。
Mathlib 的 `∑'` 不带这个参数时是与各项顺序无关的和，对 `0 < Re s ≤ 1` 的交错级数取值 `0`。 -/
theorem eta_eq_tsum_conditional {s : ℂ} (hs : 0 < s.re) :
    ∑'[SummationFilter.conditional ℕ] n, (-1 : ℂ) ^ n * ((n + 1 : ℕ) : ℂ) ^ (-s) = eta s := by
  refine HasSum.tsum_eq ?_
  unfold HasSum
  rw [SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  exact eta_tendsto hs

/-- 定理 29.2 第 2 条，误差：设 `u = Re s > 0`，则对每个正整数 `N`，
`|η(s) - ∑_{n=1}^{2N} (-1)^{n-1} n^{-s}| ≤ (|s|/u)(2N+1)^{-u}`。
`η(s)` 减去前 `2N` 项是 `∑_{j ≥ N} p_j`，由上面的相消估计。 -/
theorem norm_eta_sub_le {s : ℂ} (hs : 0 < s.re) (N : ℕ) (_hN : 0 < N) :
    ‖eta s - etaPartial s (2 * N)‖ ≤ ‖s‖ / s.re * ((2 * N + 1 : ℕ) : ℝ) ^ (-s.re) := by
  have hsum := summable_norm_etaPair hs
  have hL : HasSum (etaPair s) (eta s) := by
    have h1 := (hsum.of_norm).hasSum
    have h2 : Tendsto (fun N => etaPartial s (2 * N)) atTop (𝓝 (eta s)) :=
      (eta_tendsto hs).comp (tendsto_id.const_mul_atTop' (by norm_num))
    simp_rw [etaPartial_two_mul] at h2
    rwa [tendsto_nhds_unique h1.tendsto_sum_nat h2] at h1
  have htail : eta s - etaPartial s (2 * N) = ∑' j, etaPair s (j + N) := by
    rw [etaPartial_two_mul, ← hL.tsum_eq, ← (hsum.of_norm).sum_add_tsum_nat_add N]
    ring
  have hsumN : Summable fun j => ‖etaPair s (j + N)‖ := (summable_nat_add_iff N).2 hsum
  rw [htail]
  refine (norm_tsum_le_tsum_norm hsumN).trans ?_
  exact Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_etaPair_le hs N)

/-- 定理 29.2 第 3 条的证明：前 `2N` 项中偶数项的和是 `2^{-s} ∑_{m ≤ N} m^{-s}`，所以
`∑_{n=1}^{2N} (-1)^{n-1} n^{-s} = ∑_{n=1}^{2N} n^{-s} - 2·2^{-s} ∑_{m=1}^{N} m^{-s}`。 -/
lemma etaPartial_two_mul_eq (s : ℂ) (N : ℕ) :
    etaPartial s (2 * N) = ∑ n ∈ range (2 * N), ((n + 1 : ℕ) : ℂ) ^ (-s)
      - 2 * (2 : ℂ) ^ (-s) * ∑ m ∈ range N, ((m + 1 : ℕ) : ℂ) ^ (-s) := by
  induction N with
  | zero => simp [etaPartial]
  | succ N ih =>
    have hmul : ((2 * N + 1 + 1 : ℕ) : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * ((N + 1 : ℕ) : ℂ) ^ (-s) := by
      rw [show 2 * N + 1 + 1 = 2 * (N + 1) by ring, Nat.cast_mul]
      exact_mod_cast natCast_mul_natCast_cpow 2 (N + 1) (-s)
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, etaPartial, sum_range_succ, sum_range_succ,
      ← etaPartial, ih, sum_range_succ, sum_range_succ, sum_range_succ, hmul, pow_succ, pow_mul]
    norm_num
    ring

/-- 定理 29.2 第 3 条：如果 `Re s > 1`，那么 `η(s) = (1 - 2^{1-s}) ζ(s)`，其中 `ζ(s)` 是定义 29.2 的级数。
证明按正文：在上面的等式中令 `N → ∞`。 -/
theorem eta_eq_mul_zetaSeries {s : ℂ} (hs : 1 < s.re) :
    eta s = (1 - (2 : ℂ) ^ (1 - s)) * zetaSeries s := by
  have hs0 : 0 < s.re := one_pos.trans hs
  have hsum : Summable fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s) :=
    (zetaSeries_summable_norm hs).1.of_norm
  have hZ := hsum.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => 2 * N) atTop atTop := tendsto_id.const_mul_atTop' (by norm_num)
  have hlim : Tendsto (fun N => etaPartial s (2 * N)) atTop
      (𝓝 (zetaSeries s - 2 * (2 : ℂ) ^ (-s) * zetaSeries s)) := by
    simp_rw [etaPartial_two_mul_eq]
    exact (hZ.comp h2).sub (hZ.const_mul _)
  have heta := tendsto_nhds_unique ((eta_tendsto hs0).comp h2) hlim
  have h2s : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  rw [heta, h2s]
  ring

end AC.Ch29
