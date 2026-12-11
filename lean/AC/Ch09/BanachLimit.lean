import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import AC.Ch09.HahnBanach

/-!
# Banach 极限（第 9 章 9.4 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

`ℓ^∞` 写成 Mathlib 的 `ℕ →ᵇ ℝ`：从 `ℕ` 到 `ℝ` 的有界连续函数。`ℕ` 带离散拓扑，每个函数都
连续，所以它就是有界实数列全体，范数 `‖x‖` 是 `sup_n |x n|`。常数序列 `1` 是 `1`，
平移算子 `S` 是 `shift`。下极限和上极限按正文定义：`inf_{n ≥ N} x n` 写成 `⨅ n, x (n + N)`。

* 定义 9.3 是 `IsBanachLimit`，命题 9.3 按正文的证明。
* 定理 9.4：以 Hahn–Banach 定理为假设，按正文的证明，`p x` 是平均值 `A n x` 的上极限；
  以超滤子引理为假设的形式由定理 9.3 得到。
-/

namespace AC.Ch09

open BoundedContinuousFunction Filter Topology Set

/-! ### 定义 9.3 -/

/-- 9.4 节：平移算子 `S`，`(S x) n = x (n + 1)`，即去掉第一项。 -/
def shift (x : ℕ →ᵇ ℝ) : ℕ →ᵇ ℝ :=
  x.compContinuous ⟨(· + 1), continuous_of_discreteTopology⟩

/-- 9.4 节：`(S x) n = x (n + 1)`。 -/
@[simp] theorem shift_apply (x : ℕ →ᵇ ℝ) (n : ℕ) : shift x n = x (n + 1) := rfl

/-- 9.4 节：下极限 `sup_N inf_{n ≥ N} x n`。 -/
noncomputable def seqLiminf (x : ℕ → ℝ) : ℝ := ⨆ N, ⨅ n, x (n + N)

/-- 9.4 节：上极限 `inf_N sup_{n ≥ N} x n`。 -/
noncomputable def seqLimsup (x : ℕ → ℝ) : ℝ := ⨅ N, ⨆ n, x (n + N)

/-- 定义 9.3：`ℓ^∞` 上的线性泛函 `L` 是 Banach 极限：非负的序列上取非负值，`L 1 = 1`，
`L (S x) = L x`。 -/
def IsBanachLimit (L : (ℕ →ᵇ ℝ) →ₗ[ℝ] ℝ) : Prop :=
  (∀ x : ℕ →ᵇ ℝ, (∀ n, 0 ≤ x n) → 0 ≤ L x) ∧ L 1 = 1 ∧ ∀ x, L (shift x) = L x

/-! ### 有界数列的下极限与上极限 -/

section Bounded

variable {s t : ℕ → ℝ} {C D : ℝ}

/-- 9.4 节：有界数列的尾部有下界。 -/
theorem bddBelow_tail (hs : ∀ n, |s n| ≤ C) (N : ℕ) : BddBelow (range fun n => s (n + N)) :=
  ⟨-C, by rintro _ ⟨n, rfl⟩; exact (abs_le.1 (hs _)).1⟩

/-- 9.4 节：有界数列的尾部有上界。 -/
theorem bddAbove_tail (hs : ∀ n, |s n| ≤ C) (N : ℕ) : BddAbove (range fun n => s (n + N)) :=
  ⟨C, by rintro _ ⟨n, rfl⟩; exact (abs_le.1 (hs _)).2⟩

/-- 9.4 节：有界数列的各个 `inf_{n ≥ N}` 有上界。 -/
theorem bddAbove_tailInf (hs : ∀ n, |s n| ≤ C) : BddAbove (range fun N => ⨅ n, s (n + N)) :=
  ⟨C, by
    rintro _ ⟨N, rfl⟩
    exact (ciInf_le (bddBelow_tail hs N) 0).trans (abs_le.1 (hs _)).2⟩

/-- 9.4 节：有界数列的各个 `sup_{n ≥ N}` 有下界。 -/
theorem bddBelow_tailSup (hs : ∀ n, |s n| ≤ C) : BddBelow (range fun N => ⨆ n, s (n + N)) :=
  ⟨-C, by
    rintro _ ⟨N, rfl⟩
    exact (abs_le.1 (hs _)).1.trans (le_ciSup (bddAbove_tail hs N) 0)⟩

/-- 9.4 节：`sup_{n ≥ N}` 随 `N` 增大而不增。 -/
theorem tailSup_anti (hs : ∀ n, |s n| ≤ C) {N N' : ℕ} (h : N ≤ N') :
    ⨆ n, s (n + N') ≤ ⨆ n, s (n + N) :=
  ciSup_le fun n => by
    have := le_ciSup (bddAbove_tail hs N) (n + (N' - N))
    rwa [show n + (N' - N) + N = n + N' by omega] at this

/-- 9.4 节：上极限满足 `limsup (a_n + b_n) ≤ limsup a_n + limsup b_n`。 -/
theorem seqLimsup_add_le (hs : ∀ n, |s n| ≤ C) (ht : ∀ n, |t n| ≤ D) :
    seqLimsup (s + t) ≤ seqLimsup s + seqLimsup t := by
  have hst : ∀ n, |(s + t) n| ≤ C + D := fun n => (abs_add_le _ _).trans (add_le_add (hs n) (ht n))
  -- 对每个 `N`，`sup_{n ≥ N} (s + t) ≤ sup_{n ≥ N} s + sup_{n ≥ N} t`。
  have h1 : ∀ N, seqLimsup (s + t) ≤ (⨆ n, s (n + N)) + ⨆ n, t (n + N) := fun N =>
    (ciInf_le (bddBelow_tailSup hst) N).trans <| ciSup_le fun n =>
      add_le_add (le_ciSup (bddAbove_tail hs N) n) (le_ciSup (bddAbove_tail ht N) n)
  -- 取 `N = max M₁ M₂`。
  have h2 : ∀ M₁ M₂, seqLimsup (s + t) ≤ (⨆ n, s (n + M₁)) + ⨆ n, t (n + M₂) := fun M₁ M₂ =>
    (h1 (max M₁ M₂)).trans (add_le_add (tailSup_anti hs (le_max_left _ _))
      (tailSup_anti ht (le_max_right _ _)))
  have h3 : ∀ M₂, seqLimsup (s + t) - ⨆ n, t (n + M₂) ≤ seqLimsup s := fun M₂ =>
    le_ciInf fun M₁ => by linarith [h2 M₁ M₂]
  have h4 : seqLimsup (s + t) - seqLimsup s ≤ seqLimsup t :=
    le_ciInf fun M₂ => by linarith [h3 M₂]
  linarith

/-- 9.4 节：对 `a ≥ 0`，`limsup (a s_n) = a limsup s_n`。 -/
theorem seqLimsup_const_mul {a : ℝ} (ha : 0 ≤ a) (s : ℕ → ℝ) :
    seqLimsup (fun n => a * s n) = a * seqLimsup s := by
  simp only [seqLimsup, Real.mul_iInf_of_nonneg ha, Real.mul_iSup_of_nonneg ha]

/-- 9.4 节：常数序列的上极限是这个常数。 -/
theorem seqLimsup_const (c : ℝ) : seqLimsup (fun _ => c) = c := by
  simp [seqLimsup]

/-- 9.4 节：各项都不大于 `0` 的序列，上极限不大于 `0`。 -/
theorem seqLimsup_nonpos (hs : ∀ n, s n ≤ 0) : seqLimsup s ≤ 0 :=
  Real.iInf_nonpos' ⟨0, Real.iSup_nonpos fun _ => hs _⟩

/-- 9.4 节：`|s n| ≤ C / (n + 1)` 的序列，上极限不大于 `0`。 -/
theorem seqLimsup_nonpos_of_abs_le (hs : ∀ n, |s n| ≤ C / (n + 1)) : seqLimsup s ≤ 0 := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hs 0)
  have hs' : ∀ n, |s n| ≤ C := fun n =>
    (hs n).trans (div_le_self hC (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- 取 `N` 使 `C / (N + 1) < ε`。
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  have hN' : C / ((N : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hN
    nlinarith
  refine (ciInf_le (bddBelow_tailSup hs') N).trans (ciSup_le fun n => ?_)
  refine (le_abs_self _).trans ((hs _).trans ?_)
  rw [zero_add]
  refine le_trans ?_ hN'
  apply div_le_div_of_nonneg_left hC (by positivity)
  push_cast
  linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

end Bounded

/-! ### 命题 9.3 -/

/-- 命题 9.3 的证明：`ℓ^∞` 中的序列满足 `|x n| ≤ ‖x‖`。 -/
theorem abs_apply_le_norm (x : ℕ →ᵇ ℝ) (n : ℕ) : |x n| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using x.norm_coe_le_norm n

/-- 命题 9.3 的证明：`(S^N x) n = x (n + N)`。 -/
theorem shift_iterate_apply (N : ℕ) (x : ℕ →ᵇ ℝ) (n : ℕ) : (shift^[N] x) n = x (n + N) := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply, ih, shift_apply]
    rfl

/-- 命题 9.3 的证明：由条件 3，`L (S^N x) = L x`。 -/
theorem IsBanachLimit.map_shift_iterate {L : (ℕ →ᵇ ℝ) →ₗ[ℝ] ℝ} (hL : IsBanachLimit L) (N : ℕ)
    (x : ℕ →ᵇ ℝ) : L (shift^[N] x) = L x := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply, ih, hL.2.2]

/-- 命题 9.3 的证明：Banach 极限在常数序列 `c` 上取 `c`。 -/
theorem IsBanachLimit.map_const {L : (ℕ →ᵇ ℝ) →ₗ[ℝ] ℝ} (hL : IsBanachLimit L) (c : ℝ) :
    L (c • 1) = c := by
  rw [map_smul, hL.2.1, smul_eq_mul, mul_one]

/-- 命题 9.3 第 1 条：`liminf x ≤ L x ≤ limsup x`。 -/
theorem liminf_le_banachLimit_le_limsup {L : (ℕ →ᵇ ℝ) →ₗ[ℝ] ℝ} (hL : IsBanachLimit L)
    (x : ℕ →ᵇ ℝ) : seqLiminf x ≤ L x ∧ L x ≤ seqLimsup x := by
  have hx := abs_apply_le_norm x
  constructor
  · -- `S^N x` 的每一项都不小于 `inf_{n ≥ N} x n`，所以 `L x = L (S^N x) ≥ inf_{n ≥ N} x n`。
    refine ciSup_le fun N => ?_
    have hpos := hL.1 (shift^[N] x - (⨅ n, x (n + N)) • 1) fun n => by
      simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_smul,
        BoundedContinuousFunction.coe_one, Pi.sub_apply, Pi.one_apply, smul_eq_mul, mul_one,
        shift_iterate_apply, sub_nonneg]
      exact ciInf_le (bddBelow_tail hx N) n
    rw [map_sub, hL.map_shift_iterate, hL.map_const] at hpos
    linarith
  · -- 同样，`L x ≤ sup_{n ≥ N} x n`。
    refine le_ciInf fun N => ?_
    have hpos := hL.1 ((⨆ n, x (n + N)) • 1 - shift^[N] x) fun n => by
      simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_smul,
        BoundedContinuousFunction.coe_one, Pi.sub_apply, Pi.one_apply, smul_eq_mul, mul_one,
        shift_iterate_apply, sub_nonneg]
      exact le_ciSup (bddAbove_tail hx N) n
    rw [map_sub, hL.map_shift_iterate, hL.map_const] at hpos
    linarith

/-- 命题 9.3 第 1 条：`x` 收敛时 `L x = lim x`。 -/
theorem banachLimit_eq_of_tendsto {L : (ℕ →ᵇ ℝ) →ₗ[ℝ] ℝ} (hL : IsBanachLimit L) (x : ℕ →ᵇ ℝ)
    {a : ℝ} (hxa : Tendsto (fun n => x n) atTop (𝓝 a)) : L x = a := by
  have hx := abs_apply_le_norm x
  obtain ⟨h1, h2⟩ := liminf_le_banachLimit_le_limsup hL x
  rw [Metric.tendsto_atTop] at hxa
  apply le_antisymm
  · -- `limsup x ≤ a + ε`。
    refine le_of_forall_pos_le_add fun ε hε => h2.trans ?_
    obtain ⟨N, hN⟩ := hxa ε hε
    refine (ciInf_le (bddBelow_tailSup hx) N).trans (ciSup_le fun n => ?_)
    have := hN (n + N) (by omega)
    rw [Real.dist_eq, abs_lt] at this
    linarith
  · -- `a - ε ≤ liminf x`。
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := hxa ε hε
    have : a - ε ≤ ⨅ n, x (n + N) := le_ciInf fun n => by
      have := hN (n + N) (by omega)
      rw [Real.dist_eq, abs_lt] at this
      linarith
    linarith [this.trans ((le_ciSup (bddAbove_tailInf hx) N).trans h1)]

/-- 命题 9.3 第 1 条：`|L x| ≤ ‖x‖`。 -/
theorem abs_banachLimit_le {L : (ℕ →ᵇ ℝ) →ₗ[ℝ] ℝ} (hL : IsBanachLimit L) (x : ℕ →ᵇ ℝ) :
    |L x| ≤ ‖x‖ := by
  have hx := abs_apply_le_norm x
  obtain ⟨h1, h2⟩ := liminf_le_banachLimit_le_limsup hL x
  rw [abs_le]
  constructor
  · have : -‖x‖ ≤ ⨅ n, x (n + 0) := le_ciInf fun n => (abs_le.1 (hx _)).1
    exact this.trans ((le_ciSup (bddAbove_tailInf hx) 0).trans h1)
  · have : ⨆ n, x (n + 0) ≤ ‖x‖ := ciSup_le fun n => (abs_le.1 (hx _)).2
    exact h2.trans ((ciInf_le (bddBelow_tailSup hx) 0).trans this)

/-- 命题 9.3 的证明：周期为 `k` 的序列，任意连续 `k` 项之和都等于前 `k` 项之和。 -/
theorem sum_window_eq {x : ℕ → ℝ} {k : ℕ} (hx : ∀ n, x (n + k) = x n) (n : ℕ) :
    ∑ i ∈ Finset.range k, x (n + i) = ∑ i ∈ Finset.range k, x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Finset.sum_range_succ' (fun i => x (n + i)) k
    rw [Finset.sum_range_succ] at h
    simp only [add_zero, hx n] at h
    rw [← ih]
    have : ∑ i ∈ Finset.range k, x (n + (i + 1)) = ∑ i ∈ Finset.range k, x (n + 1 + i) :=
      Finset.sum_congr rfl fun i _ => by rw [add_assoc, add_comm 1 i]
    linarith

/-- 命题 9.3 第 2 条：有正整数 `k` 使每个 `x (n + k) = x n`，则
`L x = (x 0 + ⋯ + x (k - 1)) / k`。 -/
theorem banachLimit_periodic {L : (ℕ →ᵇ ℝ) →ₗ[ℝ] ℝ} (hL : IsBanachLimit L) (x : ℕ →ᵇ ℝ)
    {k : ℕ} (hk : 0 < k) (hx : ∀ n, x (n + k) = x n) :
    L x = (∑ i ∈ Finset.range k, x i) / k := by
  -- `y = x + S x + ⋯ + S^{k-1} x` 是常数序列 `(x 0 + ⋯ + x (k - 1)) 1`。
  have hy : ∑ i ∈ Finset.range k, shift^[i] x = (∑ i ∈ Finset.range k, x i) • (1 : ℕ →ᵇ ℝ) := by
    ext n
    rw [← evalCLM_apply ℝ n, map_sum]
    simp only [evalCLM_apply, shift_iterate_apply, BoundedContinuousFunction.coe_smul,
      BoundedContinuousFunction.coe_one, Pi.one_apply, smul_eq_mul, mul_one]
    exact sum_window_eq hx n
  -- 由条件 3，`L y = k L x`；由条件 2，`L y = x 0 + ⋯ + x (k - 1)`。
  have h := congrArg L hy
  rw [map_sum, hL.map_const] at h
  simp only [hL.map_shift_iterate, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rw [← h]
  field_simp

/-- 命题 9.3：序列 `1, 0, 1, 0, …`。 -/
noncomputable def alternating : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete (fun n => if Even n then 1 else 0) 1 fun m n => by
    split_ifs <;> simp [Real.dist_eq]

/-- 命题 9.3 第 2 条：`L (1, 0, 1, 0, …) = 1/2`。 -/
theorem banachLimit_alternating {L : (ℕ →ᵇ ℝ) →ₗ[ℝ] ℝ} (hL : IsBanachLimit L) :
    L alternating = 1 / 2 := by
  rw [banachLimit_periodic hL alternating two_pos fun n => by
    simp [alternating, Nat.even_add]]
  have h0 : alternating 0 = 1 := by simp [alternating]
  have h1 : alternating 1 = 0 := by simp [alternating]
  rw [show Finset.range 2 = {0, 1} from rfl, Finset.sum_pair zero_ne_one, h0, h1]
  norm_num

/-! ### 定理 9.4 -/

/-- 定理 9.4 的证明：平均值 `A n x = (x 0 + ⋯ + x n) / (n + 1)`。 -/
noncomputable def cesaro (x : ℕ → ℝ) (n : ℕ) : ℝ := (∑ i ∈ Finset.range (n + 1), x i) / (n + 1)

/-- 定理 9.4 的证明：`|A n x| ≤ ‖x‖`。 -/
theorem abs_cesaro_le (x : ℕ →ᵇ ℝ) (n : ℕ) : |cesaro x n| ≤ ‖x‖ := by
  rw [cesaro, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1), div_le_iff₀ (by positivity)]
  calc |∑ i ∈ Finset.range (n + 1), x i| ≤ ∑ i ∈ Finset.range (n + 1), |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (n + 1), ‖x‖ := Finset.sum_le_sum fun i _ => abs_apply_le_norm x i
    _ = ‖x‖ * (n + 1) := by simp [mul_comm]

/-- 定理 9.4 的证明：`p x = limsup_n A n x` 是 `ℓ^∞` 上的次线性泛函。 -/
noncomputable def cesaroLimsup (x : ℕ →ᵇ ℝ) : ℝ := seqLimsup (cesaro x)

/-- 定理 9.4 的证明：`p (x + y) ≤ p x + p y`。 -/
theorem cesaroLimsup_add_le (x y : ℕ →ᵇ ℝ) :
    cesaroLimsup (x + y) ≤ cesaroLimsup x + cesaroLimsup y := by
  have h : cesaro ⇑(x + y) = cesaro x + cesaro y := by
    funext n
    simp [cesaro, Finset.sum_add_distrib, add_div]
  rw [cesaroLimsup, h]
  exact seqLimsup_add_le (abs_cesaro_le x) (abs_cesaro_le y)

/-- 定理 9.4 的证明：对 `a ≥ 0`，`p (a x) = a p x`。 -/
theorem cesaroLimsup_smul {a : ℝ} (ha : 0 ≤ a) (x : ℕ →ᵇ ℝ) :
    cesaroLimsup (a • x) = a * cesaroLimsup x := by
  have h : cesaro ⇑(a • x) = fun n => a * cesaro x n := by
    funext n
    simp [cesaro, ← Finset.mul_sum, mul_div_assoc]
  rw [cesaroLimsup, h, seqLimsup_const_mul ha]
  rfl

/-- 定理 9.4 的证明：`A n` 作用于 `S x - x` 得到 `(x (n + 1) - x 0) / (n + 1)`，趋向 `0`，
所以 `p (S x - x) ≤ 0`。 -/
theorem cesaroLimsup_shift_sub_le (x : ℕ →ᵇ ℝ) : cesaroLimsup (shift x - x) ≤ 0 := by
  refine seqLimsup_nonpos_of_abs_le (C := 2 * ‖x‖) fun n => ?_
  have h : cesaro ⇑(shift x - x) n = (x (n + 1) - x 0) / (n + 1) := by
    simp only [cesaro, BoundedContinuousFunction.coe_sub, Pi.sub_apply, shift_apply]
    rw [Finset.sum_range_sub (fun i => x i)]
  rw [h, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
  gcongr
  exact (abs_sub _ _).trans (by linarith [abs_apply_le_norm x (n + 1), abs_apply_le_norm x 0])

/-- 定理 9.4 的证明：同样 `p (x - S x) ≤ 0`。 -/
theorem cesaroLimsup_sub_shift_le (x : ℕ →ᵇ ℝ) : cesaroLimsup (x - shift x) ≤ 0 := by
  refine seqLimsup_nonpos_of_abs_le (C := 2 * ‖x‖) fun n => ?_
  have h : cesaro ⇑(x - shift x) n = -((x (n + 1) - x 0) / (n + 1)) := by
    simp only [cesaro, BoundedContinuousFunction.coe_sub, Pi.sub_apply, shift_apply]
    rw [Finset.sum_sub_distrib, ← Finset.sum_range_sub (fun i => x i), Finset.sum_sub_distrib]
    ring
  rw [h, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
  gcongr
  exact (abs_sub _ _).trans (by linarith [abs_apply_le_norm x (n + 1), abs_apply_le_norm x 0])

/-- 定理 9.4：设 Hahn–Banach 定理成立，则 `ℓ^∞` 上存在 Banach 极限。 -/
theorem exists_banachLimit_of_hahnBanach (hHB : AC.Ch07.HahnBanach.{0}) :
    ∃ L : (ℕ →ᵇ ℝ) →ₗ[ℝ] ℝ, IsBanachLimit L := by
  -- 由定理 9.3，取 `M = {0}`，`f = 0`，得到 `ℓ^∞` 上的线性泛函 `L ≤ p`。
  have hp0 : cesaroLimsup 0 = 0 := by
    have : cesaro ⇑(0 : ℕ →ᵇ ℝ) = fun _ => 0 := by funext n; simp [cesaro]
    rw [cesaroLimsup, this, seqLimsup_const]
  obtain ⟨L, -, hLp⟩ := hHB (ℕ →ᵇ ℝ) cesaroLimsup cesaroLimsup_add_le
    (fun a ha x => cesaroLimsup_smul ha x) ⊥ 0 fun x => by
      obtain ⟨x, hx⟩ := x
      rw [Submodule.mem_bot] at hx
      subst hx
      simp [hp0]
  refine ⟨L, fun x hx => ?_, ?_, fun x => ?_⟩
  · -- 条件 1：每个 `x n ≥ 0` 时 `A n (-x) ≤ 0`，所以 `L (-x) ≤ p (-x) ≤ 0`。
    have h : cesaroLimsup (-x) ≤ 0 := seqLimsup_nonpos fun n => by
      simp only [cesaro, BoundedContinuousFunction.coe_neg, Pi.neg_apply, Finset.sum_neg_distrib, neg_div, neg_nonpos]
      exact div_nonneg (Finset.sum_nonneg fun i _ => hx i) (by positivity)
    have := hLp (-x)
    rw [map_neg] at this
    linarith
  · -- 条件 2：`L 1 ≤ p 1 = 1`，`-L 1 = L (-1) ≤ p (-1) = -1`。
    have h1 : cesaroLimsup 1 = 1 := by
      have : cesaro ⇑(1 : ℕ →ᵇ ℝ) = fun _ => 1 := by
        funext n
        have : (n : ℝ) + 1 ≠ 0 := by positivity
        simp only [cesaro, BoundedContinuousFunction.coe_one, Pi.one_apply, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one]
        push_cast
        exact div_self this
      rw [cesaroLimsup, this, seqLimsup_const]
    have h2 : cesaroLimsup (-1) = -1 := by
      have : cesaro ⇑(-1 : ℕ →ᵇ ℝ) = fun _ => -1 := by
        funext n
        have : (n : ℝ) + 1 ≠ 0 := by positivity
        simp only [cesaro, BoundedContinuousFunction.coe_neg, BoundedContinuousFunction.coe_one,
          Pi.neg_apply, Pi.one_apply, Finset.sum_neg_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, mul_one]
        push_cast
        rw [neg_div, div_self this]
      rw [cesaroLimsup, this, seqLimsup_const]
    have := hLp 1
    have := hLp (-1)
    rw [map_neg] at this
    linarith
  · -- 条件 3：`p (S x - x) ≤ 0`，`p (x - S x) ≤ 0`，所以 `L (S x) = L x`。
    have h1 := (hLp (shift x - x)).trans (cesaroLimsup_shift_sub_le x)
    have h2 := (hLp (x - shift x)).trans (cesaroLimsup_sub_shift_le x)
    rw [map_sub] at h1 h2
    linarith

/-- 定理 9.4：设超滤子引理成立，则 `ℓ^∞` 上存在 Banach 极限。由定理 9.3 得到。 -/
theorem exists_banachLimit_of_ultrafilterLemma (hUL : UltrafilterLemma.{0}) :
    ∃ L : (ℕ →ᵇ ℝ) →ₗ[ℝ] ℝ, IsBanachLimit L :=
  exists_banachLimit_of_hahnBanach (hahnBanach_of_ultrafilterLemma hUL)

end AC.Ch09
