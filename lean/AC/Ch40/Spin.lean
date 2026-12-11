import Mathlib.Analysis.InnerProductSpace.l2Space
import AC.Ch40.Sectors

/-!
# 全部朝上与全部朝下（命题 40.3）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

正文中扇区 `H_s` 有规范正交基 `{u_t : t E₀ s}`，`σ^z_n` 由系数定义：
`σ^z_n (∑ c_t u_t) = ∑ (-1)^{t(n)} c_t u_t`。这里照正文的这一描述把 `H_s` 写成基的指标集上的
`ℓ²`：`SectorIdx s` 是与 `s` 只在有限多个位置不同的序列 `t`，`x ∈ ℓ²(SectorIdx s, ℂ)` 是
系数 `(c_t)`，`sigmaZ s n` 把 `c_t` 换成 `(-1)^{t(n)} c_t`。`0` 和 `1` 写成 `false` 和 `true`，
`H_0̄` 和 `H_1̄` 是 `s = fun _ => false` 和 `s = fun _ => true`。

证明照正文：`tendsto_average_sigmaZ` 是第一段，`M_k x` 趋于 `x`（`H_0̄`）或 `-x`（`H_1̄`），
对只有有限多个系数不为 `0` 的 `z` 直接计算，一般的 `x` 用 `‖M_k‖ ≤ 1` 和逼近；第二段是
`not_unitarilyEquivalent_of_average`。
-/

namespace AC.Ch40

open Filter Topology
open scoped lp

/-- 命题 40.3：扇区 `H_s` 的基 `{u_t : t E₀ s}` 的指标，即与 `s` 只在有限多个位置不同的序列 `t`。 -/
def SectorIdx (s : ℕ → Bool) : Type := {t : ℕ → Bool // {n | t n ≠ s n}.Finite}

/-- 命题 40.3：`(-1)^{t(n)}`，`false`（即 `0`，朝上）是 `1`，`true`（即 `1`，朝下）是 `-1`。 -/
def spinSign (b : Bool) : ℂ := if b then -1 else 1

/-- 命题 40.3 的证明：`|(-1)^{t(n)}| = 1`。 -/
theorem norm_spinSign (b : Bool) : ‖spinSign b‖ = 1 := by
  cases b <;> simp [spinSign]

/-- 命题 40.3：扇区 `H_s`（写成 `ℓ²(SectorIdx s, ℂ)`）上的 `σ^z_n`，把系数 `c_t` 换成
`(-1)^{t(n)} c_t`。 -/
noncomputable def sigmaZ (s : ℕ → Bool) (n : ℕ) :
    ℓ²(SectorIdx s, ℂ) →ₗ[ℂ] ℓ²(SectorIdx s, ℂ) where
  toFun x := ⟨fun t => spinSign (t.1 n) * x t, by
    apply memℓp_norm_iff.1
    have : (fun t : SectorIdx s => ‖spinSign (t.1 n) * x t‖) = fun t => ‖x t‖ := by
      funext t
      rw [norm_mul, norm_spinSign, one_mul]
    rw [this]
    exact memℓp_norm_iff.2 (lp.memℓp x)⟩
  map_add' x y := by
    ext t
    simp only [lp.coeFn_add, Pi.add_apply]
    show spinSign (t.1 n) * (x t + y t) = spinSign (t.1 n) * x t + spinSign (t.1 n) * y t
    ring
  map_smul' c x := by
    ext t
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    show spinSign (t.1 n) * (c * x t) = c * (spinSign (t.1 n) * x t)
    ring

/-- 命题 40.3 的证明：平均朝向 `M_k` 在第 `t` 个系数上乘以 `(1/k) ∑_{n<k} (-1)^{t(n)}`。 -/
noncomputable def avgCoeff {s : ℕ → Bool} (k : ℕ) (t : SectorIdx s) : ℂ :=
  (k : ℂ)⁻¹ * ∑ n ∈ Finset.range k, spinSign (t.1 n)

/-- 命题 40.3 的证明：`M_k` 是线性映射 `(1/k) ∑_{n<k} σ^z_n`。 -/
theorem average_eq {s : ℕ → Bool} (k : ℕ) (x : ℓ²(SectorIdx s, ℂ)) :
    average (sigmaZ s) k x = (((k : ℂ)⁻¹) • ∑ n ∈ Finset.range k, sigmaZ s n) x := by
  simp [average, LinearMap.smul_apply, LinearMap.sum_apply]

/-- 命题 40.3 的证明：`(M_k x)_t = (1/k) ∑_{n<k} (-1)^{t(n)} x_t`。 -/
theorem average_sigmaZ_apply {s : ℕ → Bool} (k : ℕ) (x : ℓ²(SectorIdx s, ℂ)) (t : SectorIdx s) :
    average (sigmaZ s) k x t = avgCoeff k t * x t := by
  simp only [average, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply, smul_eq_mul,
    avgCoeff, Finset.sum_mul, mul_assoc]
  rfl

/-- 命题 40.3 的证明：`|(1/k) ∑_{n<k} (-1)^{t(n)}| ≤ 1`，所以 `‖M_k x‖ ≤ ‖x‖`。 -/
theorem norm_avgCoeff_le {s : ℕ → Bool} (k : ℕ) (t : SectorIdx s) : ‖avgCoeff k t‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [avgCoeff]
  rw [avgCoeff, norm_mul, norm_inv, Complex.norm_natCast]
  have h : ‖∑ n ∈ Finset.range k, spinSign (t.1 n)‖ ≤ k := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_spinSign]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [inv_mul_le_iff₀ hk', mul_one]
  exact h

/-- 命题 40.3 的证明：在 `H_b̄` 中（`b̄` 是各项都是 `b` 的序列），`t` 只有有限多项不是 `b`，
所以 `(1/k) ∑_{n<k} (-1)^{t(n)}` 趋于 `(-1)^b`。 -/
theorem tendsto_avgCoeff (b : Bool) (t : SectorIdx fun _ => b) :
    Tendsto (fun k : ℕ => avgCoeff k t) atTop (𝓝 (spinSign b)) := by
  classical
  set F := t.2.toFinset
  set g : ℕ → ℂ := fun n => spinSign (t.1 n) - spinSign b
  have hg : ∀ n, n ∉ F → g n = 0 := by
    intro n hn
    have : t.1 n = b := by
      by_contra h
      exact hn (t.2.mem_toFinset.2 h)
    simp [g, this]
  set R := ∑ n ∈ F, ‖g n‖
  -- `|avgCoeff k t - (-1)^b| ≤ R / k`。
  have hbound : ∀ k : ℕ, 0 < k → ‖avgCoeff k t - spinSign b‖ ≤ R / k := by
    intro k hk
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have e : avgCoeff k t - spinSign b = (k : ℂ)⁻¹ * ∑ n ∈ Finset.range k, g n := by
      simp only [avgCoeff, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      field_simp
    rw [e, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_filter_of_ne (p := fun n => n ∈ F) fun n _ h => by
      by_contra hn
      exact h (by rw [hg n hn, norm_zero])]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.1 hn).2)
      fun n _ _ => norm_nonneg _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat R)
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact hbound k hk

/-- 命题 40.3 证明的第一段：在 `H_b̄` 中，`M_k x` 趋于 `(-1)^b x`。对只有有限多个系数不为 `0` 的
`z` 逐项计算；一般的 `x` 取这样的 `z` 使 `‖x - z‖` 小，再用 `‖M_k(x - z)‖ ≤ ‖x - z‖`。 -/
theorem tendsto_average_sigmaZ (b : Bool) (x : ℓ²(SectorIdx fun _ => b, ℂ)) :
    Tendsto (fun k => average (sigmaZ fun _ => b) k x) atTop (𝓝 (spinSign b • x)) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- 取只有有限多个系数不为 `0` 的 `z`，`‖x - z‖ < ε/3`。
  have hs := lp.hasSum_single (p := 2) (by norm_num) x
  obtain ⟨F, hF⟩ : ∃ F : Finset (SectorIdx fun _ => b),
      dist (∑ t ∈ F, lp.single 2 t (x t)) x < ε / 3 :=
    (hs.eventually (Metric.ball_mem_nhds x (by positivity))).exists
  set z := ∑ t ∈ F, lp.single 2 t (x t)
  -- `M_k z = ∑_{t ∈ F} avgCoeff k t • x_t e_t`，它趋于 `(-1)^b z`。
  have hsingle : ∀ k t (a : ℂ), average (sigmaZ fun _ => b) k (lp.single 2 t a) =
      avgCoeff k t • lp.single 2 t a := by
    intro k t a
    ext t'
    rw [average_sigmaZ_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases h : t' = t
    · subst h
      rfl
    · simp [lp.single_apply, h]
  have hz : Tendsto (fun k => average (sigmaZ fun _ => b) k z) atTop (𝓝 (spinSign b • z)) := by
    have e : ∀ k, average (sigmaZ fun _ => b) k z =
        ∑ t ∈ F, avgCoeff k t • lp.single 2 t (x t) := by
      intro k
      rw [average_eq, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← average_eq, hsingle]
    simp_rw [e]
    rw [Finset.smul_sum]
    exact tendsto_finsetSum _ fun t _ => (tendsto_avgCoeff b t).smul_const _
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hz (ε / 3) (by positivity)
  refine ⟨K, fun k hk => ?_⟩
  -- `‖M_k y‖ ≤ ‖y‖`。
  have hM : ∀ y : ℓ²(SectorIdx fun _ => b, ℂ), ‖average (sigmaZ fun _ => b) k y‖ ≤ ‖y‖ := by
    intro y
    refine lp.norm_mono (by norm_num) fun t => ?_
    rw [average_sigmaZ_apply, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_avgCoeff_le k t)
  have hlin : average (sigmaZ fun _ => b) k x =
      average (sigmaZ fun _ => b) k (x - z) + average (sigmaZ fun _ => b) k z := by
    rw [average_eq, average_eq, average_eq, map_sub, sub_add_cancel]
  have hxz : ‖x - z‖ < ε / 3 := by rw [← dist_eq_norm, dist_comm]; exact hF
  have hzK := hK k hk
  rw [dist_eq_norm] at hzK ⊢
  have hsgn : ‖spinSign b • (z - x)‖ = ‖z - x‖ := by rw [norm_smul, norm_spinSign, one_mul]
  calc ‖average (sigmaZ fun _ => b) k x - spinSign b • x‖
      = ‖average (sigmaZ fun _ => b) k (x - z) +
          (average (sigmaZ fun _ => b) k z - spinSign b • z) + spinSign b • (z - x)‖ := by
        rw [hlin, smul_sub]
        congr 1
        abel
    _ ≤ ‖average (sigmaZ fun _ => b) k (x - z)‖ +
          ‖average (sigmaZ fun _ => b) k z - spinSign b • z‖ + ‖spinSign b • (z - x)‖ :=
        norm_add₃_le
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [hsgn, norm_sub_rev z x]
        have := hM (x - z)
        linarith
    _ = ε := by ring

/-- 命题 40.3：`H_0̄` 上的 `(σ^z_n)_{n ∈ ℕ}` 与 `H_1̄` 上的 `(σ^z_n)_{n ∈ ℕ}` 不是酉等价的。
扇区写成基的指标集上的 `ℓ²`，`σ^z_n` 按系数作用。 -/
theorem sigmaZ_not_unitarilyEquivalent :
    ¬ UnitarilyEquivalent ℂ (sigmaZ fun _ => false) (sigmaZ fun _ => true) := by
  classical
  -- `H_0̄` 非零：它含有 `u_0̄`。
  have : Nontrivial ℓ²(SectorIdx fun _ => false, ℂ) := by
    let t₀ : SectorIdx fun _ => false := ⟨fun _ => false, by simp⟩
    refine ⟨⟨lp.single 2 t₀ (1 : ℂ), 0, fun h => ?_⟩⟩
    have h1 : (lp.single 2 t₀ (1 : ℂ) : ℓ²(SectorIdx fun _ => false, ℂ)) t₀ = 1 :=
      lp.single_apply_self (E := fun _ : SectorIdx fun _ => false => ℂ) 2 t₀ 1
    rw [h] at h1
    simp at h1
  refine not_unitarilyEquivalent_of_average _ _ (fun x => ?_) (fun y => ?_)
  · simpa [spinSign] using tendsto_average_sigmaZ false x
  · simpa [spinSign] using tendsto_average_sigmaZ true y

end AC.Ch40
