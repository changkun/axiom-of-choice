import AC.Ch29.Series
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Connected

/-!
# 第 29 章：解析延拓、ζ 函数与黎曼猜想（29.2 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 定理 29.3：`eqOn_of_isPreconnected`，按正文的连通性论证，零点的两种情形引用 Mathlib。
* 定理 29.4：`zeta_continuation`。存在性由 Mathlib 的 `riemannZeta` 给出，唯一性是定理 29.3。
* 定义 29.4、29.5：ζ 函数是 Mathlib 的 `riemannZeta`，`riemannZeta_continuation` 说它在 `ℂ ∖ {1}` 上全纯、
  在 `Re s > 1` 上等于级数，并且每个这样的函数在 `ℂ ∖ {1}` 上都等于它；`RiemannHypothesisStrip` 是定义 29.5，
  `riemannHypothesisStrip_iff` 证明它与 Mathlib 的 `RiemannHypothesis` 等价。
* 命题 29.1：`one_sub_two_cpow_mul_riemannZeta`（第 1 条）和 `riemannHypothesisStrip_iff_eta`（第 2 条）。

正文的全纯函数定义在开集 `U` 上；这里写成 `ℂ → ℂ` 的函数，`DifferentiableOn ℂ F U` 说它在 `U` 的
每一点有复导数，`U` 以外的值不起作用。
-/

namespace AC.Ch29

open Complex Filter Finset Topology Set

/-- 定理 29.3：设 `U` 是连通开集，`V ⊆ U` 是非空开集，`F`、`G` 是 `U` 上的全纯函数，并且在 `V` 上相等，
则 `F = G`。证明按正文：令 `h = F - G`，`X` 为 `h` 在其某个邻域上恒为 `0` 的点组成的集合，
`X` 与 `X` 的补集的内部是两个不交的开集，零点只有两种情形（引用 Mathlib 的
`DifferentiableOn.analyticAt`，即幂级数展开，和 `AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`），
所以它们盖住 `U`；`U` 连通，`X` 与 `U` 相交，所以 `U ⊆ X`。 -/
theorem eqOn_of_isPreconnected {U V : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hV : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ U) {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) (hG : DifferentiableOn ℂ G U) (hFG : EqOn F G V) :
    EqOn F G U := by
  set h : ℂ → ℂ := F - G with hh_def
  have hh : DifferentiableOn ℂ h U := hF.sub hG
  -- 零点的两种情形。
  have hclass : ∀ z ∈ U, (∀ᶠ w in 𝓝 z, h w = 0) ∨ ∀ᶠ w in 𝓝[≠] z, h w ≠ 0 := fun z hz =>
    (hh.analyticAt (hU.mem_nhds hz)).eventually_eq_zero_or_eventually_ne_zero
  set X : Set ℂ := {z | ∀ᶠ w in 𝓝 z, h w = 0} with hX
  have hXo : IsOpen X := isOpen_setOfPred_eventually_nhds
  -- `U` 中不属于 `X` 的点有一个邻域，其中的点都不属于 `X`。
  have hcover : U ⊆ X ∪ interior Xᶜ := by
    intro z hz
    by_cases hzX : z ∈ X
    · exact Or.inl hzX
    · right
      rw [mem_interior_iff_mem_nhds]
      rcases hclass z hz with h0 | hne
      · exact absurd h0 hzX
      · rw [eventually_nhdsWithin_iff] at hne
        filter_upwards [hne] with w hw
        by_cases hwz : w = z
        · rw [hwz]; exact hzX
        · exact fun hwX => hw hwz hwX.self_of_nhds
  have hdisj : Disjoint X (interior Xᶜ) :=
    Set.disjoint_left.2 fun z hzX hz => interior_subset hz hzX
  -- `X` 包含 `V`。
  have hmeet : (U ∩ X).Nonempty := by
    obtain ⟨v, hv⟩ := hVne
    refine ⟨v, hVU hv, ?_⟩
    filter_upwards [hV.mem_nhds hv] with w hw
    simp [h, hFG hw]
  have hsub : U ⊆ X := hUc.subset_left_of_subset_union hXo isOpen_interior hdisj hcover hmeet
  intro z hz
  have : h z = 0 := (hsub hz).self_of_nhds
  exact sub_eq_zero.mp this

/-- 定理 29.4 的证明：`ℂ ∖ {1}` 是连通的（Mathlib 的 `isConnected_compl_singleton_of_one_lt_rank`）。 -/
lemma isPreconnected_compl_one : IsPreconnected ({1}ᶜ : Set ℂ) :=
  (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected

/-- 定理 29.4 和命题 29.1 的证明：半平面 `Re s > r` 是开集。 -/
lemma isOpen_re_gt (r : ℝ) : IsOpen {s : ℂ | r < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- 定义 29.4：定义 29.2 的级数在实部大于 1 时等于 Mathlib 的 `riemannZeta`（`zeta_eq_tsum_one_div_nat_add_one_cpow`）。 -/
lemma riemannZeta_eq_zetaSeries {s : ℂ} (hs : 1 < s.re) : riemannZeta s = zetaSeries s := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, zetaSeries]
  refine tsum_congr fun n => ?_
  rw [Complex.cpow_neg, one_div, Nat.cast_add, Nat.cast_one]

/-- 定义 29.4：Mathlib 的 `riemannZeta` 就是定义 29.4 的 ζ 函数。它在 `ℂ ∖ {1}` 上全纯
（`differentiableAt_riemannZeta`），在 `Re s > 1` 上等于定义 29.2 的级数；每个有这两条性质的函数 `G`
在 `ℂ ∖ {1}` 上都等于它（定理 29.3）。 -/
theorem riemannZeta_continuation :
    DifferentiableOn ℂ riemannZeta {1}ᶜ ∧ (∀ s : ℂ, 1 < s.re → riemannZeta s = zetaSeries s) ∧
      ∀ G : ℂ → ℂ, DifferentiableOn ℂ G {1}ᶜ → (∀ s : ℂ, 1 < s.re → G s = zetaSeries s) →
        EqOn G riemannZeta {1}ᶜ := by
  have hF : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun s hs =>
    (differentiableAt_riemannZeta hs).differentiableWithinAt
  refine ⟨hF, fun s hs => riemannZeta_eq_zetaSeries hs, fun G hG hGs => ?_⟩
  refine eqOn_of_isPreconnected isOpen_compl_singleton isPreconnected_compl_one (isOpen_re_gt 1)
    ⟨2, by norm_num⟩ ?_ hG hF ?_
  · intro s hs h1
    rw [Set.mem_singleton_iff] at h1
    simp [h1] at hs
  · intro s hs
    rw [hGs s hs, riemannZeta_eq_zetaSeries hs]

/-- 定理 29.4：定义 29.2 的函数在 `ℂ ∖ {1}` 上有解析延拓，并且只有一个：有 `ℂ ∖ {1}` 上的全纯函数 `F`，
它在 `Re s > 1` 上等于级数；每个这样的 `G` 在 `ℂ ∖ {1}` 上与 `F` 相等。
由 `riemannZeta_continuation`，`F` 取 Mathlib 的 `riemannZeta`，唯一性是定理 29.3。 -/
theorem zeta_continuation :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {1}ᶜ ∧ (∀ s : ℂ, 1 < s.re → F s = zetaSeries s) ∧
      ∀ G : ℂ → ℂ, DifferentiableOn ℂ G {1}ᶜ → (∀ s : ℂ, 1 < s.re → G s = zetaSeries s) →
        EqOn G F {1}ᶜ :=
  ⟨riemannZeta, riemannZeta_continuation⟩

/-- 定义 29.5（黎曼猜想）：如果复数 `s` 满足 `0 < Re s < 1` 并且 `ζ(s) = 0`，那么 `Re s = 1/2`。
`ζ` 是定义 29.4 的 ζ 函数，即 Mathlib 的 `riemannZeta`（`riemannZeta_continuation` 说它是唯一的延拓）。 -/
def RiemannHypothesisStrip : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2

/-- 定义 29.5 之后的说明：`Re s ≤ 0` 处的零点只有平凡零点 `-2, -4, …`。由 Mathlib 的函数方程
`riemannZeta_one_sub`：`ζ(1-s)` 是 `ζ(s)` 乘以 `2(2π)^{-s} Γ(s) cos(πs/2)`，`Re s ≥ 1` 时 `ζ(s) ≠ 0`，
`Γ(s) ≠ 0`，所以 `cos(πs/2) = 0`。`s = 1` 的情形由 `ζ(0) = -1/2` 排除。 -/
lemma eq_trivial_zero_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) (hz : riemannZeta s = 0) :
    ∃ n : ℕ, s = -2 * (n + 1) := by
  set t := 1 - s with ht
  have hts : s = 1 - t := by rw [ht]; ring
  have hre : 1 ≤ t.re := by rw [ht, Complex.sub_re, Complex.one_re]; linarith
  have ht1 : t ≠ 1 := by
    intro h
    rw [hts, h, sub_self, riemannZeta_zero] at hz
    norm_num at hz
  have htn : ∀ n : ℕ, t ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [hts, riemannZeta_one_sub htn ht1] at hz
  have hζ := riemannZeta_ne_zero_of_one_le_re hre
  have hΓ := Complex.Gamma_ne_zero htn
  have hpow : (2 * (Real.pi : ℂ)) ^ (-t) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
      intro h; have := congrArg Complex.re h; simp at this; linarith)).2
      (by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne')
  have hcos : Complex.cos (Real.pi * t / 2) = 0 := by
    simpa [hζ, hΓ, hpow] using hz
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 hcos
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have htk : t = 2 * k + 1 := by
    have := hk
    field_simp at this
    exact this
  -- `t = 2k + 1` 的实部至少是 `1`，`t ≠ 1`，所以 `k ≥ 1`。
  have hk0 : 0 ≤ k := by
    have := congrArg Complex.re htk
    simp at this
    have : (0 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hk1 : k ≠ 0 := by
    rintro rfl
    exact ht1 (by simpa using htk)
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨(k - 1).toNat, by omega⟩
  refine ⟨n, ?_⟩
  rw [hts, htk]
  push_cast
  ring

/-- 定义 29.5 之后的说明：定义 29.5 与通常的说法等价。Mathlib 的 `RiemannHypothesis` 说：
`ζ(s) = 0`、`s` 不是平凡零点 `-2(n+1)`、`s ≠ 1` 时，`Re s = 1/2`。两者等价，因为 `ζ` 在 `Re s ≥ 1` 上没有零点
（Mathlib 的 `riemannZeta_ne_zero_of_one_le_re`），在 `Re s ≤ 0` 处只有平凡零点。 -/
theorem riemannHypothesisStrip_iff : RiemannHypothesisStrip ↔ RiemannHypothesis := by
  constructor
  · intro h s hz htriv hs1
    rcases lt_or_ge 0 s.re with h0 | h0
    · rcases lt_or_ge s.re 1 with h1 | h1
      · exact h s h0 h1 hz
      · exact absurd hz (riemannZeta_ne_zero_of_one_le_re h1)
    · exact absurd (eq_trivial_zero_of_re_nonpos h0 hz) htriv
  · intro h s h0 h1 hz
    refine h s hz ?_ ?_
    · rintro ⟨n, rfl⟩
      simp at h0
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · rintro rfl
      simp at h1

/-- 命题 29.1 第 1 条的证明：交错级数的部分和是全纯函数。 -/
lemma differentiable_etaPartial (N : ℕ) : Differentiable ℂ fun s => etaPartial s N := by
  unfold etaPartial
  refine Differentiable.fun_sum fun n _ => ?_
  refine (differentiable_const _).mul fun s => ?_
  exact differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast Nat.succ_ne_zero n))

/-- 命题 29.1 第 1 条的证明：在 `Re s > 0` 的每一点附近，前 `2N` 项的部分和一致收敛到 `η`。
在以 `x` 为圆心、半径为 `Re x / 2` 的圆盘中，`Re s ≥ u₀ = Re x / 2`，`|s| ≤ R = |x| + Re x / 2`，
由定理 29.2 第 2 条，误差不超过 `(R/u₀)(2N+1)^{-u₀}`。 -/
lemma tendstoLocallyUniformlyOn_eta :
    TendstoLocallyUniformlyOn (fun N s => etaPartial s (2 * N)) eta atTop {s : ℂ | 0 < s.re} := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  simp only [Set.mem_ofPred_eq] at hx
  set u₀ := x.re / 2 with hu₀
  have hu₀pos : 0 < u₀ := by positivity
  set R := ‖x‖ + u₀ with hR
  refine ⟨Metric.ball x u₀, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hu₀pos), ?_⟩
  -- `(R/u₀)(2N+1)^{-u₀}` 趋于 `0`。
  have hlim : Tendsto (fun N : ℕ => R / u₀ * ((2 * N + 1 : ℕ) : ℝ) ^ (-u₀)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => ((2 * N + 1 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_natCast_atTop_atTop.comp ?_
      exact tendsto_atTop_mono (fun N => show N ≤ 2 * N + 1 by omega) tendsto_id
    simpa using ((tendsto_rpow_neg_atTop hu₀pos).comp h1).const_mul (R / u₀)
  filter_upwards [(hlim.eventually (gt_mem_nhds hε)), eventually_gt_atTop 0] with N hN hN0
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hyre : u₀ ≤ y.re := by
    have := Complex.abs_re_le_norm (y - x)
    rw [Complex.sub_re] at this
    have := abs_le.1 (this.trans hy.le)
    linarith
  have hyR : ‖y‖ ≤ R := by
    have := norm_le_norm_add_norm_sub' y x
    linarith [norm_sub_rev y x]
  have hy0 : 0 < y.re := hu₀pos.trans_le hyre
  rw [dist_eq_norm]
  refine (norm_eta_sub_le hy0 N hN0).trans_lt (lt_of_le_of_lt ?_ hN)
  have hb : (1 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (2 * N)
  have hpow : ((2 * N + 1 : ℕ) : ℝ) ^ (-y.re) ≤ ((2 * N + 1 : ℕ) : ℝ) ^ (-u₀) :=
    Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  have hfrac : ‖y‖ / y.re ≤ R / u₀ :=
    div_le_div₀ (by linarith [norm_nonneg y]) hyR hu₀pos hyre
  exact mul_le_mul hfrac hpow (Real.rpow_nonneg (by positivity) _)
    (div_nonneg (by linarith [norm_nonneg x]) hu₀pos.le)

/-- 命题 29.1 第 1 条的证明：`η` 在 `Re s > 0` 上全纯（一致收敛的全纯函数列的极限，
Mathlib 的 `TendstoLocallyUniformlyOn.differentiableOn`）。 -/
lemma differentiableOn_eta : DifferentiableOn ℂ eta {s : ℂ | 0 < s.re} :=
  tendstoLocallyUniformlyOn_eta.differentiableOn
    (Eventually.of_forall fun N => (differentiable_etaPartial (2 * N)).differentiableOn)
    (isOpen_re_gt 0)

/-- 命题 29.1 第 1 条的证明：`{s : Re s > 0} ∖ {1}` 是连通的：它是两个象限、带形 `0 < Re s < 1` 和半平面 `Re s > 1` 这四个凸集之并，
相邻的两个有公共点。 -/
lemma isPreconnected_halfPlane_diff_one : IsPreconnected ({s : ℂ | 0 < s.re} ∩ {1}ᶜ) := by
  set C₁ : Set ℂ := {s | 0 < s.re} ∩ {s | 0 < s.im}
  set C₂ : Set ℂ := {s | 0 < s.re} ∩ {s | s.im < 0}
  set C₃ : Set ℂ := {s | 0 < s.re} ∩ {s | s.re < 1}
  set C₄ : Set ℂ := {s | 1 < s.re}
  have h₁ : IsPreconnected C₁ := ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have h₂ : IsPreconnected C₂ := ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have h₃ : IsPreconnected C₃ := ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have h₄ : IsPreconnected C₄ := (convex_halfSpace_re_gt 1).isPreconnected
  have h₁₃ : IsPreconnected (C₁ ∪ C₃) :=
    h₁.union (1 / 2 + I) (by norm_num [C₁]) (by norm_num [C₃]) h₃
  have h₁₃₂ : IsPreconnected (C₁ ∪ C₃ ∪ C₂) :=
    h₁₃.union (1 / 2 - I) (Or.inr (by norm_num [C₃])) (by norm_num [C₂]) h₂
  have h₁₃₂₄ : IsPreconnected (C₁ ∪ C₃ ∪ C₂ ∪ C₄) :=
    h₁₃₂.union (2 + I) (Or.inl (Or.inl (by norm_num [C₁]))) (by norm_num [C₄]) h₄
  convert h₁₃₂₄ using 1
  ext s
  simp only [C₁, C₂, C₃, C₄, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union,
    Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, h1⟩
    rcases lt_trichotomy s.im 0 with him | him | him
    · exact Or.inl (Or.inr ⟨h0, him⟩)
    · rcases lt_trichotomy s.re 1 with hre | hre | hre
      · exact Or.inl (Or.inl (Or.inr ⟨h0, hre⟩))
      · exact absurd (Complex.ext (by simpa using hre) (by simpa using him)) h1
      · exact Or.inr hre
    · exact Or.inl (Or.inl (Or.inl ⟨h0, him⟩))
  · rintro (((⟨h0, _⟩ | ⟨h0, h1⟩) | ⟨h0, _⟩) | h1)
    · exact ⟨h0, fun h => by simp [h] at *⟩
    · exact ⟨h0, fun h => by simp [h] at h1⟩
    · exact ⟨h0, fun h => by simp [h] at *⟩
    · exact ⟨by linarith, fun h => by simp [h] at h1⟩

/-- 命题 29.1 第 1 条：对 `Re s > 0`、`s ≠ 1`，`(1 - 2^{1-s}) ζ(s) = η(s)`。
证明按正文：两边都是连通开集 `{Re s > 0} ∖ {1}` 上的全纯函数，由定理 29.2 第 3 条，它们在 `Re s > 1` 上相等，
由定理 29.3，处处相等。 -/
theorem one_sub_two_cpow_mul_riemannZeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s = eta s := by
  have hU : IsOpen ({s : ℂ | 0 < s.re} ∩ {1}ᶜ) := (isOpen_re_gt 0).inter isOpen_compl_singleton
  have hF : DifferentiableOn ℂ (fun s => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s)
      ({s : ℂ | 0 < s.re} ∩ {1}ᶜ) := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    refine ((differentiableAt_const _).sub ?_).mul (differentiableAt_riemannZeta hz.2)
    exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl two_ne_zero)
  have hG : DifferentiableOn ℂ eta ({s : ℂ | 0 < s.re} ∩ {1}ᶜ) :=
    differentiableOn_eta.mono Set.inter_subset_left
  refine eqOn_of_isPreconnected hU isPreconnected_halfPlane_diff_one (isOpen_re_gt 1)
    ⟨2, by norm_num⟩ ?_ hF hG ?_ ⟨hs, hs1⟩
  · intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    refine ⟨by simp only [Set.mem_ofPred_eq]; linarith, fun h => ?_⟩
    rw [Set.mem_singleton_iff] at h
    simp [h] at hz
  · intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    show (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z = eta z
    rw [eta_eq_mul_zetaSeries hz, riemannZeta_eq_zetaSeries hz]

/-- 命题 29.1 第 2 条：黎曼猜想（定义 29.5）成立，当且仅当满足 `0 < Re s < 1` 和 `η(s) = 0` 的复数 `s`
都有 `Re s = 1/2`。证明按正文：`0 < Re s < 1` 时 `|2^{1-s}| = 2^{1-Re s} > 1`，所以 `1 - 2^{1-s} ≠ 0`。 -/
theorem riemannHypothesisStrip_iff_eta :
    RiemannHypothesisStrip ↔ ∀ s : ℂ, 0 < s.re → s.re < 1 → eta s = 0 → s.re = 1 / 2 := by
  have key : ∀ s : ℂ, 0 < s.re → s.re < 1 → (riemannZeta s = 0 ↔ eta s = 0) := by
    intro s h0 h1
    have hs1 : s ≠ 1 := fun h => by simp [h] at h1
    have hne : 1 - (2 : ℂ) ^ (1 - s) ≠ 0 := by
      intro h
      have h2 : ‖(2 : ℂ) ^ (1 - s)‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
      have h3 : ‖(2 : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - s.re) := by
        have := Complex.norm_cpow_eq_rpow_re_of_pos (x := 2) two_pos (1 - s)
        simpa using this
      have h4 : (1 : ℝ) < (2 : ℝ) ^ (1 - s.re) :=
        Real.one_lt_rpow (by norm_num) (by linarith)
      linarith
    rw [← one_sub_two_cpow_mul_riemannZeta h0 hs1, mul_eq_zero, or_iff_right hne]
  constructor
  · intro h s h0 h1 hz
    exact h s h0 h1 ((key s h0 h1).2 hz)
  · intro h s h0 h1 hz
    exact h s h0 h1 ((key s h0 h1).1 hz)

end AC.Ch29
