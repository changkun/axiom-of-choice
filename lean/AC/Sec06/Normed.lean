import Mathlib.Analysis.RCLike.Basic

/-!
# 第 0.6 节 泛函分析（定理 0.6.8）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。定理 0.6.8 在正文中是〔ZF〕。

标量域是 `ℝ` 或 `ℂ`，写成 Mathlib 的 `RCLike 𝕜`。赋范空间是 `NormedAddCommGroup V` 加上
`NormedSpace 𝕜 V`，度量是 `‖x - y‖`。线性算子是 `V →ₗ[𝕜] W`，连续指按范数给出的拓扑连续。
证明按正文的论证；Mathlib 中对应的是 `AddMonoidHomClass.continuous_of_bound` 和
`SemilinearMapClass.bound_of_continuous`。
-/

namespace AC.Sec06

universe u v w

/-- 定理 0.6.8：赋范空间之间的线性算子 `T` 是连续映射，当且仅当它是有界线性算子。 -/
theorem continuous_iff_bounded {𝕜 : Type u} [RCLike 𝕜] {V : Type v} {W : Type w}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (T : V →ₗ[𝕜] W) : Continuous T ↔ ∃ c : ℝ, ∀ x, ‖T x‖ ≤ c * ‖x‖ := by
  constructor
  · intro hT
    -- `T⁻¹[B(0, 1)]` 是含 `0` 的开集，取 `δ > 0` 使 `B(0, δ)` 包含于它。
    have hopen : IsOpen (T ⁻¹' Metric.ball 0 1) := Metric.isOpen_ball.preimage hT
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 (by simp)
    refine ⟨2 / δ, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    -- `y = (δ / (2‖x‖)) x` 满足 `‖y‖ < δ`，所以 `‖T y‖ < 1`。
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    set t : ℝ := δ / (2 * ‖x‖) with ht_def
    have ht : 0 < t := by positivity
    have htx : t * ‖x‖ = δ / 2 := by
      rw [ht_def]
      field_simp
    have hy : ((t : 𝕜) • x) ∈ Metric.ball (0 : V) δ := by
      rw [mem_ball_zero_iff, norm_smul, RCLike.norm_ofReal, abs_of_pos ht, htx]
      linarith
    have h1 := hball hy
    rw [Set.mem_preimage, mem_ball_zero_iff, map_smul, norm_smul, RCLike.norm_ofReal,
      abs_of_pos ht] at h1
    -- 即 `‖T x‖ < (2/δ)‖x‖`。
    have h2 : ‖T x‖ * δ < 2 * ‖x‖ := by
      have : t * ‖T x‖ * (2 * ‖x‖) < 1 * (2 * ‖x‖) := by
        exact mul_lt_mul_of_pos_right h1 (by positivity)
      rw [ht_def] at this
      field_simp at this
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    linarith
  · rintro ⟨c, hc⟩
    -- 常数换成非负的 `c' = max c 0`，仍有 `‖T x‖ ≤ c' ‖x‖`。
    set c' := max c 0 with hc'_def
    have hc'0 : 0 ≤ c' := le_max_right _ _
    have hc' : ∀ x, ‖T x‖ ≤ c' * ‖x‖ := fun x =>
      (hc x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    -- 对开集 `U` 和 `x ∈ T⁻¹[U]`，取 `r > 0` 使 `B(T x, r) ⊆ U`，则 `B(x, r / (c' + 1)) ⊆ T⁻¹[U]`。
    rw [continuous_def]
    intro U hU
    rw [Metric.isOpen_iff] at hU ⊢
    intro x hx
    obtain ⟨r, hr, hrU⟩ := hU (T x) hx
    refine ⟨r / (c' + 1), by positivity, fun y hy => hrU ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    rw [← map_sub]
    calc ‖T (y - x)‖ ≤ c' * ‖y - x‖ := hc' _
      _ ≤ c' * (r / (c' + 1)) := mul_le_mul_of_nonneg_left hy.le hc'0
      _ < r := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

end AC.Sec06
