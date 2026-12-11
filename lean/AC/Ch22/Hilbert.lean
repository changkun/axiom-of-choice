import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import AC.Defs
import AC.Ch07.Dependent
import AC.Ch22.Nested

/-!
# Hilbert 空间中的最近点与 Riesz 表示（定理 22.1，定理 22.3 第 5 条）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

标量域是 `ℝ` 或 `ℂ`，写成 `RCLike 𝕜`；`H` 是 `𝕜` 上的内积空间（`InnerProductSpace 𝕜 H`），
完备是第 0.6 节的 `IsSeqComplete H`。Mathlib 的内积 `inner 𝕜 x y` 对第二个变元线性，
第 0.6 节的内积对第一个变元线性，所以正文的 `⟨x, y⟩` 是这里的 `inner 𝕜 y x`。
凸集按正文写成 `IsConvexSet 𝕜 C`：包含其中任意两点之间的线段。

三条结论先对有闭集套的性质（`NestedClosedProperty H`）的空间证明，证明按正文：

* 第 1 条：`C n` 是 `C` 中与 `u` 的距离不超过 `γ + 2^{-n}` 的点，由平行四边形等式
  （Mathlib 的 `parallelogram_law_with_norm`）得到 `‖y - z‖² ≤ 4(γ + 2^{-n})² - 4γ²`。
* 第 2 条：展开 `‖w - t y‖²`，取 `t = s · conj ⟨w, y⟩`。这一条不用完备性，也不用闭集套。
* 第 3 条：`N` 是 `f` 的核，由第 1、2 条得到与 `N` 正交的 `w`。

再把闭集套的性质换成引理 22.1（可分的空间，定理 22.1）或命题 22.1 第 1 条（依赖选择公理
推出可数选择公理，定理 22.3 第 5 条）。
-/

namespace AC.Ch22

universe u

open Set Filter Topology Metric RCLike
open scoped ENNReal ComplexConjugate

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- 22.2 节（第 7 章）：`C` 是凸集，即包含其中任意两点之间的线段。 -/
def IsConvexSet (C : Set H) : Prop :=
  ∀ y ∈ C, ∀ z ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : 𝕜) • y + ((1 - t : ℝ) : 𝕜) • z ∈ C

/-- 定理 22.1 第 1 条的证明：`C` 是凸集，`‖u - y‖ ≤ γ + δ`，`‖u - z‖ ≤ γ + δ`，`C` 中的点与 `u`
的距离都不小于 `γ ≥ 0`，则 `‖y - z‖² ≤ 4(γ + δ)² - 4γ²`。由平行四边形等式。 -/
theorem norm_sub_sq_le_of_convex {C : Set H} (hconv : IsConvexSet 𝕜 C) {u y z : H} {γ δ : ℝ}
    (hγ : 0 ≤ γ) (hy : y ∈ C) (hz : z ∈ C) (hyu : ‖u - y‖ ≤ γ + δ) (hzu : ‖u - z‖ ≤ γ + δ)
    (hmin : ∀ x ∈ C, γ ≤ ‖u - x‖) : ‖y - z‖ ^ 2 ≤ 4 * (γ + δ) ^ 2 - 4 * γ ^ 2 := by
  -- 中点 `m = (y + z)/2` 属于 `C`，所以 `‖u - m‖ ≥ γ`。
  set m : H := ((1 / 2 : ℝ) : 𝕜) • y + ((1 - 1 / 2 : ℝ) : 𝕜) • z with hm_def
  have hm : m ∈ C := hconv y hy z hz (1 / 2) (by norm_num) (by norm_num)
  have hum : γ ≤ ‖u - m‖ := hmin m hm
  -- `a = u - y`，`b = u - z`：`a + b = 2 (u - m)`，`a - b = z - y`。
  have hab : (u - y) + (u - z) = (2 : 𝕜) • (u - m) := by
    have e1 : (2 : 𝕜) * ((1 / 2 : ℝ) : 𝕜) = 1 := by push_cast; norm_num
    have e2 : (2 : 𝕜) * ((1 - 1 / 2 : ℝ) : 𝕜) = 1 := by push_cast; norm_num
    rw [hm_def, smul_sub, smul_add, smul_smul, smul_smul, e1, e2, one_smul, one_smul, two_smul]
    abel
  have hsum : ‖(u - y) + (u - z)‖ = 2 * ‖u - m‖ := by
    rw [hab, norm_smul, RCLike.norm_two]
  have hdiff : ‖(u - y) - (u - z)‖ = ‖y - z‖ := by
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
  have hpar := parallelogram_law_with_norm 𝕜 (u - y) (u - z)
  rw [hsum, hdiff] at hpar
  have h1 : ‖u - y‖ ^ 2 ≤ (γ + δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyu 2
  have h2 : ‖u - z‖ ^ 2 ≤ (γ + δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzu 2
  have h3 : γ ^ 2 ≤ ‖u - m‖ ^ 2 := pow_le_pow_left₀ hγ hum 2
  nlinarith

/-- 定理 22.1 第 1 条（对有闭集套性质的空间）：`H` 有闭集套的性质，`C` 是非空的闭凸集，
`u ∈ H`，则 `C` 中恰有一点 `v` 满足 `‖u - v‖ = d(u, C)`。 -/
theorem exists_unique_nearest_of_nested (hnest : NestedClosedProperty H) {C : Set H}
    (hC : IsClosed C) (hne : C.Nonempty) (hconv : IsConvexSet 𝕜 C) (u : H) :
    ∃! v, v ∈ C ∧ ‖u - v‖ = infDist u C := by
  set γ := infDist u C with hγ_def
  have hγ : 0 ≤ γ := infDist_nonneg
  have hmin : ∀ x ∈ C, γ ≤ ‖u - x‖ := fun x hx => by
    rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hx
  let δ : ℕ → ℝ := fun n => (1 / 2) ^ n
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  -- `C n = {y ∈ C : ‖u - y‖ ≤ γ + 2^{-n}}`。
  let Cn : ℕ → Set H := fun n => {y | y ∈ C ∧ ‖u - y‖ ≤ γ + δ n}
  -- 由下确界的定义，`C n` 非空。
  have hne' : ∀ n, (Cn n).Nonempty := by
    intro n
    obtain ⟨y, hy, hyu⟩ := (infDist_lt_iff hne).1 (show γ < γ + δ n by linarith [hδ n])
    exact ⟨y, hy, by rw [← dist_eq_norm]; exact hyu.le⟩
  -- `y ↦ ‖u - y‖` 连续，`C` 是闭集，所以 `C n` 是闭集。
  have hclosed : ∀ n, IsClosed (Cn n) := fun n =>
    hC.inter (isClosed_le (continuous_const.sub continuous_id).norm continuous_const)
  have hdec : ∀ n, Cn (n + 1) ⊆ Cn n := by
    intro n y ⟨hy, hyu⟩
    refine ⟨hy, hyu.trans ?_⟩
    have : δ (n + 1) ≤ δ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    linarith
  -- `diam C n ≤ √(4(γ + 2^{-n})² - 4γ²)`，它趋于 `0`。
  let r : ℕ → ℝ := fun n => Real.sqrt (4 * (γ + δ n) ^ 2 - 4 * γ ^ 2)
  have hdiam_le : ∀ n, ediam (Cn n) ≤ ENNReal.ofReal (r n) := by
    intro n
    refine ediam_le fun y hy z hz => ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, ← abs_norm]
    exact Real.abs_le_sqrt (norm_sub_sq_le_of_convex hconv hγ hy.1 hz.1 hy.2 hz.2 hmin)
  have hr : Tendsto r atTop (𝓝 0) := by
    have hc : Continuous fun t : ℝ => Real.sqrt (4 * (γ + t) ^ 2 - 4 * γ ^ 2) := by fun_prop
    have h := (hc.tendsto 0).comp hδlim
    have h0 : Real.sqrt (4 * (γ + 0) ^ 2 - 4 * γ ^ 2) = 0 := by simp
    rw [h0] at h
    exact h
  have hdiam : Tendsto (fun n => ediam (Cn n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => ENNReal.ofReal (r n)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      hdiam_le
  -- 由闭集套的性质，`⋂ n, C n` 恰好含有一点 `v`。
  obtain ⟨v, hv, huniq⟩ := hnest Cn hclosed hne' hdec hdiam
  have hvC : v ∈ C := (hv 0).1
  -- `γ ≤ ‖u - v‖ ≤ γ + 2^{-n}` 对每个 `n` 成立，所以 `‖u - v‖ = γ`。
  have hvu : ‖u - v‖ = γ := by
    refine le_antisymm ?_ (hmin v hvC)
    have hlim : Tendsto (fun n => γ + δ n) atTop (𝓝 γ) := by simpa using hδlim.const_add γ
    exact ge_of_tendsto' hlim fun n => (hv n).2
  refine ⟨v, ⟨hvC, hvu⟩, ?_⟩
  -- 若 `v' ∈ C` 也满足 `‖u - v'‖ = γ`，则 `v'` 属于每个 `C n`，所以 `v' = v`。
  rintro v' ⟨hv'C, hv'u⟩
  exact huniq v' fun n => ⟨hv'C, by rw [hv'u]; linarith [hδ n]⟩

/-- 定理 22.1 第 2 条：`M` 是 `H` 的子空间，`v ∈ M` 是 `M` 中离 `u` 最近的点，则 `u - v` 与 `M`
的每个向量正交。证明只用到 `v + t y ∈ M`，不用完备性和闭集套。 -/
theorem inner_eq_zero_of_nearest (M : Submodule 𝕜 H) {u v : H} (hv : v ∈ M)
    (hmin : ‖u - v‖ = infDist u (M : Set H)) (y : H) (hy : y ∈ M) : inner 𝕜 (u - v) y = 0 := by
  set w := u - v with hw
  set c : 𝕜 := inner 𝕜 w y with hc
  -- 对每个标量 `t`，`v + t y ∈ M`，所以 `‖w‖ ≤ ‖w - t y‖`。
  have hle : ∀ t : 𝕜, ‖w‖ ≤ ‖w - t • y‖ := by
    intro t
    have hmem : v + t • y ∈ (M : Set H) := M.add_mem hv (M.smul_mem t hy)
    have := infDist_le_dist_of_mem (x := u) hmem
    rw [← hmin, dist_eq_norm] at this
    calc ‖w‖ = ‖u - v‖ := by rw [hw]
      _ ≤ ‖u - (v + t • y)‖ := this
      _ = ‖w - t • y‖ := by rw [hw, sub_add_eq_sub_sub]
  -- 取 `t = s · conj c`，`s = 1 / (‖y‖² + 1)`。
  set s : ℝ := 1 / (‖y‖ ^ 2 + 1) with hs
  have hs0 : 0 < s := by positivity
  have hsy : s * ‖y‖ ^ 2 < 2 := by
    rw [hs, div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖y‖]
  set t : 𝕜 := (s : 𝕜) * conj c with ht
  -- `‖w - t y‖² = ‖w‖² - 2 Re ⟨w, t y⟩ + ‖t y‖²`，其中 `⟨w, t y⟩ = s ‖c‖²`，`‖t y‖ = s ‖c‖ ‖y‖`。
  have hre : re (inner 𝕜 w (t • y)) = s * ‖c‖ ^ 2 := by
    rw [inner_smul_right, ← hc, ht, mul_assoc, RCLike.conj_mul]
    norm_cast
  have hnt : ‖t • y‖ = s * ‖c‖ * ‖y‖ := by
    rw [norm_smul, ht, norm_mul, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos hs0]
  have hexp := norm_sub_sq (𝕜 := 𝕜) w (t • y)
  rw [hre, hnt] at hexp
  have hsq : ‖w‖ ^ 2 ≤ ‖w - t • y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hle t) 2
  -- 于是 `s ‖c‖² (s ‖y‖² - 2) ≥ 0`，而 `s > 0`、`s ‖y‖² < 2`，所以 `c = 0`。
  have hc0 : ‖c‖ ^ 2 * (s * (2 - s * ‖y‖ ^ 2)) ≤ 0 := by nlinarith
  have hpos : 0 < s * (2 - s * ‖y‖ ^ 2) := mul_pos hs0 (by linarith)
  have : ‖c‖ ^ 2 ≤ 0 := by
    by_contra h
    push Not at h
    linarith [mul_pos h hpos]
  have : ‖c‖ = 0 := by nlinarith [norm_nonneg c]
  exact norm_eq_zero.1 this

/-- 定理 22.1 第 3 条（对有闭集套性质的空间）：`H` 有闭集套的性质，则对 `H` 上的每个有界线性
泛函 `f`，恰有一个 `v ∈ H` 使每个 `x` 满足 `f x = ⟨x, v⟩`（这里写作 `inner 𝕜 v x`）。 -/
theorem riesz_of_nested (hnest : NestedClosedProperty H) (f : H →L[𝕜] 𝕜) :
    ∃! v : H, ∀ x, f x = inner 𝕜 v x := by
  -- 唯一性：两个这样的 `v`、`v'` 使每个 `x` 满足 `⟨x, v - v'⟩ = 0`，取 `x = v - v'`。
  have huniq : ∀ v v' : H, (∀ x, f x = inner 𝕜 v x) → (∀ x, f x = inner 𝕜 v' x) → v' = v := by
    intro v v' hv hv'
    have h0 : inner 𝕜 (v' - v) (v' - v) = (0 : 𝕜) := by
      rw [inner_sub_left, ← hv, ← hv', sub_self]
    exact (sub_eq_zero.1 (inner_self_eq_zero.1 h0))
  by_cases hf : ∀ x, f x = 0
  · -- `f = 0` 时取 `v = 0`。
    refine ⟨0, fun x => by rw [hf x, inner_zero_left], fun v' hv' => ?_⟩
    exact huniq 0 v' (fun x => by rw [hf x, inner_zero_left]) hv'
  push Not at hf
  -- 取 `u ∉ N`，这是一次存在量词消去。
  obtain ⟨u, hu⟩ := hf
  -- `N` 是 `f` 的零点集，它是闭子空间。
  let N : Submodule 𝕜 H := LinearMap.ker (f : H →ₗ[𝕜] 𝕜)
  have hNc : IsClosed (N : Set H) := f.isClosed_ker
  have hNconv : IsConvexSet 𝕜 (N : Set H) := fun y hy z hz t _ _ =>
    N.add_mem (N.smul_mem _ hy) (N.smul_mem _ hz)
  -- 由第 1 条，`N` 中有离 `u` 最近的点 `v₀`；`w = u - v₀`，由第 2 条，`w` 与 `N` 正交。
  obtain ⟨v₀, ⟨hv₀N, hv₀⟩, -⟩ :=
    exists_unique_nearest_of_nested hnest hNc ⟨0, N.zero_mem⟩ hNconv u
  set w := u - v₀ with hw
  have horth : ∀ y ∈ N, inner 𝕜 w y = 0 := inner_eq_zero_of_nearest N hv₀N hv₀
  -- `f w = f u - f v₀ = f u ≠ 0`，所以 `w ≠ 0`。
  have hv₀0 : f v₀ = 0 := hv₀N
  have hfw : f w = f u := by rw [hw, map_sub, hv₀0, sub_zero]
  have hfw0 : f w ≠ 0 := by rw [hfw]; exact hu
  have hw0 : w ≠ 0 := fun h => hfw0 (by rw [h, map_zero])
  have hnw : (‖w‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0)
  -- 对任意 `x`，`x - (f x / f w) w ∈ N`，与 `w` 正交，即 `⟨x, w⟩ = (f x / f w) ‖w‖²`。
  have hkey : ∀ x, inner 𝕜 w x = f x / f w * (‖w‖ : 𝕜) ^ 2 := by
    intro x
    have hmem : x - (f x / f w) • w ∈ N := by
      show f (x - (f x / f w) • w) = 0
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfw0, sub_self]
    have := horth _ hmem
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, sub_eq_zero] at this
    exact this
  -- `v = (conj (f w) / ‖w‖²) w`，则 `⟨x, v⟩ = f x`。
  have hval : ∀ x, f x = inner 𝕜 ((conj (f w) / (‖w‖ : 𝕜) ^ 2) • w) x := by
    intro x
    rw [inner_smul_left, hkey x, map_div₀, RCLike.conj_conj, map_pow, RCLike.conj_ofReal]
    field_simp
  exact ⟨_, hval, fun v' hv' => huniq _ v' hval hv'⟩

/-! ### 定理 22.1：可分的 Hilbert 空间 -/

/-- 定理 22.1 第 1 条：`H` 是可分的 Hilbert 空间，`C ⊆ H` 是非空的闭凸集，`u ∈ H`，则 `C` 中
恰有一点 `v` 满足 `‖u - v‖ = d(u, C)`。由引理 22.1。 -/
theorem nearest_point_of_separable [TopologicalSpace.SeparableSpace H] (hcomp : IsSeqComplete H)
    {C : Set H} (hC : IsClosed C) (hne : C.Nonempty) (hconv : IsConvexSet 𝕜 C) (u : H) :
    ∃! v, v ∈ C ∧ ‖u - v‖ = infDist u C :=
  exists_unique_nearest_of_nested (nestedClosedProperty_of_separable hcomp) hC hne hconv u

/-- 定理 22.1 第 3 条（Riesz 表示定理）：`H` 是可分的 Hilbert 空间，则对 `H` 上的每个有界线性
泛函 `f`，恰有一个 `v ∈ H` 使每个 `x` 满足 `f x = ⟨x, v⟩`（这里写作 `inner 𝕜 v x`）。
由引理 22.1。 -/
theorem riesz_of_separable [TopologicalSpace.SeparableSpace H] (hcomp : IsSeqComplete H)
    (f : H →L[𝕜] 𝕜) : ∃! v : H, ∀ x, f x = inner 𝕜 v x :=
  riesz_of_nested (nestedClosedProperty_of_separable hcomp) f

/-! ### 定理 22.3 第 5 条：依赖选择公理下的每个 Hilbert 空间 -/

/-- 定理 22.3 第 5 条（定理 22.1 第 1 条）：设依赖选择公理成立，`H` 是 Hilbert 空间，`C ⊆ H`
是非空的闭凸集，`u ∈ H`，则 `C` 中恰有一点 `v` 满足 `‖u - v‖ = d(u, C)`。
依赖选择公理推出可数选择公理（定理 7.4），再用命题 22.1 第 1 条。 -/
theorem nearest_point_of_dependentChoice (hDC : DependentChoice.{u}) (hcomp : IsSeqComplete H)
    {C : Set H} (hC : IsClosed C) (hne : C.Nonempty) (hconv : IsConvexSet 𝕜 C) (u : H) :
    ∃! v, v ∈ C ∧ ‖u - v‖ = infDist u C :=
  exists_unique_nearest_of_nested (nestedClosedProperty_of_countableChoice
    (AC.Ch07.countableChoice_of_dependentChoice hDC) hcomp) hC hne hconv u

/-- 定理 22.3 第 5 条（定理 22.1 第 3 条）：设依赖选择公理成立，`H` 是 Hilbert 空间，则对 `H` 上
的每个有界线性泛函 `f`，恰有一个 `v ∈ H` 使每个 `x` 满足 `f x = ⟨x, v⟩`。 -/
theorem riesz_of_dependentChoice (hDC : DependentChoice.{u}) (hcomp : IsSeqComplete H)
    (f : H →L[𝕜] 𝕜) : ∃! v : H, ∀ x, f x = inner 𝕜 v x :=
  riesz_of_nested (nestedClosedProperty_of_countableChoice
    (AC.Ch07.countableChoice_of_dependentChoice hDC) hcomp) f

end AC.Ch22
