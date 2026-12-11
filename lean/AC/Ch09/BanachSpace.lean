import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.RCLike.Basic
import AC.Defs

/-!
# Banach 空间的三个定理（第 9 章 9.5 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

标量域是 `ℝ` 或 `ℂ`，写成 `RCLike 𝕜`；Banach 空间是带 `CompleteSpace` 的赋范空间。
有界线性算子是 `X →L[𝕜] Y`（连续即有界，定理 0.6.8），`‖T‖` 是 Mathlib 的算子范数，
即使 `‖T x‖ ≤ c ‖x‖` 处处成立的最小的 `c`，它等于正文的 `sup {‖T x‖ : ‖x‖ ≤ 1}`。

* 定理 9.5：`uniformBoundedness` 引用 Mathlib 的 `banach_steinhaus`，它的证明与正文的
  第一个证明一样经过 Baire 纲定理；`uniformBoundedness_of_countableChoice` 以可数选择公理
  为假设，按正文的证明思路（Sokal 和 Fellhauer 的论证）证明。
* 定理 9.6、9.7 在 `AC.Ch09.ClosedGraph` 中。
-/

namespace AC.Ch09

universe u v w

open Set Filter Topology

variable {𝕜 : Type w} [RCLike 𝕜]

/-! ### 定理 9.5 -/

/-- 定理 9.5：一致有界原理。`X` 是 Banach 空间，`Y` 是赋范空间，一族有界线性算子 `T α`
在每个点上有界，则它们的范数有界。引用 Mathlib 的 `banach_steinhaus`。 -/
theorem uniformBoundedness {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {A : Type u}
    (T : A → X →L[𝕜] Y) (h : ∀ x, BddAbove (range fun α => ‖T α x‖)) :
    BddAbove (range fun α => ‖T α‖) := by
  obtain ⟨C, hC⟩ := banach_steinhaus fun x =>
    let ⟨C, hC⟩ := h x
    ⟨C, fun α => hC ⟨α, rfl⟩⟩
  exact ⟨C, by rintro _ ⟨α, rfl⟩; exact hC α⟩

/-- 定理 9.5 的证明：对有界线性算子 `T` 和任意 `y`、`h`，
`‖T h‖ ≤ max (‖T (y + h)‖, ‖T (y - h)‖)`，因为 `2 T h = T (y + h) - T (y - h)`。 -/
theorem norm_apply_le_max {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) (y h : X) :
    ‖T h‖ ≤ max ‖T (y + h)‖ ‖T (y - h)‖ := by
  have h2 : (2 : 𝕜) • T h = T (y + h) - T (y - h) := by
    rw [map_add, map_sub, two_smul]
    abel
  have h3 : 2 * ‖T h‖ ≤ ‖T (y + h)‖ + ‖T (y - h)‖ := by
    have := norm_sub_le (T (y + h)) (T (y - h))
    rwa [← h2, norm_smul, RCLike.norm_ofNat] at this
  rcases le_total ‖T (y + h)‖ ‖T (y - h)‖ with hle | hle
  · rw [max_eq_right hle]
    linarith
  · rw [max_eq_left hle]
    linarith

/-- 定理 9.5：设可数选择公理成立，`X` 是 Banach 空间，`Y` 是赋范空间，一族有界线性算子
`T α` 在每个点上有界，则它们的范数有界。按正文的证明思路：由可数选择公理一次取定
`α n` 和 `x n`，此后沿 `y (n + 1) = y n ± 3^{-(n+1)} x n` 按规则取符号。 -/
theorem uniformBoundedness_of_countableChoice (hCC : CountableChoice.{max u v})
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {A : Type u} (T : A → X →L[𝕜] Y)
    (h : ∀ x, BddAbove (range fun α => ‖T α x‖)) : BddAbove (range fun α => ‖T α‖) := by
  by_contra hunb
  rw [not_bddAbove_iff] at hunb
  -- 由可数选择公理，对每个 `n` 取 `α n` 和 `‖x n‖ ≤ 1`，使 `‖T (α n)‖ > 4^n`，
  -- `‖T (α n) (x n)‖ > 2/3 ‖T (α n)‖`。
  obtain ⟨q, hq⟩ := hCC (fun n : ℕ => {p : A × X | ‖p.2‖ ≤ 1 ∧ (4 : ℝ) ^ n < ‖T p.1‖ ∧
      2 / 3 * ‖T p.1‖ < ‖T p.1 p.2‖}) fun n => by
    obtain ⟨_, ⟨α, rfl⟩, hα⟩ := hunb ((4 : ℝ) ^ n)
    have hpos : 0 < ‖T α‖ := lt_trans (by positivity) hα
    obtain ⟨x, hx1, hx2⟩ :=
      (T α).exists_lt_apply_of_lt_opNorm (show 2 / 3 * ‖T α‖ < ‖T α‖ by linarith)
    exact ⟨(α, x), hx1.le, hα, hx2⟩
  let α : ℕ → A := fun n => (q n).1
  let x : ℕ → X := fun n => (q n).2
  -- `c n = 3^{-(n+1)}`。
  let c : ℕ → ℝ := fun n => (1 / 3 : ℝ) ^ (n + 1)
  have hc : ∀ n, 0 < c n := fun n => by positivity
  -- 符号取使 `‖T (α n) (y (n + 1))‖` 较大的那个，相等时取加号。
  let step : ℕ → X → X := fun n z =>
    if ‖T (α n) (z - (c n : 𝕜) • x n)‖ ≤ ‖T (α n) (z + (c n : 𝕜) • x n)‖ then
      z + (c n : 𝕜) • x n else z - (c n : 𝕜) • x n
  let y : ℕ → X := fun n => Nat.rec 0 (fun n z => step n z) n
  have hy_succ : ∀ n, y (n + 1) = step n (y n) := fun n => rfl
  have hnorm_cx : ∀ n, ‖(c n : 𝕜) • x n‖ ≤ c n := fun n => by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (hc n)]
    exact mul_le_of_le_one_right (hc n).le (hq n).1
  -- `‖T (α n) (y (n + 1))‖ ≥ c n ‖T (α n) (x n)‖`。
  have hyT : ∀ n, c n * ‖T (α n) (x n)‖ ≤ ‖T (α n) (y (n + 1))‖ := by
    intro n
    have hmax := norm_apply_le_max (T (α n)) (y n) ((c n : 𝕜) • x n)
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (hc n)] at hmax
    rw [hy_succ]
    simp only [step]
    split_ifs with hle
    · exact hmax.trans (max_le le_rfl hle)
    · exact hmax.trans (max_le (not_le.1 hle).le le_rfl)
  -- `dist (y n) (y (n + 1)) ≤ (1/3) (1/3)^n`，所以 `y` 是 Cauchy 序列。
  have hdist : ∀ n, dist (y n) (y (n + 1)) ≤ 1 / 3 * (1 / 3) ^ n := by
    intro n
    have : 1 / 3 * (1 / 3 : ℝ) ^ n = c n := by simp only [c]; ring
    rw [this, hy_succ, dist_eq_norm]
    simp only [step]
    split_ifs
    · rw [sub_add_cancel_left, norm_neg]
      exact hnorm_cx n
    · rw [sub_sub_cancel]
      exact hnorm_cx n
  have hcauchy := cauchySeq_of_le_geometric (1 / 3 : ℝ) (1 / 3) (by norm_num) hdist
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- 极限 `z` 满足 `‖z - y (n + 1)‖ ≤ c n / 2`。
  have hzdist : ∀ n, dist (y (n + 1)) z ≤ c n / 2 := by
    intro n
    have := dist_le_of_le_geometric_of_tendsto (1 / 3 : ℝ) (1 / 3) (by norm_num) hdist hz (n + 1)
    have e : (1 : ℝ) / 3 * (1 / 3) ^ (n + 1) / (1 - 1 / 3) = (1 / 3) ^ (n + 1) / 2 := by ring
    rw [e] at this
    exact this
  -- 所以 `‖T (α n) z‖ ≥ c n ‖T (α n)‖ / 6`。
  have hlow : ∀ n, c n * ‖T (α n)‖ / 6 ≤ ‖T (α n) z‖ := by
    intro n
    have h1 := hyT n
    have h2 : c n * (2 / 3 * ‖T (α n)‖) ≤ c n * ‖T (α n) (x n)‖ :=
      mul_le_mul_of_nonneg_left (hq n).2.2.le (hc n).le
    have h3 : ‖T (α n) (y (n + 1))‖ - ‖T (α n) z‖ ≤ ‖T (α n)‖ * (c n / 2) := by
      refine (norm_sub_norm_le _ _).trans ?_
      rw [← map_sub]
      refine ((T (α n)).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [← dist_eq_norm]
      exact hzdist n
    nlinarith
  -- `z` 处有界：`‖T α z‖ ≤ C`。取 `n` 使 `(4/3)^n > 18 C`，矛盾。
  obtain ⟨C, hC⟩ := h z
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (18 * C) (show (1 : ℝ) < 4 / 3 by norm_num)
  have hTz : ‖T (α n) z‖ ≤ C := hC ⟨α n, rfl⟩
  have h43 : c n * (4 : ℝ) ^ n = 1 / 3 * (4 / 3) ^ n := by
    simp only [c]
    rw [pow_succ, mul_comm ((1 / 3 : ℝ) ^ n) _, mul_assoc, ← mul_pow]
    norm_num
  have h4 : c n * (4 : ℝ) ^ n < c n * ‖T (α n)‖ := mul_lt_mul_of_pos_left (hq n).2.1 (hc n)
  have := hlow n
  linarith

end AC.Ch09
