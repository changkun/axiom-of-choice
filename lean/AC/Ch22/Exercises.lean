import Mathlib.Order.WellFounded
import AC.Ch22.Nested

/-!
# 第 22 章的 Lean 题（习题 22.9）的解答

习题 22.2 的 Lean 形式：稠密子集 `D` 上有良序 `r` 时，引理 22.1 的结论对完备度量空间成立。
证明照搬 `AC.Ch22.nested_closed_of_separable`，把"编号最小"换成"按 `r` 最小"，即 Mathlib 的
`WellFounded.min`，只用到 `D` 的每个非空子集有 `r` 最小元。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch22.Exercises

universe u

open Set Filter Topology Metric

/-- 习题 22.9（习题 22.2 的 Lean 形式）：设 `(X, d)` 是完备度量空间，`D ⊆ X` 稠密，`r` 是 `D`
上的良序，`C 0 ⊇ C 1 ⊇ ⋯` 是一列非空闭集，`diam C n` 趋于 `0`，则 `⋂ n, C n` 恰好含有一个点。 -/
theorem nested_closed_of_wellOrder {X : Type u} [MetricSpace X] (hcomp : IsSeqComplete X)
    (D : Set X) (hD : Dense D) (r : D → D → Prop) [IsWellOrder D r]
    (C : ℕ → Set X) (hC : ∀ n, IsClosed (C n)) (hne : ∀ n, (C n).Nonempty)
    (hdec : ∀ n, C (n + 1) ⊆ C n) (hdiam : Tendsto (fun n => ediam (C n)) atTop (𝓝 0)) :
    ∃! x, ∀ n, x ∈ C n := by
  -- `P n`：`D` 中与 `C n` 的距离小于 `2^{-n}` 的点。取 `y ∈ C n`，`B(y, 2^{-n})` 与 `D` 相交，
  -- 所以 `P n` 非空。
  let P : ℕ → Set D := fun n => {d | infDist (d : X) (C n) < (1 / 2) ^ n}
  have hP : ∀ n, (P n).Nonempty := by
    intro n
    obtain ⟨y, hy⟩ := hne n
    obtain ⟨d, hd, hdD⟩ := Metric.dense_iff.1 hD y _ (by positivity : (0 : ℝ) < (1 / 2) ^ n)
    exact ⟨⟨d, hdD⟩, (infDist_le_dist_of_mem hy).trans_lt (by rw [mem_ball] at hd; exact hd)⟩
  -- `a n` 是 `P n` 中按 `r` 最小的点，序列 `a` 由规则确定。
  have hwf : WellFounded r := IsWellOrder.wf
  let a : ℕ → X := fun n => (hwf.min (P n) (hP n) : X)
  obtain ⟨x, hx⟩ :=
    exists_mem_nested_of_approx hcomp hC hne hdec hdiam a fun n => hwf.min_mem (P n) (hP n)
  exact ⟨x, hx, fun y hy => eq_of_mem_nested hdiam hy hx⟩

end AC.Ch22.Exercises
