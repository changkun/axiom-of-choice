import AC.Ch21.Formulations
import AC.Ch38.Fubini

/-!
# 第 38 章的 Lean 题（习题 38.8）的解答

习题 38.2 的 Lean 写法：设 `ℝ ≈ ω₁`（第 21 章的 `AC.Ch21.RealEquivOmegaOne`），则平面是两个集合 `A`、`B` 的并，
`A` 的每条水平截线可数，`B` 的每条竖直截线可数。`e : ℝ ≃ ω₁` 给出例 38.4 的良序：`x ≺ y` 当且仅当
`e x < e y`。`A = {(x, y) | x ⪯ y}`，`B = {(x, y) | y ≺ x}`；`A^y` 沿 `e` 单射进比 `e(y) + 1` 小的序数组成的集合，
`B_x` 单射进比 `e(x)` 小的序数组成的集合，两者都可数，因为比 `ω₁` 小的序数都可数
（第 21 章的 `AC.Ch21.lt_omega_one_iff`），而 `ω₁` 是极限序数（Mathlib 的 `Cardinal.isSuccLimit_omega`）。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch38.Exercises

open Set Ordinal

/-- 习题 38.8（习题 38.2 的 Lean 写法）：设 `ℝ ≈ ω₁`。则 `ℝ² = A ∪ B`，其中 `A` 的每条水平截线 `A^y` 都可数，
`B` 的每条竖直截线 `B_x` 都可数。 -/
theorem sierpinski_decomposition (h : AC.Ch21.RealEquivOmegaOne) :
    ∃ A B : Set (ℝ × ℝ), A ∪ B = Set.univ ∧ (∀ y, AC.Sec05.IsCountable (hslice A y)) ∧
      ∀ x, AC.Sec05.IsCountable (AC.Ch26.slice B x) := by
  obtain ⟨e⟩ := h
  refine ⟨{p : ℝ × ℝ | e p.1 ≤ e p.2}, {p : ℝ × ℝ | e p.2 < e p.1}, ?_, fun y => ?_, fun x => ?_⟩
  · -- 任意两个序数可以比较。
    exact eq_univ_of_forall fun p => (le_or_gt (e p.1) (e p.2)).imp id id
  · -- `A^y` 单射进 `Iio (e(y) + 1)`，后者可数。
    have hlt : Order.succ ((e y : Ordinal.{0})) < ω₁ :=
      (Cardinal.isSuccLimit_omega 1).succ_lt (e y).2
    refine AC.Sec05.isCountable_of_embedding ⟨⟨fun x => ⟨(e x.1 : Ordinal.{0}),
      mem_Iio.2 (Order.lt_succ_iff.2 (show (e x.1 : Ordinal.{0}) ≤ e y from x.2))⟩,
      fun x x' hxx' => Subtype.ext (e.injective (Subtype.ext (by simpa using hxx')))⟩⟩
      ((AC.Ch21.lt_omega_one_iff _).1 hlt)
  · -- `B_x` 单射进 `Iio (e(x))`，后者可数。
    refine AC.Sec05.isCountable_of_embedding ⟨⟨fun y => ⟨(e y.1 : Ordinal.{0}),
      mem_Iio.2 (show (e y.1 : Ordinal.{0}) < e x from y.2)⟩,
      fun y y' hyy' => Subtype.ext (e.injective (Subtype.ext (by simpa using hyy')))⟩⟩
      ((AC.Ch21.lt_omega_one_iff _).1 (e x).2)

end AC.Ch38.Exercises
