import AC.Ch16.WellOrder

/-!
# 第 16 章的 Lean 题（习题 16.9）的解答

`L_1 = Def(∅) = {∅}`（`L_one`）。由定理 16.4 第 2 条，排在 `∅` 前面的可构造集都属于 `L_1`，只能是 `∅` 本身；
由第 1 条的三歧性，`∅` 排在其余每个可构造集之前（`empty_ltL`）。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch16.Exercises

universe u

/-- 习题 16.9 所用：`L_1 = Def(∅) = {∅}`。 -/
theorem L_one : L 1 = ({∅} : ZFSet.{u}) := by
  rw [← zero_add (1 : Ordinal.{u}), L_add_one, L_zero, Def_empty]

/-- 习题 16.9：`∅` 是 `<_𝐋` 最小的可构造集：对每个不等于 `∅` 的可构造集 `x`，`∅ <_𝐋 x`。 -/
theorem empty_ltL {x : ZFSet.{u}} (hx : x ∈ Constructible.{u}) (hne : x ≠ ∅) : ltL ∅ x := by
  have h0 : (∅ : ZFSet.{u}) ∈ Constructible.{u} := ⟨1, empty_mem_L_one⟩
  have := ltL_isWellOrder.{u}
  rcases trichotomous_of (fun a b : Constructible.{u} => ltL a b) ⟨∅, h0⟩ ⟨x, hx⟩ with h | h | h
  · exact h
  · exact absurd (congrArg Subtype.val h).symm hne
  · -- 由定理 16.4 第 2 条，`x ∈ L_1 = {∅}`。
    have hx1 : x ∈ L 1 := ltL_initial.1 1 x ∅ empty_mem_L_one h
    rw [L_one, ZFSet.mem_singleton] at hx1
    exact absurd hx1 hne

end AC.Ch16.Exercises
