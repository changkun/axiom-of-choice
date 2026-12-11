import AC.Ch08.Additive

/-!
# 第 8 章的 Lean 题（习题 8.9）的解答

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。证明与习题 8.3 相同：单调的可加函数在 `(0, 1)` 上以
`f(1)` 为上界，再用命题 8.4 第 2 条。
-/

namespace AC.Ch08.Exercises

/-- 习题 8.9：单调的可加函数 `f` 满足 `f x = f(1) x`。 -/
theorem eq_mul_of_monotone {f : ℝ → ℝ} (hf : IsAdditive f) (hm : Monotone f) :
    ∀ x, f x = f 1 * x :=
  -- `x ∈ (0, 1)` 时 `x ≤ 1`，所以 `f x ≤ f 1`。
  hf.eq_mul_of_bddAbove zero_lt_one ⟨f 1, by
    rintro _ ⟨x, hx, rfl⟩
    exact hm hx.2.le⟩

end AC.Ch08.Exercises
