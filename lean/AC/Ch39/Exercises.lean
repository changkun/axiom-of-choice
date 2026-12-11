import AC.Ch08.Additive

/-!
# 第 39 章的 Lean 题（习题 39.8）的解答

习题 39.2 的 Lean 形式：如果每个可加函数都形如 `f(x) = f(1) x`，那么 `ℝ` 作为 `ℚ` 上的向量空间没有基，
选择公理不成立。由定理 8.5（`AC.Ch08.exists_discontinuous_of_hamelBasis`），Hamel 基给出处处不连续的
可加函数；由推论 8.3（`AC.Ch08.exists_hamelBasis_of_ac`），选择公理给出 Hamel 基。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch39.Exercises

/-- 习题 39.8（习题 39.2 的 Lean 形式）：如果每个可加函数 `f : ℝ → ℝ` 都形如 `f(x) = f(1) x`，那么 `ℝ`
没有 Hamel 基，选择公理不成立。 -/
theorem no_hamelBasis_of_linear (h : ∀ f : ℝ → ℝ, Ch08.IsAdditive f → ∀ x, f x = f 1 * x) :
    (¬ ∃ B : Set ℝ, Ch08.IsHamelBasis B) ∧ ¬ AxiomOfChoice.{0} := by
  have hB : ¬ ∃ B : Set ℝ, Ch08.IsHamelBasis B := by
    rintro ⟨B, hB⟩
    -- 定理 8.5：Hamel 基给出处处不连续的可加函数，而它形如 `f(x) = f(1) x`，是连续的。
    obtain ⟨f, hf, hdisc⟩ := Ch08.exists_discontinuous_of_hamelBasis hB
    apply hdisc 0
    rw [show f = fun x => f 1 * x from funext (h f hf)]
    exact (continuous_const.mul continuous_id).continuousAt
  -- 推论 8.3：选择公理给出 Hamel 基。
  exact ⟨hB, fun hAC => hB (Ch08.exists_hamelBasis_of_ac hAC)⟩

end AC.Ch39.Exercises
