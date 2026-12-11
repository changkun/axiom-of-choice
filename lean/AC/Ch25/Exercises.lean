import AC.Ch25.Borel

/-!
# 第 25 章的 Lean 题（习题 25.8）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

例 25.1 的 `E`（从某一项起全为 `0` 的序列）是闭集 `E_N` 的并，属于 `Σ⁰_2`；它的补集 `I`
（有无穷多项不为 `0` 的序列）因此属于 `Π⁰_2`。两条都由定义 25.1 直接得到，不用选择。
-/

namespace AC.Ch25.Exercises

open Set

/-- 习题 25.8：例 25.1 的 `E_N = {x | n ≥ N 时 x(n) = 0}` 是闭集。 -/
theorem isClosed_eventuallyZeroFrom (N : ℕ) :
    IsClosed {x : ℕ → ℕ | ∀ n, N ≤ n → x n = 0} := by
  have : {x : ℕ → ℕ | ∀ n, N ≤ n → x n = 0} = ⋂ n, ⋂ (_ : N ≤ n), {x : ℕ → ℕ | x n = 0} := by
    ext x
    simp
  rw [this]
  exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_eq (continuous_apply n)
    continuous_const

/-- 习题 25.8：例 25.1 的 `E` 属于 `Σ⁰_2`。 -/
theorem eventuallyZero_isSigma0_two :
    IsSigma0 2 {x : ℕ → ℕ | ∃ N, ∀ n, N ≤ n → x n = 0} := by
  have hE : {x : ℕ → ℕ | ∃ N, ∀ n, N ≤ n → x n = 0} =
      ⋃ N, {x : ℕ → ℕ | ∀ n, N ≤ n → x n = 0} := by
    ext x
    simp
  rw [hE]
  exact .iUnion _ (fun _ => 1) one_lt_two (fun _ => le_rfl) (fun _ => one_lt_two) fun N =>
    .isOpen (isClosed_eventuallyZeroFrom N).isOpen_compl

/-- 习题 25.8：例 25.1 的 `I`，有无穷多项不为 `0` 的序列组成的集合，属于 `Π⁰_2`。 -/
theorem infinitelyNonzero_isPi0_two :
    IsPi0 2 {x : ℕ → ℕ | ∀ N, ∃ n, N ≤ n ∧ x n ≠ 0} := by
  have hI : {x : ℕ → ℕ | ∀ N, ∃ n, N ≤ n ∧ x n ≠ 0}ᶜ = {x : ℕ → ℕ | ∃ N, ∀ n, N ≤ n → x n = 0} := by
    ext x
    simp
  rw [IsPi0, hI]
  exact eventuallyZero_isSigma0_two

end AC.Ch25.Exercises
