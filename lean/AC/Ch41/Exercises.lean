import AC.Ch14.Hats
import AC.Ch22.Baire

/-!
# 第 41 章的 Lean 题（习题 41.9）的解答

定理 41.6 的证明的第一步：对任何猜法 `g`，把每种戴法的第 `n` 项换一种颜色（第 22 章的 `flipAt n`），
第 `n` 号猜对的戴法组成的集合恰好变成它的补集（图 41.3）。证明只用到猜法的定义和 `flipAt` 是自己的
逆映射，不用任何选择原理，也不用任何测度。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch41.Exercises

open Set AC.Ch22

/-- 习题 41.9：`g` 是猜法时，`θ_n[C_n]` 是 `C_n` 的补集，其中 `C_n = {x | g_n(x) = x(n)}`。 -/
theorem flipAt_image_right {g : ℕ → (ℕ → Bool) → Bool} (hg : Ch14.IsGuessing g) (n : ℕ) :
    flipAt n '' {x | g n x = x n} = {x | g n x = x n}ᶜ := by
  -- `θ_n(x)` 与 `x` 只在第 `n` 项不同，第 `n` 号的猜测不变，而他的帽子换了颜色。
  have key : ∀ x, g n (flipAt n x) = g n x ∧ flipAt n x n = !x n := fun x =>
    ⟨hg n _ _ fun m hm => by simp [flipAt, hm], by simp [flipAt]⟩
  ext y
  simp only [mem_image, mem_compl_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [(key x).1, (key x).2, hx]
    cases x n <;> decide
  · intro hy
    refine ⟨flipAt n y, ?_, flipAt_flipAt n y⟩
    rw [(key y).1, (key y).2]
    cases h : g n y <;> cases h' : y n <;> simp_all

end AC.Ch41.Exercises
