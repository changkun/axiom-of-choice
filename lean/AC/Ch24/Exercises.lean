import AC.Ch14.Games

/-!
# 第 24 章的 Lean 题（习题 24.8）的解答

第 1、2 问是习题 24.2 第一句的 Lean 写法：获胜集变大，I 的必胜策略仍然必胜；获胜集变小，
II 的必胜策略仍然必胜。第 3、4 问是例 24.1 第 1、2 条：写出的策略是必胜的。
-/

namespace AC.Ch24.Exercises

open AC.Ch14

/-- 习题 24.8 第 1 问（习题 24.2）：设 `A ⊆ B`。I 在 `G(A)` 中的必胜策略也是 I 在 `G(B)` 中的
必胜策略。 -/
theorem isWinningI_mono {A B : Set (ℕ → ℕ)} (hAB : A ⊆ B) {σ : StrategyI ℕ}
    (hσ : IsWinningI A σ) : IsWinningI B σ :=
  -- 服从 `σ` 的对局属于 `A`，从而属于 `B`。
  fun x hx => hAB (hσ x hx)

/-- 习题 24.8 第 2 问（习题 24.2）：设 `A ⊆ B`。II 在 `G(B)` 中的必胜策略也是 II 在 `G(A)` 中的
必胜策略。 -/
theorem isWinningII_anti {A B : Set (ℕ → ℕ)} (hAB : A ⊆ B) {τ : StrategyII ℕ}
    (hτ : IsWinningII B τ) : IsWinningII A τ :=
  -- 服从 `τ` 的对局不属于 `B`，从而不属于 `A`。
  fun x hx hxA => hτ x hx (hAB hxA)

/-- 习题 24.8 第 3 问（例 24.1 第 1 条）：`A = {x : x(2) > x(1)}`。I 的策略"出局面第 `1` 项加一"
在第 `2` 步出 `x(1) + 1`，它是必胜的。 -/
theorem isWinningI_succ : IsWinningI {x : ℕ → ℕ | x 1 < x 2} (fun p => p.1.getD 1 0 + 1) := by
  intro x hx
  -- 第 `2` 步的局面是 `⟨x(0), x(1)⟩`，I 出 `x(1) + 1`。
  have h := hx 1
  simp only [posI, restrict] at h
  simp [h, List.range_succ]

/-- 习题 24.8 第 4 问（例 24.1 第 2 条）：`A = {x : 有 k 使 x(2k+1) = 0}`。II 的策略"每一步都出 `1`"
是必胜的。 -/
theorem isWinningII_const_one :
    IsWinningII {x : ℕ → ℕ | ∃ k, x (2 * k + 1) = 0} (fun _ => 1) := by
  -- 服从这个策略的对局的每个奇数项都是 `1`，不等于 `0`。
  rintro x hx ⟨k, hk⟩
  rw [hx k] at hk
  exact one_ne_zero hk

end AC.Ch24.Exercises
