import AC.Ch14.Games

/-!
# 第 14 章的 Lean 题（习题 14.8）的解答

两个命题是习题 14.4 第 1 题的 Lean 写法：一方有必胜策略时，`y ↦ σ * y`（或 `x ↦ x * τ`）
是从 `{0,1}^ℕ` 到这一方赢下的对局组成的集合的单射。单射性来自引理 14.2 第 2 条。
-/

namespace AC.Ch14.Exercises

/-- 习题 14.8 第 1 问（习题 14.4 第 1 题的前一半）：如果 I 在 `G(A)` 中有必胜策略 `σ`，那么
`|{0,1}^ℕ| ≤ |A|`。 -/
theorem embedding_of_isWinningI {A : Set (ℕ → Bool)} {σ : StrategyI Bool}
    (h : IsWinningI A σ) : Nonempty ((ℕ → Bool) ↪ A) :=
  -- `σ * y` 服从 `σ`，所以属于 `A`；`y ↦ σ * y` 是单射。
  ⟨⟨fun y => ⟨playI σ y, h _ (playI_even σ y)⟩, fun _ _ hyy' =>
    (bijOn_playI σ).injOn trivial trivial (congrArg Subtype.val hyy')⟩⟩

/-- 习题 14.8 第 2 问（习题 14.4 第 1 题的后一半）：如果 II 在 `G(A)` 中有必胜策略 `τ`，那么
`|{0,1}^ℕ| ≤ |{0,1}^ℕ \ A|`。 -/
theorem embedding_of_isWinningII {A : Set (ℕ → Bool)} {τ : StrategyII Bool}
    (h : IsWinningII A τ) : Nonempty ((ℕ → Bool) ↪ (Aᶜ : Set (ℕ → Bool))) :=
  -- `x * τ` 服从 `τ`，所以不属于 `A`；`x ↦ x * τ` 是单射。
  ⟨⟨fun x => ⟨playII x τ, h _ (playII_odd x τ)⟩, fun _ _ hxx' =>
    (bijOn_playII τ).injOn trivial trivial (congrArg Subtype.val hxx')⟩⟩

end AC.Ch14.Exercises
