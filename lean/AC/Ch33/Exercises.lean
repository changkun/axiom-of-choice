import AC.Ch07.Principles
import AC.Ch33.Ideal

/-!
# 第 33 章的 Lean 题（习题 33.8）的解答

习题 33.7 的前一半：`Idl(B)` 的点 `p` 给出 `B` 的超滤子 `{b : ↓b ∈ p}`，写成它的补集是
定义 7.5 意义下的素理想（第 7 章的 `AC.Ch07.IsPrimeIdeal`）。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch33.Exercises

universe u

open Order Order.Ideal

/-- 习题 33.8（习题 33.7 的一半）：设 `B` 是布尔代数，`p` 是 `Idl(B)` 的点。则 `{b : ↓b ∉ p}` 是
定义 7.5 意义下的素理想，即 `{b : ↓b ∈ p}` 是 `B` 的超滤子。 -/
theorem isPrimeIdeal_of_point {B : Type u} [BooleanAlgebra B] (p : Locale.PT (Order.Ideal B)) :
    AC.Ch07.IsPrimeIdeal {b : B | ¬ p (Order.Ideal.principal b)} := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- `↓0` 是 `Idl(B)` 的最小元，`p` 把它送到假。
    show ¬ p (principal ⊥)
    rw [principal_bot, map_bot]
    exact id
  · -- `↓1` 是最大元，`p` 把它送到真。
    show ¬ ¬ p (principal ⊤)
    rw [principal_top, map_top]
    exact fun h => h trivial
  · -- `↓(a ∨ b) = ↓a ∨ ↓b`，`p` 保持并。
    intro a ha b hb
    show ¬ p (principal (a ⊔ b))
    rw [principal_sup, map_sup]
    exact fun h => h.elim ha hb
  · -- `b ≤ a` 时 `↓b ≤ ↓a`，`p` 保序。
    intro a ha b hba hb
    exact ha (OrderHomClass.mono p (principal_le_iff.2 (mem_principal.2 hba)) hb)
  · -- `↓a ∧ ↓a' = ↓0`，所以 `↓a`、`↓a'` 不都属于 `p`。
    intro a
    by_contra h
    have h₁ : p (principal a) := not_not.1 fun h₁ => h (Or.inl h₁)
    have h₂ : p (principal aᶜ) := not_not.1 fun h₂ => h (Or.inr h₂)
    have h' : p (principal a ⊓ principal aᶜ) := by
      rw [map_inf]
      exact ⟨h₁, h₂⟩
    rw [← principal_inf, inf_compl_eq_bot, principal_bot, map_bot] at h'
    exact h'

end AC.Ch33.Exercises
