import Mathlib.Data.Set.Basic

/-!
# 定理 32.7 证明中的普通数学

定理 32.7 说的是 Bourbaki 的形式系统能证明什么，库中没有这个系统，所以它只有数学陈述。
这里证明的是它的证明中与形式系统无关的那一步：设 `τ` 对每个性质 `R` 给出一个元素 `τ R`，满足模式 S5
（只要某个 `t` 满足 `R`，`τ R` 就满足 `R`），则令 `f(y) = τ(x ∈ y)`，每个非空的 `y` 都有 `f(y) ∈ y`。
这不是定理 32.7 本身：Lean 的函数 `f` 不需要模式 S8 就存在，而正文的证明正是用 S8 把
`y ↦ r(y)` 收集成集合。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以库 `AC` 中
Lean 一般不检查选择公理的使用；这里的定理的公理报告是不依赖任何公理。
-/

namespace AC.Ch32

universe u

/-- 定理 32.7 证明中的普通数学：设 `τ : (α → Prop) → α` 满足 S5，`Y` 的每个元素都是 `α` 的非空子集，
则 `f(y) = τ(x ∈ y)` 对每个 `y ∈ Y` 满足 `f(y) ∈ y`。 -/
theorem choice_of_tau {α : Type u} (τ : (α → Prop) → α)
    (hτ : ∀ (R : α → Prop) (t : α), R t → R (τ R)) (Y : Set (Set α))
    (hY : ∀ y ∈ Y, y.Nonempty) : ∃ f : Set α → α, ∀ y ∈ Y, f y ∈ y :=
  ⟨fun y => τ (· ∈ y), fun y hy => match hY y hy with | ⟨t, ht⟩ => hτ (· ∈ y) t ht⟩

end AC.Ch32
