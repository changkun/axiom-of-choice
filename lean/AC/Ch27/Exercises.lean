import AC.Ch27.Arithmetic

/-!
# 第 27 章的 Lean 题（习题 27.8）

"`x ⊆ y`"对引理 27.2 中的 `N` 绝对：对 `N` 的元素 `a`、`b`，在子结构 `N` 中 `a` 的元素都是 `b` 的元素，
当且仅当在 `V` 中如此。`subset_absolute` 直接对元素论证，`subset_absolute'` 把引理 27.2 的
`AC.Ch27.bounded_absolute` 用于有界公式 `∀ z ∈ x, z ∈ y`。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch27.Exercises

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 习题 27.8 第 1 题：直接证明。从右到左只需把 `N` 的元素看成 `V` 的元素；从左到右要用 `N` 的条件，
它保证 `V` 中 `a` 的元素 `z` 属于 `N`。 -/
theorem subset_absolute {V : Type*} [SetStructure V] (N : Set V)
    (hN : ∀ b ∈ N, ∀ a, a ∈ b → a ∈ N) (a b : N) :
    (∀ z : N, z ∈ a → z ∈ b) ↔ ∀ z : V, z ∈ a.val → z ∈ b.val := by
  constructor
  · intro h z hz
    exact h ⟨z, hN a a.2 z hz⟩ hz
  · intro h z hz
    exact h z hz

/-- 习题 27.8 第 2 题：由引理 27.2 得到同一个结论。公式 `∀ z ∈ x, z ∈ y` 是有界公式，
`bounded_absolute` 说它在 `N` 中和在 `V` 中对 `a`、`b` 同真同假。 -/
theorem subset_absolute' {V : Type*} [SetStructure V] (N : Set V)
    (hN : ∀ b ∈ N, ∀ a, a ∈ b → a ∈ N) (a b : N) :
    (∀ z : N, z ∈ a → z ∈ b) ↔ ∀ z : V, z ∈ a.val → z ∈ b.val := by
  have h := bounded_absolute N hN (φ := (“x y. ∀ z ∈ x, z ∈ y” : SetTheorySemisentence 2))
    (by simp [Semiformula.Operator.mem_def]) ![a, b] Empty.elim
  simpa using h

end AC.Ch27.Exercises
