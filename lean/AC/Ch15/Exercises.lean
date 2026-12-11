import AC.Ch15.Absoluteness

/-!
# 第 15 章的 Lean 题（习题 15.8）

外延公理对传递子结构绝对的一半：`V` 中外延性成立，`N ⊆ V` 向下封闭（引理 15.2 的条件），则子结构 `N` 中
外延性也成立。这是习题 15.7 第一问在任意结构中的写法。`ext_of_downward_closed` 直接对元素论证；
两个方向都要用 `hN`，它保证 `V` 中 `x` 或 `y` 的元素属于 `N`。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace AC.Ch15.Exercises

/-- 习题 15.8：设结构 `V` 中外延性成立，`N ⊆ V` 中元素的元素都属于 `N`。则子结构 `N` 中外延性成立：
`N` 的两个元素在 `N` 中有相同的元素，它们就相等。 -/
theorem ext_of_downward_closed {V : Type*} [SetStructure V]
    (hext : ∀ x y : V, (∀ z, z ∈ x ↔ z ∈ y) → x = y)
    (N : Set V) (hN : ∀ b ∈ N, ∀ a, a ∈ b → a ∈ N) :
    ∀ x y : N, (∀ z : N, z ∈ x ↔ z ∈ y) → x = y := by
  intro x y h
  apply Subtype.ext
  apply hext
  intro z
  constructor
  · intro hz
    exact (h ⟨z, hN x x.2 z hz⟩).1 hz
  · intro hz
    exact (h ⟨z, hN y y.2 z hz⟩).2 hz

end AC.Ch15.Exercises
