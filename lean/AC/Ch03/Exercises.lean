import ACStrict.WellOrder

/-!
# 第 3 章的 Lean 题（习题 3.8）的解答

两个定理用库 `ACStrict` 的写法重做命题 3.1：良序是第 6 章的自反形式
`ACStrict.IsWellOrder`，子集写成谓词。这个文件只导入库 `ACStrict`，证明也不经过 Mathlib，
所以公理报告与 `ACStrict` 中的一样有意义：两个证明都不依赖任何公理，排中律也用不到。
-/

namespace AC.Ch03.Exercises

universe u v

/-- 习题 3.8 第 1 问（命题 3.1，`ACStrict` 的写法）：设 `r` 是 `β` 上的良序，`j : α → β` 是单射，
则 `j x` 与 `j y` 在 `r` 下的先后给出 `α` 上的良序。 -/
theorem isWellOrder_comap {α : Type u} {β : Type v} (r : β → β → Prop)
    (hr : ACStrict.IsWellOrder r) (j : α → β) (hj : ∀ x y, j x = j y → x = y) :
    ACStrict.IsWellOrder (fun x y => r (j x) (j y)) where
  refl x := hr.refl (j x)
  trans x y z hxy hyz := hr.trans (j x) (j y) (j z) hxy hyz
  -- `j x = j y` 推出 `x = y`，这里用到 `j` 是单射。
  antisymm x y hxy hyx := hj x y (hr.antisymm (j x) (j y) hxy hyx)
  total x y := hr.total (j x) (j y)
  least S hS := by
    -- `j[S]` 写成谓词 `fun b => ∃ x, S x ∧ j x = b`，它非空，在 `r` 下有最小元 `j s`。
    obtain ⟨x, hx⟩ := hS
    obtain ⟨_, ⟨s, hs, rfl⟩, hmin⟩ := hr.least (fun b => ∃ x, S x ∧ j x = b) ⟨j x, x, hx, rfl⟩
    exact ⟨s, hs, fun y hy => hmin (j y) ⟨y, hy, rfl⟩⟩

/-- info: 'AC.Ch03.Exercises.isWellOrder_comap' does not depend on any axioms -/
#guard_msgs in #print axioms isWellOrder_comap

/-- 习题 3.8 第 2 问（命题 3.1 第 1 条，`ACStrict` 的写法）：可良序化的类型 `α` 的每个子集都可良序化。
子集写成谓词 `P`，`{x // P x}` 是满足 `P` 的元素组成的类型。 -/
theorem subset_wellOrderable {α : Type u} (P : α → Prop) :
    (∃ r : α → α → Prop, ACStrict.IsWellOrder r) →
      ∃ s : {x // P x} → {x // P x} → Prop, ACStrict.IsWellOrder s := by
  intro ⟨r, hr⟩
  -- 把每个元素送到 `α` 中的自己，这是单射。
  exact ⟨_, isWellOrder_comap r hr Subtype.val (fun _ _ h => Subtype.ext h)⟩

/-- info: 'AC.Ch03.Exercises.subset_wellOrderable' does not depend on any axioms -/
#guard_msgs in #print axioms subset_wellOrderable

end AC.Ch03.Exercises
