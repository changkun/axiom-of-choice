import ACStrict.Basic

/-!
# 良序定理推出选择公理（定理 6.1 的反方向）

良序关系写成自反的形式 `r`（相当于 `≤`），最小元原理是它的一个字段。
选择函数取每个 `S i` 在 `r` 下的最小元，它由规则唯一确定，所以不用排中律。
-/

namespace ACStrict

universe u

/-- 定理 6.1 中的良序（自反形式，相当于 `≤`）：`r` 自反、传递、反对称、完全，并且每个非空子集有最小元。 -/
structure IsWellOrder {α : Type u} (r : α → α → Prop) : Prop where
  /-- 自反性。 -/
  refl : ∀ a, r a a
  /-- 传递性。 -/
  trans : ∀ a b c, r a b → r b c → r a c
  /-- 反对称性。 -/
  antisymm : ∀ a b, r a b → r b a → a = b
  /-- 完全性：任意两个元素可比较。 -/
  total : ∀ a b, r a b ∨ r b a
  /-- 每个非空子集有最小元。 -/
  least : ∀ S : α → Prop, (∃ x, S x) → ∃ m, S m ∧ ∀ y, S y → r m y

/-- 定理 6.1：每个集合上都有良序。 -/
def WellOrderingTheorem : Prop := ∀ (α : Type u), ∃ r : α → α → Prop, IsWellOrder r

/-- 定理 6.1 反方向：良序定理推出选择公理，选择函数在 `i` 处的值是 `S i` 的最小元。 -/
theorem ac_of_wellOrdering : WellOrderingTheorem.{u} → AxiomOfChoice.{u} := by
  intro hW I α S hS
  obtain ⟨r, hr⟩ := hW α
  refine ⟨fun i x => S i x ∧ ∀ y, S i y → r x y, ?_, ?_⟩
  · intro i
    obtain ⟨m, hm, hmin⟩ := hr.least (S i) (hS i)
    refine ⟨m, ⟨hm, hmin⟩, ?_⟩
    intro y ⟨hy, hymin⟩
    exact hr.antisymm y m (hymin m hm) (hmin y hy)
  · intro i x hx
    exact hx.1

/-- info: 'ACStrict.ac_of_wellOrdering' does not depend on any axioms -/
#guard_msgs in #print axioms ac_of_wellOrdering

end ACStrict
