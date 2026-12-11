import Mathlib.Data.Set.Card
import AC.Ch11.Amenable

/-!
# 第 11 章的 Lean 题（习题 11.8）的解答

例 11.6 的第一句：有限群 `G` 上令 `μ(S) = |S| / |G|`，它是不变平均，所以有限群是可均群。
`|S|` 是 Mathlib 的 `Set.ncard S`，`|G|` 是 `Nat.card G`。再由定理 11.7，有限群作用在非空集合上
没有悖论分解。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch11.Exercises

open Set Pointwise

universe u v

/-- 习题 11.8（例 11.6 的第一句）：有限群是可均群，不变平均是 `μ(S) = |S| / |G|`。 -/
theorem isAmenable_of_finite (G : Type u) [Group G] [Finite G] : IsAmenable G := by
  have hpos : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  refine ⟨fun S => (S.ncard : ℝ) / Nat.card G, fun S => ⟨by positivity, ?_⟩, ?_, ?_, ?_⟩
  · -- `|S| ≤ |G|`。
    rw [div_le_one hpos]
    exact_mod_cast ncard_univ G ▸ ncard_le_ncard (subset_univ S) (toFinite _)
  · -- `μ(G) = 1`。
    simp only [ncard_univ]
    exact div_self hpos.ne'
  · -- 不相交时元素个数相加。
    intro S S' h
    simp only [ncard_union_eq h (toFinite S) (toFinite S'), Nat.cast_add, add_div]
  · -- `g • S` 是 `S` 在单射 `x ↦ g • x` 下的像，元素个数不变。
    intro g S
    simp only [← image_smul, ncard_image_of_injective S (MulAction.injective g)]

/-- 习题 11.8：有限群 `G` 作用在非空集合 `X` 上，`X` 没有 `G`-悖论分解（定理 11.7）。 -/
theorem not_hasParadoxicalDecomp_of_finite {G : Type u} {X : Type v} [Group G] [Finite G]
    [MulAction G X] [Nonempty X] : ¬ HasParadoxicalDecomp G (univ : Set X) :=
  not_hasParadoxicalDecomp_of_isAmenable (isAmenable_of_finite G)

end AC.Ch11.Exercises
