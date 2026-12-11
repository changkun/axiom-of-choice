import AC.Ch03
import AC.Ch05.Cardinals
import AC.Ch06.Lemmas

/-!
# 不能良序化的集合与它的 Hartogs 数（定理 20.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

集合写成类型 `X`，`|X| ≤ |Y|` 写成 `Nonempty (X ↪ Y)`。`X` 可以良序化是第 3 章的
`AC.Ch03.WellOrderable X`。Hartogs 数 `ℵ(X)` 是第 5 章的 `AC.Ch05.hartogs X`，它作为集合写成
比它小的序数组成的集合 `Set.Iio (hartogs X)`，与第 5 章相同。

* 第 1 条：按正文，由引理 6.2（`AC.Ch06.wellOrder_embedding`）和第 3 条。
* 第 2 条：按正文，把 `α` 上的顺序沿单射拉回，即命题 3.1（`AC.Ch03.isWellOrder_of_injective`）。
* 第 3 条：引理 6.3，这里用定理 5.12 的 `AC.Ch05.hartogs_spec`。
* 最后一句：由第 2、3 条。在 Lean 中每个类型都可以良序化，所以这一条的假设对任何类型都不成立，
  它只证实写出的论证。
-/

namespace AC.Ch20

universe u v

/-- 定理 20.1 第 1 条：如果 `X` 可以良序化，那么 `|X| ≤ |ℵ(X)|`。 -/
theorem embedding_hartogs_of_wellOrderable {X : Type u} (h : Ch03.WellOrderable X) :
    Nonempty (X ↪ Set.Iio (Ch05.hartogs X)) := by
  obtain ⟨r, hr⟩ := h
  -- 由引理 6.2，`X` 与 `ℵ(X)` 之间有一个能单射进另一个；由第 3 条，只能是 `X` 单射进 `ℵ(X)`。
  rcases @Ch06.wellOrder_embedding X (Set.Iio (Ch05.hartogs X)) r (· < ·) hr isWellOrder_lt
    with h | h
  · exact h
  · obtain ⟨g⟩ := h
    exact ((Ch05.hartogs_spec X).2.1.false g).elim

/-- 定理 20.1 第 2 条：如果有序数 `α` 使 `|X| ≤ |α|`，那么 `X` 可以良序化。
`x ≼ y` 当且仅当 `j(x) ≤ j(y)`，这里写成严格的形式 `j(x) < j(y)`。 -/
theorem wellOrderable_of_embedding_ordinal {X : Type u} {α : Ordinal.{v}}
    (h : Nonempty (X ↪ Set.Iio α)) : Ch03.WellOrderable X := by
  obtain ⟨j⟩ := h
  exact ⟨_, @Ch03.isWellOrder_of_injective _ _ (· < ·) isWellOrder_lt j j.injective⟩

/-- 定理 20.1 第 3 条：`|ℵ(X)| ≤ |X|` 不成立，即没有从 `ℵ(X)` 到 `X` 的单射。 -/
theorem not_hartogs_embedding (X : Type u) : IsEmpty (Set.Iio (Ch05.hartogs X) ↪ X) :=
  (Ch05.hartogs_spec X).2.1

/-- 定理 20.1 最后一句：`X` 不能良序化时，`|X| ≤ |ℵ(X)|` 和 `|ℵ(X)| ≤ |X|` 都不成立。 -/
theorem not_comparable_hartogs {X : Type u} (h : ¬ Ch03.WellOrderable X) :
    IsEmpty (X ↪ Set.Iio (Ch05.hartogs X)) ∧ IsEmpty (Set.Iio (Ch05.hartogs X) ↪ X) :=
  ⟨⟨fun j => h (wellOrderable_of_embedding_ordinal ⟨j⟩)⟩, not_hartogs_embedding X⟩

end AC.Ch20
