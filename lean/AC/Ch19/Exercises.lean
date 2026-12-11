import AC.Ch19.Cofinality

/-!
# 第 19 章的 Lean 题（习题 19.9）的解答

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch19.Exercises

universe u

open Ordinal Order Set

/-- 习题 19.9（例 19.1 第 1 条）：后继序数 `β + 1` 的共尾度是 `1`。单元素集 `{β}` 是共尾子集，序型是 `1`；
序型为 `0` 的共尾子集是空集，而 `β < β + 1` 不被空集的任何元素超过。 -/
theorem isCof_add_one (β : Ordinal.{u}) : IsCof (β + 1) 1 := by
  let b : Set.Iio (β + 1) := ⟨β, Set.mem_Iio.2 (lt_add_one β)⟩
  have hb : ∀ γ : Set.Iio (β + 1), γ ≤ b := fun γ =>
    show γ.1 ≤ β from Order.lt_add_one_iff.1 (Set.mem_Iio.1 γ.2)
  refine ⟨⟨{b}, fun γ => ⟨b, rfl, hb γ⟩, ⟨?_⟩⟩, fun γ ⟨X, hX, ⟨e⟩⟩ => ?_⟩
  · -- `1 = {0}` 与 `{β}` 都只有一个元素。
    refine
      { toFun := fun _ => ⟨b, rfl⟩
        invFun := fun _ => ⟨0, Set.mem_Iio.2 zero_lt_one⟩
        left_inv := fun x => Subtype.ext (Order.lt_one_iff.1 x.2).symm
        right_inv := fun y => Subtype.ext y.2.symm
        map_rel_iff' := fun {x y} => ?_ }
    have hx : x = y := Subtype.ext ((Order.lt_one_iff.1 x.2).trans
      (Order.lt_one_iff.1 y.2).symm)
    simp [hx]
  · -- 序型为 `0` 的集合是空集，不是共尾子集。
    by_contra hγ
    have hγ0 : γ = 0 := Order.lt_one_iff.1 (not_le.1 hγ)
    obtain ⟨ξ, hξ, -⟩ := hX b
    obtain ⟨o, ho⟩ := e.symm ⟨ξ, hξ⟩
    rw [hγ0] at ho
    exact not_lt_zero (Set.mem_Iio.1 ho)

end AC.Ch19.Exercises
