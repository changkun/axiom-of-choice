import AC.Ch03

/-!
# 第 43 章的 Lean 题（习题 43.8）的解答

习题 43.4 的前一半对句子 `∀x ∃y R(x,y)` 的写法：论域 `M` 可以良序化（第 3 章的 `AC.Ch03.WellOrderable`）时，
满足 `∀x ∃y R(x,y)` 的关系 `R` 有 Skolem 函数，`F(x)` 是满足 `R(x,y)` 的 `y` 中最小的一个。
Mathlib 的 `WellFounded.min` 用 `Classical.choose` 取出这个极小元；正文中它由良序唯一确定，不作选取。
-/

namespace AC.Ch43.Exercises

universe u

/-- 习题 43.8：论域可以良序化时，`∀x ∃y R(x,y)` 推出 `R` 有 Skolem 函数 `F`，`F(x)` 是 `{y | R(x,y)}` 在
良序下的最小元。 -/
theorem skolem_of_wellOrderable {M : Type u} (hM : AC.Ch03.WellOrderable M) (R : M → M → Prop)
    (h : ∀ x, ∃ y, R x y) : ∃ F : M → M, ∀ x, R x (F x) := by
  obtain ⟨r, hr⟩ := hM
  exact ⟨fun x => hr.wf.min {y | R x y} (h x), fun x => hr.wf.min_mem {y | R x y} (h x)⟩

end AC.Ch43.Exercises
