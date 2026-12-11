import AC.Ch32.GSet

/-!
# 第 32 章的 Lean 题（习题 32.8）的解答

习题 32.2 最后一问的 Lean 形式：`G`-集合 `X` 到单元素集 `1` 的态射有右逆，当且仅当 `X` 有一个
在作用下不动的元素。证明仿照命题 32.2 第 3 条：右逆 `s` 的值 `s(0)` 不动，因为 `1` 中的作用平凡；
反过来，不动的元素 `x` 给出保持作用的常值函数。两个方向都没有选取。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch32.Exercises

open CategoryTheory

universe u

variable {G : Type u} [Group G]

/-- 习题 32.8（习题 32.2 最后一问）：`G`-集合 `X` 到单元素集的态射有右逆，当且仅当 `X` 有不动的元素。 -/
theorem toOne_split_iff (X : Action (Type u) G) :
    (∃ s : oneGSet ⟶ X, s ≫ toOne X = 𝟙 oneGSet) ↔ ∃ x : X.V, ∀ g : G, X.ρ g x = x := by
  constructor
  · rintro ⟨s, -⟩
    exact ⟨s.hom PUnit.unit, fun g => (hom_comm s g PUnit.unit).symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨gsetHom (fun _ => x) (fun g _ => (hx g).symm), isTerminalOne.hom_ext _ _⟩

end AC.Ch32.Exercises
