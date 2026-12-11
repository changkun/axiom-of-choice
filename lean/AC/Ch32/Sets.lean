import Mathlib.CategoryTheory.Types.Basic
import AC.Ch32.Basic

/-!
# 集合范畴中的满态射（命题 32.1，定理 32.1）

正文的集合范畴 `Set` 在 Mathlib 中是 `Type u`：对象是第 `u` 层的类型，从 `X` 到 `Y` 的态射是
从 `X` 到 `Y` 的函数（Mathlib 把函数包在一个只有一个字段的结构里，`TypeCat.ofHom` 把函数变成态射，
态射作用于元素时就是这个函数）。`f ≫ g` 是先 `f` 后 `g` 的复合，即正文的 `g ∘ f`。

* 命题 32.1：引用 Mathlib 的 `CategoryTheory.epi_iff_surjective` 和
  `CategoryTheory.mono_iff_injective`。
* 定理 32.1：选择公理推出 `Type u` 的每个满态射都有右逆，反过来也成立，两个方向照正文
  经过命题 32.1 和定理 6.3。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch32

open CategoryTheory

universe u

/-- 命题 32.1（满态射）：在集合范畴中，函数 `q` 是满态射当且仅当它是满射。
引用 Mathlib 的 `CategoryTheory.epi_iff_surjective`。 -/
theorem epi_iff_surjective {X Y : Type u} (q : Y ⟶ X) : Epi q ↔ Function.Surjective q :=
  CategoryTheory.epi_iff_surjective q

/-- 命题 32.1（单态射）：在集合范畴中，函数 `m` 是单态射当且仅当它是单射。
引用 Mathlib 的 `CategoryTheory.mono_iff_injective`。 -/
theorem mono_iff_injective {A X : Type u} (m : A ⟶ X) : Mono m ↔ Function.Injective m :=
  CategoryTheory.mono_iff_injective m

/-- 定理 32.1：设选择公理成立，则集合范畴的每个满态射都有右逆。由命题 32.1，`q` 是满射；
由定理 6.3，它有右逆。 -/
theorem externalChoice_of_ac (hAC : AxiomOfChoice.{u}) : ExternalChoice (Type u) := by
  intro X Y q hq
  obtain ⟨s, hs⟩ := exists_rightInverse_of_ac hAC q ((epi_iff_surjective q).1 hq)
  exact ⟨TypeCat.ofHom s, by ext x; exact hs x⟩

/-- 定理 32.1 反方向：设集合范畴的每个满态射都有右逆，则选择公理成立。由命题 32.1，满射是满态射，
于是有右逆；由定理 6.3 的反方向，选择公理成立。 -/
theorem ac_of_externalChoice (h : ExternalChoice (Type u)) : AxiomOfChoice.{u} := by
  refine ac_of_exists_rightInverse (fun {X Y} q hq => ?_)
  obtain ⟨s, hs⟩ := h (TypeCat.ofHom q) ((epi_iff_surjective _).2 hq)
  exact ⟨s, fun x => ConcreteCategory.congr_hom hs x⟩

end AC.Ch32
