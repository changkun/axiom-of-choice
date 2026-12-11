import Mathlib.CategoryTheory.NatIso
import AC.Defs

/-!
# 第 32 章的共同定义

* `ExternalChoice C`：范畴 `C` 的每个满态射都有右逆，即定义 32.11 的外部选择公理。
  32.1 节说的"范畴满足选择公理"就是它。
* `HasQuasiInverse F`：函子 `F` 有拟逆（定义 32.4）。
* 定理 6.3 和定理 1.3 的正方向在库 `AC` 中的写法，函数是 Lean 的函数。本章的定理 32.1、32.3、
  32.5 和它们的反方向由这里的三个引理接到选择公理上。定理 6.3 的严格检查在 `ACStrict.Surjection`
  中，那里函数写成图像。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch32

open CategoryTheory

universe u v u₁ u₂ v₁ v₂

/-- 定义 32.11（外部选择公理）：范畴 `C` 的每个满态射 `q : Y ⟶ X` 都有右逆 `s`，即 `s ≫ q = 𝟙 X`。 -/
def ExternalChoice (C : Type u) [Category.{v} C] : Prop :=
  ∀ ⦃X Y : C⦄ (q : Y ⟶ X), Epi q → ∃ s : X ⟶ Y, s ≫ q = 𝟙 X

/-- 定义 32.4（拟逆）：有函子 `G`、从 `𝟭 C` 到 `F ⋙ G` 的自然同构 `η` 和从 `G ⋙ F` 到 `𝟭 D`
的自然同构 `ε`。 -/
def HasQuasiInverse {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : Prop :=
  ∃ G : D ⥤ C, Nonempty (𝟭 C ≅ F ⋙ G) ∧ Nonempty (G ⋙ F ≅ 𝟭 D)

/-- 定理 6.3 在库 `AC` 中的写法：设选择公理成立，则每个满射 `q` 有右逆 `s`。
`s x` 取自原像 `q ⁻¹' {x}`，与定理 6.3 的证明相同。 -/
theorem exists_rightInverse_of_ac (hAC : AxiomOfChoice.{u}) {X Y : Type u} (q : Y → X)
    (hq : Function.Surjective q) : ∃ s : X → Y, ∀ x, q (s x) = x :=
  hAC (fun x => q ⁻¹' {x}) hq

/-- 定理 6.3 反方向在库 `AC` 中的写法：若每个满射都有右逆，则选择公理成立。
满射取有序对 `(i, x)`（`x ∈ S i`）到 `i` 的投影，与定理 6.3 的证明相同。 -/
theorem ac_of_exists_rightInverse
    (h : ∀ {X Y : Type u} (q : Y → X), Function.Surjective q → ∃ s : X → Y, ∀ x, q (s x) = x) :
    AxiomOfChoice.{u} := by
  intro I α S hS
  obtain ⟨s, hs⟩ := h (fun p : {p : I × α // p.2 ∈ S p.1} => p.1.1)
    (fun i => match hS i with | ⟨x, hx⟩ => ⟨⟨(i, x), hx⟩, rfl⟩)
  refine ⟨fun i => (s i).1.2, fun i => ?_⟩
  have hi : (s i).1.1 = i := hs i
  have hmem := (s i).2
  rw [hi] at hmem
  exact hmem

/-- 定理 1.3 在库 `AC` 中的写法：设选择公理成立，`β i` 都非空，则有 `f` 使每个 `f i` 属于 `β i`。
各个 `β i` 的元素配上指标放进同一个类型 `Σ i, β i`，对其中第一个分量为 `i` 的元素组成的子集族
用选择公理。 -/
theorem exists_pi_of_ac (hAC : AxiomOfChoice.{u}) {I : Type u} (β : I → Type u)
    (h : ∀ i, Nonempty (β i)) : Nonempty (∀ i, β i) := by
  obtain ⟨f, hf⟩ := hAC (fun i => {p : Σ i, β i | p.1 = i})
    (fun i => match h i with | ⟨b⟩ => ⟨⟨i, b⟩, rfl⟩)
  exact ⟨fun i => (hf i : (f i).1 = i) ▸ (f i).2⟩

end AC.Ch32
