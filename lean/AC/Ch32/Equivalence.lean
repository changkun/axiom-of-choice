import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Discrete.Basic
import AC.Ch32.Basic

/-!
# 范畴等价的两种定义（定理 32.2，定理 32.3）

`F ⋙ G` 是先 `F` 后 `G` 的复合函子，即正文的 `G ∘ F`。完全、忠实、本质满是 Mathlib 的
`F.Full`、`F.Faithful`、`F.EssSurj`，它们就是定义 32.4 的三个条件。小范畴写成对象在 `Type u` 中、
态射也在 `Type u` 中的范畴（Mathlib 的 `SmallCategory`），与 `AxiomOfChoice.{u}` 在同一层。

* 定理 32.2：由拟逆得到 Mathlib 的 `Functor.IsEquivalence`（`Functor.IsEquivalence.mk'`），
  它的三个字段就是完全、忠实、本质满。
* 定理 32.3：照正文，用选择公理对 `D` 的每个对象 `B` 取 `G(B)` 和同构 `ε_B`，
  其余由 `F` 完全而且忠实唯一确定（`invOfChoice`）。不用 Mathlib 的 `Functor.inv`。
* 定理 32.3 反方向：照正文，由满射 `g` 构造两个小范畴和一个函子，拟逆在对象上的部分是 `g` 的右逆。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch32

open CategoryTheory

universe u u₁ u₂ v₁ v₂

section Construction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D)

/-- 定理 32.2：设函子 `F` 有拟逆，则 `F` 是完全函子和忠实函子，并且是本质满的。
由 Mathlib 的 `Functor.IsEquivalence.mk'` 得到 `F.IsEquivalence`，它的三个字段就是这三个条件。 -/
theorem full_faithful_essSurj_of_hasQuasiInverse (h : HasQuasiInverse F) :
    F.Full ∧ F.Faithful ∧ F.EssSurj := by
  obtain ⟨G, ⟨η⟩, ⟨ε⟩⟩ := h
  have : F.IsEquivalence := Functor.IsEquivalence.mk' G η ε
  exact ⟨inferInstance, inferInstance, inferInstance⟩

variable [F.Full] [F.Faithful]

/-- 定理 32.3 的构造：给定 `D` 的每个对象 `B` 的 `obj B` 和同构 `ε B : F(obj B) ≅ B`，
态射 `h : B ⟶ B'` 的像是 `ε_B ≫ h ≫ ε_{B'}⁻¹` 在 `F` 下的唯一原像（`F.preimage`）。 -/
noncomputable def invOfChoice (obj : D → C) (ε : ∀ B, F.obj (obj B) ≅ B) : D ⥤ C where
  obj := obj
  map {B B'} h := F.preimage ((ε B).hom ≫ h ≫ (ε B').inv)
  map_id B := F.map_injective (by simp)
  map_comp h h' := F.map_injective (by simp)

/-- 定理 32.3 的构造：`ε` 是从 `G ⋙ F` 到 `𝟭 D` 的自然同构。 -/
noncomputable def invOfChoiceCounit (obj : D → C) (ε : ∀ B, F.obj (obj B) ≅ B) :
    invOfChoice F obj ε ⋙ F ≅ 𝟭 D :=
  NatIso.ofComponents ε (fun h => by simp [invOfChoice])

/-- 定理 32.3 的构造：`η_A` 是满足 `F(η_A) = ε_{F(A)}⁻¹` 的唯一同构，`η` 是从 `𝟭 C` 到 `F ⋙ G`
的自然同构。 -/
noncomputable def invOfChoiceUnit (obj : D → C) (ε : ∀ B, F.obj (obj B) ≅ B) :
    𝟭 C ≅ F ⋙ invOfChoice F obj ε :=
  NatIso.ofComponents (fun A => F.preimageIso (ε (F.obj A)).symm)
    (fun f => F.map_injective (by simp [invOfChoice]))

/-- 定理 32.3 的构造：给定每个对象的 `obj B` 和同构 `ε B`，`invOfChoice` 是 `F` 的拟逆。 -/
theorem hasQuasiInverse_of_choice (obj : D → C) (ε : ∀ B, F.obj (obj B) ≅ B) :
    HasQuasiInverse F :=
  ⟨invOfChoice F obj ε, ⟨invOfChoiceUnit F obj ε⟩, ⟨invOfChoiceCounit F obj ε⟩⟩

end Construction

/-- 定理 32.3 的命题：对第 `u` 层的一切小范畴 `C`、`D`，完全、忠实、本质满的函子都有拟逆。 -/
def SmallQuasiInverse : Prop :=
  ∀ (C D : Type u) [SmallCategory C] [SmallCategory D] (F : C ⥤ D),
    F.Full → F.Faithful → F.EssSurj → HasQuasiInverse F

/-- 定理 32.3：设选择公理成立，则小范畴之间完全、忠实、本质满的函子有拟逆。
对 `D` 的每个对象 `B`，`S_B` 是有序对 `(A, φ)`（`φ : F(A) ≅ B`）组成的类型；`F` 本质满，所以它非空。
由选择公理取 `(G(B), ε_B) ∈ S_B`，这是证明中唯一的一次选取。 -/
theorem smallQuasiInverse_of_ac (hAC : AxiomOfChoice.{u}) : SmallQuasiInverse.{u} := by
  intro C D _ _ F _ _ hF
  obtain ⟨e⟩ := exists_pi_of_ac hAC (fun B : D => Σ A : C, (F.obj A ≅ B))
    (fun B => match hF.mem_essImage B with | ⟨A, ⟨φ⟩⟩ => ⟨⟨A, φ⟩⟩)
  exact hasQuasiInverse_of_choice F (fun B => (e B).1) (fun B => (e B).2)

/-- 定理 32.3 反方向中的范畴 `C`：对象是 `X` 的元素，`g x = g x'` 时从 `x` 到 `x'` 恰有一个态射，
否则没有。 -/
structure FiberCat {X Y : Type u} (g : X → Y) : Type u where
  /-- 对象对应的 `X` 的元素。 -/
  pt : X

/-- 定理 32.3 反方向：`FiberCat g` 是小范畴，态射是命题 `g x = g x'` 的证明，复合由等式的传递性给出。 -/
instance {X Y : Type u} (g : X → Y) : SmallCategory (FiberCat g) where
  Hom x x' := ULift.{u} (PLift (g x.pt = g x'.pt))
  id _ := ⟨⟨rfl⟩⟩
  comp f f' := ⟨⟨f.down.down.trans f'.down.down⟩⟩

/-- 定理 32.3 反方向中的函子 `F`：把 `x` 送到 `D = Discrete Y` 的对象 `g x`，把每个态射送到恒等态射。 -/
def fiberFunctor {X Y : Type u} (g : X → Y) : FiberCat g ⥤ Discrete Y where
  obj x := ⟨g x.pt⟩
  map f := Discrete.eqToHom f.down.down

/-- 定理 32.3 反方向：设定理 32.3 的结论对第 `u` 层的一切小范畴成立，则选择公理成立。
对满射 `g`，`fiberFunctor g` 完全、忠实、本质满；它的拟逆 `G` 在对象上的部分是 `g` 的右逆，
由定理 6.3 的反方向，选择公理成立。 -/
theorem ac_of_smallQuasiInverse (h : SmallQuasiInverse.{u}) : AxiomOfChoice.{u} := by
  refine ac_of_exists_rightInverse (fun {Y X} g hg => ?_)
  -- `C` 中任意两个对象之间至多一个态射，所以 `F` 忠实。
  have hfaith : (fiberFunctor g).Faithful :=
    ⟨fun {_ _} a b _ => by rcases a with ⟨⟨_⟩⟩; rcases b with ⟨⟨_⟩⟩; rfl⟩
  -- `D` 中有从 `g x` 到 `g x'` 的态射时 `g x = g x'`，`C` 中就有从 `x` 到 `x'` 的态射，所以 `F` 完全。
  have hfull : (fiberFunctor g).Full :=
    ⟨fun {_ _} f => ⟨⟨⟨Discrete.eq_of_hom f⟩⟩, Subsingleton.elim _ _⟩⟩
  -- `g` 是满射，`D` 中同构的对象相等，所以 `F` 本质满。
  have hess : (fiberFunctor g).EssSurj :=
    ⟨fun y => match hg y.as with | ⟨x, hx⟩ => ⟨⟨x⟩, ⟨Discrete.eqToIso hx⟩⟩⟩
  obtain ⟨G, _, ⟨ε⟩⟩ := h (FiberCat g) (Discrete Y) (fiberFunctor g) hfull hfaith hess
  -- `ε_y : F(G(y)) ⟶ y` 是 `D` 中的态射，所以 `g (G y) = y`。
  exact ⟨fun y => (G.obj ⟨y⟩).pt, fun y => Discrete.eq_of_hom (ε.hom.app ⟨y⟩)⟩

end AC.Ch32
