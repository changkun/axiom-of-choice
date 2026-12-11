import Mathlib.CategoryTheory.Subobject.Classifier.Defs
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
import Mathlib.Order.Disjoint
import AC.Ch32.Basic

/-!
# 初等 topos，布尔 topos，内部选择公理（定义 32.8 至 32.11，定理 32.4）

* 指数对象（定义 32.8）：`IsExponential ev`。积是 Mathlib 的 `E ⨯ A`，`prod.map g (𝟙 A)` 是
  "第一个分量用 `g` 作用、第二个分量不变"的态射。
* 初等 topos（定义 32.9）：`IsTopos C`。终对象、纤维积和子对象分类子是 Mathlib 的
  `HasTerminal`、`HasPullbacks` 和 `HasSubobjectClassifier`；积由终对象和纤维积得到
  （Mathlib 的 `hasBinaryProducts_of_hasTerminal_and_pullbacks`），与正文相同。
* 补与布尔 topos（定义 32.10）：`IsComplementOf`、`IsBoolean`，子对象是 Mathlib 的 `Subobject X`。
  交和并只用子对象的包含关系写出，`isComplementOf_iff_isCompl` 说在有界格中这就是 Mathlib 的 `IsCompl`。
* 内部选择公理（定义 32.11）：`InternalChoice C`。外部选择公理是 `AC.Ch32.ExternalChoice`。
* 定理 32.4：`ToposChoiceBoolean`，只有陈述。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch32

open CategoryTheory Limits

universe u v w

section Order

variable {P : Type w}

/-- 定义 32.10（补）：在有最大元 `⊤` 的偏序集中，`b` 是 `a` 的补：`a` 与 `b` 的公共下界都是最小元，
即交是最小元；`a` 与 `b` 的公共上界都是 `⊤`，即并是 `⊤`。 -/
def IsComplementOf [PartialOrder P] [OrderTop P] (a b : P) : Prop :=
  (∀ d, d ≤ a → d ≤ b → ∀ e, d ≤ e) ∧ (∀ d, a ≤ d → b ≤ d → d = ⊤)

/-- 定义 32.10：在有界格中，`IsComplementOf a b` 就是 Mathlib 的 `IsCompl a b`
（交为 `⊥`，并为 `⊤`）。 -/
theorem isComplementOf_iff_isCompl [Lattice P] [BoundedOrder P] (a b : P) :
    IsComplementOf a b ↔ IsCompl a b := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun d hda hdb => h₁ d hda hdb ⊥, fun d had hbd => (h₂ d had hbd).ge⟩
  · intro h
    refine ⟨fun d hda hdb e => (h.disjoint hda hdb).trans bot_le, fun d had hbd => ?_⟩
    exact top_le_iff.1 (h.codisjoint had hbd)

end Order

variable {C : Type u} [Category.{v} C]

/-- 定义 32.8（指数对象）：`E` 与 `ev : E ⨯ A ⟶ Y` 是 `Y` 与 `A` 的指数对象：对每个
`f : Z ⨯ A ⟶ Y`，恰有一个 `g : Z ⟶ E`，使 `f` 等于 `prod.map g (𝟙 A)` 与 `ev` 的复合。 -/
def IsExponential [HasBinaryProducts C] {Y A E : C} (ev : E ⨯ A ⟶ Y) : Prop :=
  ∀ (Z : C) (f : Z ⨯ A ⟶ Y), ∃! g : Z ⟶ E, prod.map g (𝟙 A) ≫ ev = f

/-- 定义 32.9（初等 topos）：有终对象，有纤维积，任意两个对象有指数对象，并且有子对象分类子。 -/
def IsTopos (C : Type u) [Category.{v} C] : Prop :=
  ∃ (_ : HasTerminal C) (_ : HasPullbacks C),
    (haveI := hasBinaryProducts_of_hasTerminal_and_pullbacks C
      ∀ Y A : C, ∃ (E : C) (ev : E ⨯ A ⟶ Y), IsExponential ev) ∧ HasSubobjectClassifier C

/-- 定义 32.10（布尔 topos）：每个对象的每个子对象都有补。 -/
def IsBoolean (C : Type u) [Category.{v} C] : Prop :=
  ∀ (X : C) (A : Subobject X), ∃ B : Subobject X, IsComplementOf A B

/-- 定义 32.11（内部选择公理）：对每个满态射 `q : Y ⟶ X` 和每个对象 `A`，`q^A` 是满态射。
`Y^A`、`X^A` 是任意的指数对象 `(EY, evY)`、`(EX, evX)`，`q^A` 是与 `q ∘ ev` 对应的那个态射，
即满足 `prod.map qA (𝟙 A) ≫ evX = evY ≫ q` 的 `qA`。 -/
def InternalChoice (C : Type u) [Category.{v} C] [HasBinaryProducts C] : Prop :=
  ∀ ⦃X Y : C⦄ (q : Y ⟶ X), Epi q → ∀ (A EY EX : C) (evY : EY ⨯ A ⟶ Y) (evX : EX ⨯ A ⟶ X),
    IsExponential evY → IsExponential evX →
      ∀ qA : EY ⟶ EX, prod.map qA (𝟙 A) ≫ evX = evY ≫ q → Epi qA

/-- 定理 32.4 的命题：每个满足外部选择公理的 topos 都是布尔 topos。 -/
def ToposChoiceBoolean : Prop :=
  ∀ (C : Type u) [Category.{v} C], IsTopos C → ExternalChoice C → IsBoolean C

/-- 定义 32.11：`q^A` 是否为满态射不依赖于指数对象的取法。设 `(EY', evY')`、`(EX', evX')` 是另一组
指数对象，`qA'` 是相应的态射。若 `qA'` 是满态射，则 `qA` 也是。 -/
theorem epi_of_isExponential [HasBinaryProducts C] {X Y A EY EX EY' EX' : C} (q : Y ⟶ X)
    {evY : EY ⨯ A ⟶ Y} {evX : EX ⨯ A ⟶ X} {evY' : EY' ⨯ A ⟶ Y} {evX' : EX' ⨯ A ⟶ X}
    (hY : IsExponential evY) (hX : IsExponential evX) (hX' : IsExponential evX')
    {qA : EY ⟶ EX} (hqA : prod.map qA (𝟙 A) ≫ evX = evY ≫ q)
    {qA' : EY' ⟶ EX'} (hqA' : prod.map qA' (𝟙 A) ≫ evX' = evY' ≫ q) [Epi qA'] : Epi qA := by
  have hmap : ∀ {P Q R : C} (f : P ⟶ Q) (g : Q ⟶ R),
      prod.map (f ≫ g) (𝟙 A) = prod.map f (𝟙 A) ≫ prod.map g (𝟙 A) := fun f g => by
    rw [prod.map_map, Category.comp_id]
  -- `u : EY' ⟶ EY` 与 `evY'` 对应，`w : EX ⟶ EX'` 与 `evX` 对应，`w' : EX' ⟶ EX` 与 `evX'` 对应。
  obtain ⟨u, hu, -⟩ := hY EY' evY'
  obtain ⟨w, hw, -⟩ := hX' EX evX
  obtain ⟨w', hw', -⟩ := hX EX' evX'
  -- `w ≫ w' = 𝟙`：两边都与 `evX` 对应。
  have hww' : w ≫ w' = 𝟙 EX := by
    refine (hX EX evX).unique ?_ ?_
    · rw [hmap, Category.assoc, hw', hw]
    · rw [prod.map_id_id, Category.id_comp]
  -- `u ≫ qA ≫ w = qA'`：两边都与 `evY' ≫ q` 对应。
  have hcomp : u ≫ qA ≫ w = qA' := by
    refine (hX' EY' (evY' ≫ q)).unique ?_ hqA'
    rw [hmap, hmap, Category.assoc, Category.assoc, hw, hqA, ← Category.assoc, hu]
  -- `qA' = u ≫ (qA ≫ w)` 是满态射，所以 `qA ≫ w` 是满态射；`w` 有左逆 `w'`，所以 `qA` 是满态射。
  have : Epi (u ≫ qA ≫ w) := hcomp ▸ inferInstance
  have hepi : Epi (qA ≫ w) := epi_of_epi u (qA ≫ w)
  refine ⟨fun a b hab => ?_⟩
  have h1 : (qA ≫ w) ≫ w' ≫ a = (qA ≫ w) ≫ w' ≫ b := by
    simp only [Category.assoc, reassoc_of% hww', hab]
  have h2 := (cancel_epi (qA ≫ w)).1 h1
  have h3 := congrArg (w ≫ ·) h2
  simpa only [reassoc_of% hww'] using h3

end AC.Ch32
