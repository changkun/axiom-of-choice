import AC.Ch34.Formulas

/-!
# Specker 定理与全集的无穷性（定理 34.4、推论 34.2，只有陈述）

定理 34.4 的两句和推论 34.2 写成"`NF` 证明某个句子"，是值为命题的定义，没有证明。

* 第一句：`V` 上没有良序。`wellOrdersUnivF` 照第 0.3 节写出"`R` 是全集上的良序"：`R` 的元素都是
  有序对，`R` 自反、反对称、传递，任意两个元素可比较，每个非空集合有最小元。每个集合都是全集的
  子集，所以"每个非空子集"就是"每个非空集合"。
* 第二句：截面形式的选择公理不成立。Foundation 的 `Axiom.choice` 正是定理 1.4 的形式：元素是两两
  不相交的非空集合的集合有截面，`C` 与每个元素恰有一个公共元素。
* 推论 34.2：全集不属于任何 Frege 自然数。`0 = {∅}`，`n` 的后继是 `{A ∪ {x} : A ∈ n, x ∉ A}`，
  Frege 自然数是属于每个含 `0` 并且对后继封闭的集合的对象（34.4 节）。

`models_*_iff` 说明这些句子在任意结构中说的就是这些事。它们是 `NF` 中的选择公理，与本书在
`AC.Defs` 中写的 Lean 的选择公理是两回事。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch34

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open AC.Ch30 (IsPair IsOrdPair Value)

universe u

/-! ### 结构中的说法 -/

section Structure

variable {V : Type u} (mem : V → V → Prop)

/-- 定理 34.4：`R` 是全集上的良序（第 0.3 节的定义）。 -/
def IsWellOrderOfUniv (R : V) : Prop :=
  (∀ q, mem q R → ∃ x y, IsOrdPair mem x y q) ∧ (∀ x, Value mem R x x) ∧
    (∀ x y, Value mem R x y → Value mem R y x → x = y) ∧
    (∀ x y z, Value mem R x y → Value mem R y z → Value mem R x z) ∧
    (∀ x y, Value mem R x y ∨ Value mem R y x) ∧
    ∀ S, (∃ x, mem x S) → ∃ a, mem a S ∧ ∀ x, mem x S → Value mem R a x

/-- 推论 34.2：`z = 0 = {∅}`，`z` 的元素恰好是没有元素的集合。 -/
def IsFregeZero (z : V) : Prop := ∀ A, mem A z ↔ ∀ w, ¬mem w A

/-- 推论 34.2：`s` 是 `n` 的后继 `{A ∪ {x} : A ∈ n, x ∉ A}`。 -/
def IsFregeSucc (s n : V) : Prop :=
  ∀ B, mem B s ↔ ∃ A, mem A n ∧ ∃ x, ¬mem x A ∧ ∀ w, mem w B ↔ mem w A ∨ w = x

/-- 推论 34.2：`n` 是 Frege 自然数，它属于每个含 `0` 并且对后继封闭的集合。 -/
def IsFregeNat (n : V) : Prop :=
  ∀ I, ((∃ z, mem z I ∧ IsFregeZero mem z) ∧
    ∀ m, mem m I → ∃ s, mem s I ∧ IsFregeSucc mem s m) → mem n I

end Structure

/-! ### 公式 -/

/-- 定理 34.4：`R` 是全集上的良序，写成公式。 -/
def wellOrdersUnivF : SetTheorySemisentence 1 :=
  “R. (∀ q, q ∈ R → ∃ x y, !isOrdPairF q x y) ∧ (∀ x, !valueF R x x) ∧
    (∀ x y, !valueF R x y → !valueF R y x → x = y) ∧
    (∀ x y z, !valueF R x y → !valueF R y z → !valueF R x z) ∧
    (∀ x y, !valueF R x y ∨ !valueF R y x) ∧
    ∀ S, (∃ x, x ∈ S) → ∃ a, a ∈ S ∧ ∀ x, x ∈ S → !valueF R a x”

/-- 推论 34.2：`z = 0`，写成公式。 -/
def isFregeZeroF : SetTheorySemisentence 1 := “z. ∀ A, A ∈ z ↔ ∀ w, w ∉ A”

/-- 推论 34.2：`s` 是 `n` 的后继，写成公式。 -/
def isFregeSuccF : SetTheorySemisentence 2 :=
  “s n. ∀ B, B ∈ s ↔ ∃ A, A ∈ n ∧ ∃ x, x ∉ A ∧ ∀ w, w ∈ B ↔ w ∈ A ∨ w = x”

/-- 推论 34.2：`n` 是 Frege 自然数，写成公式。 -/
def isFregeNatF : SetTheorySemisentence 1 :=
  “n. ∀ I, ((∃ z, z ∈ I ∧ !isFregeZeroF z) ∧ ∀ m, m ∈ I → ∃ s, s ∈ I ∧ !isFregeSuccF s m) →
    n ∈ I”

/-! ### 陈述 -/

/-- 定理 34.4 第一句：`NF` 证明全集上没有良序。只有陈述，没有证明。 -/
def SpeckerNoWellOrder : Prop := NF ⊢ (“¬∃ R, !wellOrdersUnivF R” : SetTheorySentence)

/-- 定理 34.4 第二句：`NF` 证明截面形式的选择公理（定理 1.4）不成立。只有陈述，没有证明。 -/
def SpeckerNotChoice : Prop := NF ⊢ ∼Axiom.choice

/-- 推论 34.2：`NF` 证明全集存在，并且不属于任何 Frege 自然数。只有陈述，没有证明。 -/
def UniverseInfinite : Prop :=
  NF ⊢ (“∃ v, (∀ x, x ∈ v) ∧ ∀ n, !isFregeNatF n → v ∉ n” : SetTheorySentence)

/-! ### 句子的读法 -/

section eval

variable {V : Type*} [SetStructure V]

/-- 定理 34.4：`wellOrdersUnivF` 说的是 `IsWellOrderOfUniv`。 -/
@[simp] lemma eval_wellOrdersUnivF (R : V) :
    Semiformula.Evalb ![R] wellOrdersUnivF ↔ IsWellOrderOfUniv (· ∈ ·) R := by
  simp [wellOrdersUnivF, IsWellOrderOfUniv]

/-- 推论 34.2：`isFregeZeroF` 说的是 `IsFregeZero`。 -/
@[simp] lemma eval_isFregeZeroF (z : V) :
    Semiformula.Evalb ![z] isFregeZeroF ↔ IsFregeZero (· ∈ ·) z := by
  simp [isFregeZeroF, IsFregeZero]

/-- 推论 34.2：`isFregeSuccF` 说的是 `IsFregeSucc`。 -/
@[simp] lemma eval_isFregeSuccF (s n : V) :
    Semiformula.Evalb ![s, n] isFregeSuccF ↔ IsFregeSucc (· ∈ ·) s n := by
  simp [isFregeSuccF, IsFregeSucc]

/-- 推论 34.2：`isFregeNatF` 说的是 `IsFregeNat`。 -/
@[simp] lemma eval_isFregeNatF (n : V) :
    Semiformula.Evalb ![n] isFregeNatF ↔ IsFregeNat (· ∈ ·) n := by
  simp [isFregeNatF, IsFregeNat]

variable [Nonempty V]

/-- 定理 34.4 第一句的句子：在任意结构中，它说没有 `R` 是全集上的良序。 -/
lemma models_noWellOrder_iff :
    V↓[ℒₛₑₜ] ⊧ (“¬∃ R, !wellOrdersUnivF R” : SetTheorySentence) ↔
      ¬∃ R : V, IsWellOrderOfUniv (· ∈ ·) R := by
  simp [models_iff]

/-- 定理 34.4 第二句的句子：在任意结构中，它说有一个集合 `𝓧`，它的元素都非空、两两不相交，
并且没有截面。 -/
lemma models_not_choice_iff :
    V↓[ℒₛₑₜ] ⊧ ∼Axiom.choice ↔
      ∃ 𝓧 : V, (∀ X, X ∈ 𝓧 → ∃ y, y ∈ X) ∧
        (∀ X, X ∈ 𝓧 → ∀ Y, Y ∈ 𝓧 → (∃ z, z ∈ X ∧ z ∈ Y) → X = Y) ∧
        ¬∃ C : V, ∀ X, X ∈ 𝓧 → ∃! x : V, x ∈ C ∧ x ∈ X := by
  simp [models_iff, Axiom.choice, isNonempty_def]

/-- 推论 34.2 的句子：在任意结构中，它说全集 `v` 存在，并且不属于任何 Frege 自然数。 -/
lemma models_universeInfinite_iff :
    V↓[ℒₛₑₜ] ⊧ (“∃ v, (∀ x, x ∈ v) ∧ ∀ n, !isFregeNatF n → v ∉ n” : SetTheorySentence) ↔
      ∃ v : V, (∀ x : V, x ∈ v) ∧ ∀ n : V, IsFregeNat (· ∈ ·) n → v ∉ n := by
  simp [models_iff]

end eval

end AC.Ch34
