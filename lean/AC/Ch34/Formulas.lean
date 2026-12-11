import AC.Ch34.Functions

/-!
# 34.3 节和 34.4 节的句子所用的公式

定理 34.3、推论 34.1、定理 34.4 和推论 34.2 写成 `NF ⊢ σ` 时，句子 `σ` 要说到 `{a, b}`、有序对、
函数和等势。这里把它们写成集合论语言的公式，`eval_isPairF` 等说明它们在任意结构中说的就是
`AC.Ch30.IsPair`、`AC.Ch34.Equinum` 等。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch34

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open AC.Ch30 (IsPair IsOrdPair Value IsFunctionOn)

/-- 34.3 节：`c = {a, b}`。 -/
def isPairF : SetTheorySemisentence 3 := “c a b. ∀ w, w ∈ c ↔ w = a ∨ w = b”

/-- 34.3 节：`p = (a, b) = {{a}, {a, b}}`。 -/
def isOrdPairF : SetTheorySemisentence 3 :=
  “p a b. ∃ s t, !isPairF s a a ∧ !isPairF t a b ∧ !isPairF p s t”

/-- 34.3 节：`(x, y) ∈ f`。 -/
def valueF : SetTheorySemisentence 3 := “f x y. ∃ q, !isOrdPairF q x y ∧ q ∈ f”

/-- 34.3 节：`f` 是从 `X` 到 `Y` 的函数。 -/
def isFunctionFromToF : SetTheorySemisentence 3 :=
  “f X Y. ((∀ q, q ∈ f → ∃ x y, x ∈ X ∧ !isOrdPairF q x y) ∧
    ∀ x, x ∈ X → ∃ y, !valueF f x y ∧ ∀ y', !valueF f x y' → y' = y) ∧
    ∀ x y, !valueF f x y → y ∈ Y”

/-- 34.3 节：`f` 是单射。 -/
def isInjectiveF : SetTheorySemisentence 1 :=
  “f. ∀ x x' y, !valueF f x y → !valueF f x' y → x = x'”

/-- 34.3 节：`f` 的值取遍 `Y`。 -/
def isSurjectiveOntoF : SetTheorySemisentence 2 := “f Y. ∀ y, y ∈ Y → ∃ x, !valueF f x y”

/-- 定义 0.5.1：`|X| ≤ |Y|`。 -/
def cardLeF : SetTheorySemisentence 2 := “X Y. ∃ f, !isFunctionFromToF f X Y ∧ !isInjectiveF f”

/-- 定义 0.5.1：`X ≈ Y`。 -/
def equinumF : SetTheorySemisentence 2 :=
  “X Y. ∃ f, !isFunctionFromToF f X Y ∧ !isInjectiveF f ∧ !isSurjectiveOntoF f Y”

/-- 定义 34.3 第 2 条：`c = 𝒫₁(A)`。 -/
def isSingletonsOfF : SetTheorySemisentence 2 :=
  “A c. ∀ y, y ∈ c ↔ ∃ a, a ∈ A ∧ !isPairF y a a”

/-- 定理 34.1 第 2 条：`c = 𝒫(A)`。 -/
def isPowerOfF : SetTheorySemisentence 2 := “A c. ∀ y, y ∈ c ↔ ∀ w, w ∈ y → w ∈ A”

section eval

variable {V : Type*} [SetStructure V]

/-- 34.3 节：`isPairF` 说的是 `IsPair`。 -/
@[simp] lemma eval_isPairF (c a b : V) :
    Semiformula.Evalb ![c, a, b] isPairF ↔ IsPair (· ∈ ·) a b c := by
  simp [isPairF, IsPair]

/-- 34.3 节：`isOrdPairF` 说的是 `IsOrdPair`。 -/
@[simp] lemma eval_isOrdPairF (p a b : V) :
    Semiformula.Evalb ![p, a, b] isOrdPairF ↔ IsOrdPair (· ∈ ·) a b p := by
  simp [isOrdPairF, IsOrdPair]

/-- 34.3 节：`valueF` 说的是 `Value`。 -/
@[simp] lemma eval_valueF (f x y : V) :
    Semiformula.Evalb ![f, x, y] valueF ↔ Value (· ∈ ·) f x y := by
  simp [valueF, Value]

/-- 34.3 节：`isFunctionFromToF` 说的是 `IsFunctionFromTo`。 -/
@[simp] lemma eval_isFunctionFromToF (f X Y : V) :
    Semiformula.Evalb ![f, X, Y] isFunctionFromToF ↔ IsFunctionFromTo (· ∈ ·) f X Y := by
  simp [isFunctionFromToF, IsFunctionFromTo, IsFunctionOn]

/-- 34.3 节：`isInjectiveF` 说的是 `IsInjective`。 -/
@[simp] lemma eval_isInjectiveF (f : V) :
    Semiformula.Evalb ![f] isInjectiveF ↔ IsInjective (· ∈ ·) f := by
  simp [isInjectiveF, IsInjective]

/-- 34.3 节：`isSurjectiveOntoF` 说的是 `IsSurjectiveOnto`。 -/
@[simp] lemma eval_isSurjectiveOntoF (f Y : V) :
    Semiformula.Evalb ![f, Y] isSurjectiveOntoF ↔ IsSurjectiveOnto (· ∈ ·) f Y := by
  simp [isSurjectiveOntoF, IsSurjectiveOnto]

/-- 定义 0.5.1：`cardLeF` 说的是 `CardLe`。 -/
@[simp] lemma eval_cardLeF (X Y : V) :
    Semiformula.Evalb ![X, Y] cardLeF ↔ CardLe (· ∈ ·) X Y := by
  simp [cardLeF, CardLe]

/-- 定义 0.5.1：`equinumF` 说的是 `Equinum`。 -/
@[simp] lemma eval_equinumF (X Y : V) :
    Semiformula.Evalb ![X, Y] equinumF ↔ Equinum (· ∈ ·) X Y := by
  simp [equinumF, Equinum]

/-- 定义 34.3 第 2 条：`isSingletonsOfF` 说的是 `IsSingletonsOf`。 -/
@[simp] lemma eval_isSingletonsOfF (A c : V) :
    Semiformula.Evalb ![A, c] isSingletonsOfF ↔ IsSingletonsOf (· ∈ ·) A c := by
  simp [isSingletonsOfF, IsSingletonsOf]

/-- 定理 34.1 第 2 条：`isPowerOfF` 说的是 `IsPowerOf`。 -/
@[simp] lemma eval_isPowerOfF (A c : V) :
    Semiformula.Evalb ![A, c] isPowerOfF ↔ IsPowerOf (· ∈ ·) A c := by
  simp [isPowerOfF, IsPowerOf]

end eval

end AC.Ch34
