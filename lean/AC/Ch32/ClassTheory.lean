import Foundation.SecondOrder.LK.RestrictedComprehension
import Foundation.SecondOrder.Syntax.BinderNotation
import Foundation.FirstOrder.SetTheory.Z.Z

/-!
# 类理论中的大小限制公理（定理 32.6）

二阶逻辑、它的演算和限制概括的写法取自数理逻辑库 Foundation（`FFL.SecondOrder`），与第 28 章相同。
语言是集合论的语言 `ℒₛₑₜ`（属于关系和等号）。集合是一阶的对象，类是二阶的对象：
`Semiformula ℒₛₑₜ Ξ ξ N n` 中有 `N` 个约束的类变元和 `n` 个约束的集合变元，`x ∈ X` 是集合 `x`
属于类 `X`。类概括是演算中引入类存在量词的规则：Foundation 的 `TheoryRestrictedComprehension`
只许用满足 `Semiformula.IsSecondOrderQuantifierFree` 的公式定义的类作例证，即只对集合使用量词、
可以带类参数的公式，这正是 32.7 节的类概括。有序对是 Foundation 的 Kuratowski 有序对 `kpair.dfn`。

* 定理 32.6：`classTheoryT`、`LimitationOfSizeGlobalChoice`（只有陈述）。
* 定理 32.6 证明中的普通数学：`pullbackLT_isWellOrder`、`leastGraph_globalChoice`。
  它们不是定理 32.6 本身。

本文件建立在 Mathlib 和 Foundation 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以库 `AC` 中 Lean 一般不检查选择公理的使用；这里证明的定理把排中律写成假设 `em`，
公理报告是不依赖任何公理。
-/

namespace AC.Ch32

open FFL FFL.FirstOrder.SetTheory FFL.SecondOrder

/-! ### 定理 32.6 的陈述 -/

/-- 定理 32.6：二阶公式中两个集合之间的属于关系 `x ∈ y`。 -/
def setMem {N : ℕ} : SecondOrder.Semiformula ℒₛₑₜ Empty Empty N 2 :=
  FFL.FirstOrder.Semiformula.toSecondOrder Empty N
    (“x y. x ∈ y” : FFL.FirstOrder.SetTheorySemisentence 2)

/-- 定理 32.6：二阶公式中两个集合相等 `x = y`。 -/
def setEq {N : ℕ} : SecondOrder.Semiformula ℒₛₑₜ Empty Empty N 2 :=
  FFL.FirstOrder.Semiformula.toSecondOrder Empty N
    (“x y. x = y” : FFL.FirstOrder.SetTheorySemisentence 2)

/-- 定理 32.6：`p` 是有序对 `⟨x, y⟩ = {{x}, {x, y}}`（Foundation 的 `kpair.dfn`）。 -/
def isPair {N : ℕ} : SecondOrder.Semiformula ℒₛₑₜ Empty Empty N 3 :=
  FFL.FirstOrder.Semiformula.toSecondOrder Empty N kpair.dfn

/-- 定理 32.6：以类为参数的分离，即集合 `a` 与类 `X` 的交是集合。 -/
def classSeparation : SecondOrder.Sentence ℒₛₑₜ :=
  ⤫formula[ ; | ; | ∀² X, ∀ a, ∃ b, ∀ x, !setMem x b ↔ !setMem x a ∧ x ∈ X ]

/-- 定义 32.12：类 `F` 是 `V` 与类 `X` 之间的双射：`F` 的元素都是有序对 `⟨x, y⟩`，`y ∈ X`；
每个集合 `x` 都有 `y` 使 `⟨x, y⟩ ∈ F`；`X` 的每个元素 `y` 都有 `x` 使 `⟨x, y⟩ ∈ F`；
`⟨x, y⟩` 和 `⟨x', y'⟩` 属于 `F` 时，`x = x'` 当且仅当 `y = y'`。 -/
def classBijection : SecondOrder.Semisentence ℒₛₑₜ 2 0 :=
  ⤫formula[ F X ; | ; |
    (∀ p, p ∈ F → ∃ x y, !isPair p x y ∧ y ∈ X) ∧
    (∀ x, ∃ y p, !isPair p x y ∧ p ∈ F) ∧
    (∀ y, y ∈ X → ∃ x p, !isPair p x y ∧ p ∈ F) ∧
    (∀ x x' y y' p p', !isPair p x y → !isPair p' x' y' → p ∈ F → p' ∈ F →
      (!setEq x x' ↔ !setEq y y')) ]

/-- 定义 32.12（大小限制公理）：类 `X` 是真类，即没有集合 `a` 与它有相同的元素，当且仅当有类 `F`
是 `V` 与 `X` 之间的双射。 -/
def limitationOfSize : SecondOrder.Sentence ℒₛₑₜ :=
  ⤫formula[ ; | ; | ∀² X, (¬ ∃ a, ∀ x, x ∈ X ↔ !setMem x a) ↔ ∃² F, !classBijection [F X] ]

/-- 定理 32.6 中的类理论 `T`：`𝗕𝗦𝗧`（等号公理、外延公理、空集公理、配对公理、并集公理、幂集公理、
无穷公理、正则公理，即 ZF 去掉分离模式和替换模式），以类为参数的分离 `classSeparation`，以及大小
限制公理 `limitationOfSize`；类概括是限制概括的规则，例证是只对集合使用量词、可以带类参数的公式。
等号对类的属于关系的替换（`x = y`、`x ∈ X` 推出 `y ∈ X`）不必另加：取 `a = {x}`（配对公理），
由 `classSeparation` 得 `b = a ∩ X`，`x ∈ b`，由等号公理 `y ∈ b`，所以 `y ∈ X`。 -/
def classTheoryT : TheoryRestrictedComprehension ℒₛₑₜ where
  theory := (↑𝗕𝗦𝗧 : SecondOrder.Theory ℒₛₑₜ) ∪ {classSeparation, limitationOfSize}
  comprehension := Semiformula.IsSecondOrderQuantifierFree

/-- 定理 32.6 的结论：有类 `R` 是 `V` 上的良序，并且全局选择公理（定义 32.12）成立。
`R` 的元素都是有序对，`⟨x, y⟩ ∈ R` 读作 `x R y`；`R` 是严格线序（反自反、传递、任意两个集合可比较），
每个非空的类 `C` 有 `R` 最小的元素。`H` 是定义在全体非空集合上的函数：它的元素都是第一个分量非空的
有序对，对每个非空集合 `x` 恰有一个 `y` 使 `⟨x, y⟩ ∈ H`，并且 `y ∈ x`。 -/
def wellOrderGlobalChoice : SecondOrder.Sentence ℒₛₑₜ :=
  ⤫formula[ ; | ; |
    (∃² R,
      (∀ p, p ∈ R → ∃ x y, !isPair p x y) ∧
      (∀ x p, !isPair p x x → p ∉ R) ∧
      (∀ x y z p q r, !isPair p x y → !isPair q y z → !isPair r x z → p ∈ R → q ∈ R → r ∈ R) ∧
      (∀ x y, (∃ p, !isPair p x y ∧ p ∈ R) ∨ !setEq x y ∨ (∃ p, !isPair p y x ∧ p ∈ R)) ∧
      (∀² C, (∃ c, c ∈ C) → ∃ m, m ∈ C ∧ ∀ y p, y ∈ C → !isPair p y m → p ∉ R)) ∧
    (∃² H,
      (∀ p, p ∈ H → ∃ x y, !isPair p x y ∧ ∃ z, !setMem z x) ∧
      (∀ x, (∃ z, !setMem z x) → ∃ y p, !isPair p x y ∧ p ∈ H ∧ !setMem y x ∧
        ∀ y' p', !isPair p' x y' → p' ∈ H → !setEq y' y)) ]

/-- 定理 32.6：类理论 `T` 证明 `V` 上有良序，全局选择公理成立。 -/
def LimitationOfSizeGlobalChoice : Prop := classTheoryT ⊢ wellOrderGlobalChoice

/-! ### 定理 32.6 证明中的普通数学 -/

section Core

universe u v

variable {V : Type u} {O : Type v}

/-- 定理 32.6 的证明中的 `R`：`x R y` 当且仅当 `F(x) < F(y)`。 -/
def pullbackLT (lt : O → O → Prop) (F : V → O) (x y : V) : Prop := lt (F x) (F y)

/-- 定理 32.6 的证明中的 `H`：`H(x) = y` 当且仅当 `y ∈ x`，并且 `x` 中没有 `z` 使 `z R y`。 -/
def leastGraph (mem : V → V → Prop) (R : V → V → Prop) (x y : V) : Prop :=
  mem y x ∧ ∀ z, mem z x → ¬ R z y

/-- 定理 32.6 的证明中用到的事实：良基关系下，非空的类 `S` 有极小元。证明对 `S` 的一个元素作良基
归纳，用排中律判断它下面有没有 `S` 的元素。 -/
theorem exists_minimal_of_wf (em : ∀ p : Prop, p ∨ ¬p) {lt : O → O → Prop} (hwf : WellFounded lt)
    (S : O → Prop) (a : O) (ha : S a) : ∃ m, S m ∧ ∀ b, S b → ¬ lt b m := by
  induction a using hwf.induction with
  | _ a ih =>
    cases em (∃ b, S b ∧ lt b a) with
    | inl h => exact match h with | ⟨b, hb, hba⟩ => ih b hba hb
    | inr h => exact ⟨a, ha, fun b hb hba => h ⟨b, hb, hba⟩⟩

/-- 定理 32.6 证明中的普通数学（良序）：设 `lt` 是 `O` 上的良序（良基、传递、任意两个元素可比较），
`F : V → O` 是单射，则 `x R y :⇔ F(x) < F(y)` 是 `V` 上的严格线序，并且每个非空的类 `C` 有 `R`
最小的元素。照正文：取 `c ∈ C`，`α = F(c)`；若 `C` 中没有 `y` 使 `F(y) < α`，`c` 就是最小的；
否则 `{β < α : β = F(y), y ∈ C}` 有最小元 `β₀`，`F(y₀) = β₀` 的 `y₀` 是最小的。 -/
theorem pullbackLT_isWellOrder (em : ∀ p : Prop, p ∨ ¬p) {lt : O → O → Prop}
    (hwf : WellFounded lt) (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (htri : ∀ a b, lt a b ∨ a = b ∨ lt b a) {F : V → O} (hF : Function.Injective F) :
    (∀ x, ¬ pullbackLT lt F x x) ∧
    (∀ x y z, pullbackLT lt F x y → pullbackLT lt F y z → pullbackLT lt F x z) ∧
    (∀ x y, pullbackLT lt F x y ∨ x = y ∨ pullbackLT lt F y x) ∧
    (∀ C : V → Prop, (∃ c, C c) → ∃ m, C m ∧ ∀ y, C y → ¬ pullbackLT lt F y m) := by
  -- 良基关系是反自反的。
  have hirr : ∀ a, ¬ lt a a := fun a =>
    hwf.induction (C := fun a => ¬ lt a a) a (fun a ih h => ih a h h)
  refine ⟨fun x => hirr (F x), fun x y z => htrans (F x) (F y) (F z), fun x y => ?_, ?_⟩
  · -- `F(x)` 与 `F(y)` 可比较；相等时由 `F` 是单射，`x = y`。
    rcases htri (F x) (F y) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hF h))
    · exact Or.inr (Or.inr h)
  · rintro C ⟨c, hc⟩
    cases em (∃ y, C y ∧ lt (F y) (F c)) with
    | inr h => exact ⟨c, hc, fun y hy hyc => h ⟨y, hy, hyc⟩⟩
    | inl h =>
      obtain ⟨y, hy, hyc⟩ := h
      -- `S = {β < α : β = F(y), y ∈ C}` 非空，取它的最小元 `β₀ = F(y₀)`。
      obtain ⟨β₀, ⟨hβ₀, y₀, hy₀, rfl⟩, hmin⟩ :=
        exists_minimal_of_wf em hwf (fun β => lt β (F c) ∧ ∃ y, C y ∧ F y = β) (F y)
          ⟨hyc, y, hy, rfl⟩
      exact ⟨y₀, hy₀, fun z hz hzy => hmin (F z) ⟨htrans _ _ _ hzy hβ₀, z, hz, rfl⟩ hzy⟩

/-- 定理 32.6 证明中的普通数学（全局选择）：在上面的条件下，`H(x) = y :⇔ y ∈ x` 并且 `x` 中没有
`z` 使 `z R y` 是定义在全体非空集合上的函数，`H(x) ∈ x`：对每个非空的 `x` 恰有一个这样的 `y`。
`∈` 是 `V` 上任意的二元关系 `mem`。 -/
theorem leastGraph_globalChoice (em : ∀ p : Prop, p ∨ ¬p) {lt : O → O → Prop}
    (hwf : WellFounded lt) (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (htri : ∀ a b, lt a b ∨ a = b ∨ lt b a) {F : V → O} (hF : Function.Injective F)
    (mem : V → V → Prop) (x : V) (hx : ∃ z, mem z x) :
    ∃ y, leastGraph mem (pullbackLT lt F) x y ∧
      ∀ y', leastGraph mem (pullbackLT lt F) x y' → y' = y := by
  obtain ⟨-, -, htri', hmin⟩ := pullbackLT_isWellOrder em hwf htrans htri hF
  obtain ⟨y, hy, hymin⟩ := hmin (fun z => mem z x) hx
  refine ⟨y, ⟨hy, hymin⟩, fun y' ⟨hy', hy'min⟩ => ?_⟩
  -- 两个 `R` 最小的元素可比较，严格的两种情形都与最小性矛盾。
  rcases htri' y' y with h | h | h
  · exact absurd h (hymin y' hy')
  · exact h
  · exact absurd h (hy'min y hy)

end Core

end AC.Ch32
