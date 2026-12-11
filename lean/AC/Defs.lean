import Mathlib.Order.RelClasses
import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Disjoint
import Mathlib.Data.Finset.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Topology.Constructions
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# 选择原理的陈述（第 1、6、7 章）

本文件只写陈述，不含证明。每个原理是一个值为命题的定义，在库 `AC` 的其他文件中
作为定理的假设或结论出现。

库 `AC` 建立在 Mathlib 和 Foundation 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以在这个库中 Lean 没有检查选择公理的使用。不使用选择公理的检查见库 `ACStrict`。
-/

namespace AC

universe u

/-- 选择公理（第 1 章）：每一族非空集合 `S i` 都有选择函数 `f`，即 `f i ∈ S i`。 -/
def AxiomOfChoice : Prop :=
  ∀ {I α : Type u} (S : I → Set α), (∀ i, (S i).Nonempty) → ∃ f : I → α, ∀ i, f i ∈ S i

/-- 良序定理（定理 6.1）：每个集合上都有一个良序。 -/
def WellOrderingTheorem : Prop := ∀ (α : Type u), ∃ r : α → α → Prop, IsWellOrder α r

/-- Zorn 引理（定理 6.2）：若偏序集中每条链都有上界，则偏序集有极大元。 -/
def ZornLemma : Prop :=
  ∀ (α : Type u) [PartialOrder α], (∀ c : Set α, IsChain (· ≤ ·) c → BddAbove c) →
    ∃ m : α, ∀ a, m ≤ a → a = m

/-- 截面原理（定理 1.4）：对两两不交的非空集合组成的集合族 `𝒜`，存在一个集合 `T`，
它与 `𝒜` 的每个成员恰有一个公共元素。 -/
def TransversalPrinciple : Prop :=
  ∀ {α : Type u} (𝒜 : Set (Set α)), (∀ A ∈ 𝒜, A.Nonempty) →
    (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → Disjoint A B) → ∃ T : Set α, ∀ A ∈ 𝒜, ∃! x, x ∈ T ∩ A

/-- 基数可比较（定理 6.4）：任意两个集合 `α` 和 `β` 之间，总有一个能单射进另一个。 -/
def CardinalComparability : Prop :=
  ∀ (α β : Type u), Nonempty (α ↪ β) ∨ Nonempty (β ↪ α)

/-- 无穷集与自身的乘积等势（定理 6.5）：每个无穷集合 `α` 与 `α × α` 之间有双射。 -/
def SquareEquivSelf : Prop := ∀ (α : Type u), Infinite α → Nonempty (α × α ≃ α)

/-- Hausdorff 极大原理（定理 6.6）：每个偏序集中有一条极大链。 -/
def HausdorffMaximalPrinciple : Prop :=
  ∀ (α : Type u) [PartialOrder α], ∃ c : Set α, IsMaxChain (· ≤ ·) c

/-- 集合族 `F` 具有有限特征：集合 `s` 属于 `F`，当且仅当 `s` 的每个有限子集属于 `F`。 -/
def FiniteCharacter {α : Type u} (F : Set (Set α)) : Prop :=
  ∀ s, s ∈ F ↔ ∀ t : Finset α, (↑t : Set α) ⊆ s → (↑t : Set α) ∈ F

/-- Tukey 引理（定理 6.7）：具有有限特征的非空集合族中，有一个按包含关系极大的成员。 -/
def TukeyLemma : Prop :=
  ∀ {α : Type u} (F : Set (Set α)), F.Nonempty → FiniteCharacter F →
    ∃ m ∈ F, ∀ s ∈ F, m ⊆ s → s = m

/-- Tychonoff 定理（定理 6.10）：紧空间的乘积是紧空间。 -/
def TychonoffTheorem : Prop :=
  ∀ (ι : Type u) (X : ι → Type u) [∀ i, TopologicalSpace (X i)],
    (∀ i, CompactSpace (X i)) → CompactSpace (∀ i, X i)

/-- 可数选择公理（定义 7.1）：以自然数为指标的每一族非空集合 `S n` 都有选择函数。 -/
def CountableChoice : Prop :=
  ∀ {α : Type u} (S : ℕ → Set α), (∀ n, (S n).Nonempty) → ∃ f : ℕ → α, ∀ n, f n ∈ S n

/-- 依赖选择公理（定义 7.2）：`α` 非空，关系 `R` 使每个 `x` 都有 `y` 满足 `R x y`，
则有序列 `f`，对每个 `n` 都有 `R (f n) (f (n + 1))`。 -/
def DependentChoice : Prop :=
  ∀ {α : Type u} (R : α → α → Prop), Nonempty α → (∀ x, ∃ y, R x y) →
    ∃ f : ℕ → α, ∀ n, R (f n) (f (n + 1))

/-- 超滤子引理（定义 7.4）：每个滤子都包含于某个超滤子。Mathlib 的 `Filter α` 允许含有
空集的平凡滤子 `⊥`，假设 `F.NeBot` 把它排除，与定义 7.3 的滤子一致；`↑U ≤ F` 的意思是
`F` 的每个成员都属于 `U`。 -/
def UltrafilterLemma : Prop :=
  ∀ {α : Type u} (F : Filter α), F.NeBot → ∃ U : Ultrafilter α, (U : Filter α) ≤ F

end AC
