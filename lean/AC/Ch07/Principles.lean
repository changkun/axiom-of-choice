import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.FieldTheory.IsAlgClosed.Basic
import AC.Defs

/-!
# 第 7 章的原理与命题

本文件只写陈述，不含定理的证明。可数选择公理、依赖选择公理和超滤子引理（定义 7.1、7.2、7.4）
已在 `AC.Defs` 中，`AC_ω(ℝ)` 是第 2 章的 `AC.Ch02.CountableChoiceReal`。这里是本章的
其余原理，每个是一个值为命题的定义，在本章其他文件中作为假设或结论出现。

库 `AC` 建立在 Mathlib 和 Foundation 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以在这个库中 Lean 没有检查选择公理的使用。

* 定义 7.3 的滤子和超滤子按正文写成子集组成的集合 `IsFilterSets`、`IsUltrafilterSets`，
  `IsUltrafilterSets.toUltrafilter` 把它变成 Mathlib 的 `Ultrafilter`。
* 定义 7.5、7.6：布尔代数是 Mathlib 的 `BooleanAlgebra`，`0 ≠ 1` 是假设 `⊥ ≠ ⊤`；
  理想和素理想 `IsIdeal`、`IsPrimeIdeal` 照正文的条件写。
* 定义 7.7：端点 `IsExtremePoint` 用中点写，`KreinMilman` 是正文的 Krein–Milman 定理。
* 定义 7.8、7.9：`OrderingPrinciple`、`FiniteChoice`、`ChoiceN n`。
* 正文中出现的其他命题：`RealsWellOrderable`（实数集可良序化），`BaireCategoryTheorem`、
  `BaireNonempty`（定理 7.6、7.7），`CompactT2Tychonoff`（定理 7.13），`HahnBanach`
  （定理 7.14），`AlgebraicClosureExistsUnique`（定理 7.15）。
-/

namespace AC.Ch07

universe u

/-! ## 滤子与超滤子（定义 7.3） -/

/-- 定义 7.3：`𝓕` 是 `α` 上的滤子。`α` 属于 `𝓕`，`∅` 不属于 `𝓕`，`𝓕` 对交集和超集封闭。 -/
def IsFilterSets {α : Type u} (𝓕 : Set (Set α)) : Prop :=
  Set.univ ∈ 𝓕 ∧ ∅ ∉ 𝓕 ∧ (∀ A ∈ 𝓕, ∀ B ∈ 𝓕, A ∩ B ∈ 𝓕) ∧ ∀ A ∈ 𝓕, ∀ B, A ⊆ B → B ∈ 𝓕

/-- 定义 7.3：`𝓤` 是 `α` 上的超滤子，即滤子，并且对每个 `A`，`A` 或它的补集属于 `𝓤`。 -/
def IsUltrafilterSets {α : Type u} (𝓤 : Set (Set α)) : Prop :=
  IsFilterSets 𝓤 ∧ ∀ A : Set α, A ∈ 𝓤 ∨ Aᶜ ∈ 𝓤

/-- 定义 7.3：按正文的条件给出的超滤子 `𝓤`，作为 Mathlib 的 `Ultrafilter`，成员不变。 -/
def IsUltrafilterSets.toUltrafilter {α : Type u} {𝓤 : Set (Set α)} (h : IsUltrafilterSets 𝓤) :
    Ultrafilter α :=
  Ultrafilter.ofComplNotMemIff
    { sets := 𝓤
      univ_sets := h.1.1
      sets_of_superset := fun hA hAB => h.1.2.2.2 _ hA _ hAB
      inter_sets := fun hA hB => h.1.2.2.1 _ hA _ hB }
    fun s => ⟨fun hc => (h.2 s).resolve_right hc, fun hs hc =>
      h.1.2.1 (by simpa using h.1.2.2.1 _ hs _ hc)⟩

/-- 定义 7.3：`IsUltrafilterSets.toUltrafilter` 的成员就是 `𝓤` 的成员。 -/
theorem IsUltrafilterSets.mem_toUltrafilter {α : Type u} {𝓤 : Set (Set α)}
    (h : IsUltrafilterSets 𝓤) (A : Set α) : A ∈ h.toUltrafilter ↔ A ∈ 𝓤 :=
  Iff.rfl

/-! ## 布尔代数与素理想（定义 7.5、7.6） -/

/-- 定义 7.5：布尔代数 `B` 的子集 `I` 是理想：`0 ∈ I`，`1 ∉ I`，对 `∨` 封闭，
对较小的元素封闭。 -/
def IsIdeal {B : Type u} [BooleanAlgebra B] (I : Set B) : Prop :=
  ⊥ ∈ I ∧ ⊤ ∉ I ∧ (∀ a ∈ I, ∀ b ∈ I, a ⊔ b ∈ I) ∧ ∀ a ∈ I, ∀ b, b ≤ a → b ∈ I

/-- 定义 7.5：理想 `I` 是素理想：对每个 `a`，`a ∈ I` 或 `a' ∈ I`。 -/
def IsPrimeIdeal {B : Type u} [BooleanAlgebra B] (I : Set B) : Prop :=
  IsIdeal I ∧ ∀ a : B, a ∈ I ∨ aᶜ ∈ I

/-- 定义 7.6（布尔素理想定理）：每个布尔代数都有素理想。布尔代数要求 `0 ≠ 1`。 -/
def BooleanPrimeIdealTheorem : Prop :=
  ∀ (B : Type u) [BooleanAlgebra B], (⊥ : B) ≠ ⊤ → ∃ I : Set B, IsPrimeIdeal I

/-! ## 更弱的原理（定义 7.8、7.9） -/

/-- 定义 7.8（线序原理）：每个集合 `α` 上都有线序。 -/
def OrderingPrinciple : Prop := ∀ (α : Type u), ∃ r : α → α → Prop, IsLinearOrder α r

/-- 定义 7.9（有限集的选择公理）：每一族非空有限集 `S i` 都有选择函数。 -/
def FiniteChoice : Prop :=
  ∀ {I α : Type u} (S : I → Set α), (∀ i, (S i).Nonempty) → (∀ i, (S i).Finite) →
    ∃ f : I → α, ∀ i, f i ∈ S i

/-- 定义 7.9（n 元集的选择公理）：每一族恰有 `n` 个元素（与 `Fin n` 等势）的集合
`S i` 都有选择函数。正文中 `n` 是正整数。 -/
def ChoiceN (n : ℕ) : Prop :=
  ∀ {I α : Type u} (S : I → Set α), (∀ i, Nonempty (S i ≃ Fin n)) → ∃ f : I → α, ∀ i, f i ∈ S i

/-- 7.6 节：实数集可良序化，即 `ℝ` 上有一个良序。 -/
def RealsWellOrderable : Prop := ∃ r : ℝ → ℝ → Prop, IsWellOrder ℝ r

/-! ## Baire 纲定理（定理 7.6、7.7） -/

/-- 定理 7.6 的命题（Baire 纲定理）：在完备度量空间 `X` 中，一列稠密开集的交集稠密。 -/
def BaireCategoryTheorem : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] (U : ℕ → Set X),
    (∀ n, IsOpen (U n)) → (∀ n, Dense (U n)) → Dense (⋂ n, U n)

/-- 定理 7.7 的假设：在非空的完备度量空间 `Y` 中，一列稠密开集的交集非空。 -/
def BaireNonempty : Prop :=
  ∀ (Y : Type u) [MetricSpace Y] [CompleteSpace Y], Nonempty Y → ∀ G : ℕ → Set Y,
    (∀ n, IsOpen (G n)) → (∀ n, Dense (G n)) → (⋂ n, G n).Nonempty

/-! ## 超滤子引理的推论（定理 7.13 至 7.16） -/

/-- 定理 7.13 的命题：任意一族紧 Hausdorff 空间的乘积在乘积拓扑下是紧的。 -/
def CompactT2Tychonoff : Prop :=
  ∀ (ι : Type u) (X : ι → Type u) [∀ i, TopologicalSpace (X i)],
    (∀ i, CompactSpace (X i)) → (∀ i, T2Space (X i)) → CompactSpace (∀ i, X i)

/-- 定理 7.14 的命题（Hahn–Banach 定理）：`p` 次可加，对 `a ≥ 0` 正齐次，子空间 `M` 上的
线性泛函 `f` 满足 `f ≤ p`，则 `f` 延拓为 `L` 上的线性泛函 `g`，`g ≤ p`。 -/
def HahnBanach : Prop :=
  ∀ (L : Type u) [AddCommGroup L] [Module ℝ L] (p : L → ℝ),
    (∀ x y, p (x + y) ≤ p x + p y) → (∀ a : ℝ, 0 ≤ a → ∀ x, p (a • x) = a * p x) →
    ∀ (M : Submodule ℝ L) (f : M →ₗ[ℝ] ℝ), (∀ x : M, f x ≤ p x) →
      ∃ g : L →ₗ[ℝ] ℝ, (∀ x : M, g x = f x) ∧ ∀ x, g x ≤ p x

/-- 定理 7.15 的命题：每个域 `K` 都有代数闭包；`K` 的两个代数闭包之间有在 `K` 上为恒等的
域同构。代数闭包是 Mathlib 的 `IsAlgClosure K L`：`L` 代数闭，并且在 `K` 上代数。 -/
def AlgebraicClosureExistsUnique : Prop :=
  ∀ (K : Type u) [Field K],
    (∃ (L : Type u) (_ : Field L) (_ : Algebra K L), IsAlgClosure K L) ∧
    ∀ (L₁ L₂ : Type u) [Field L₁] [Field L₂] [Algebra K L₁] [Algebra K L₂],
      IsAlgClosure K L₁ → IsAlgClosure K L₂ → Nonempty (L₁ ≃ₐ[K] L₂)

/-- 定义 7.7（端点）：`e ∈ C`，并且 `x, y ∈ C`、`e = ½(x + y)` 推出 `x = y = e`。 -/
def IsExtremePoint {E : Type u} [AddCommGroup E] [Module ℝ E] (C : Set E) (e : E) : Prop :=
  e ∈ C ∧ ∀ x ∈ C, ∀ y ∈ C, e = (1 / 2 : ℝ) • (x + y) → x = e ∧ y = e

/-- 定义 7.7（Krein–Milman 定理）：在局部凸的 Hausdorff 拓扑向量空间中，每个非空紧凸集
都有端点。拓扑向量空间是加法和数乘都连续的实向量空间。 -/
def KreinMilman : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] (C : Set E),
    C.Nonempty → IsCompact C → Convex ℝ C → ∃ e, IsExtremePoint C e

end AC.Ch07
