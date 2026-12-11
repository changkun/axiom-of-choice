import Mathlib.MeasureTheory.Constructions.Polish.Basic
import AC.Sec06.Measure
import AC.Sec06.Topology
import AC.Ch24.Regularity

/-!
# 解析集（定义 25.2，命题 25.2，定理 25.3，定理 25.4）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* `ℕ^ℕ` 是 `ℕ → ℕ`，带 Mathlib 的乘积拓扑，`ℕ` 带离散拓扑，与 25.1 节相同。
* 定义 25.2 照正文写成 `IsAnalytic`：有闭集 `F ⊆ X × ℕ^ℕ`，`A` 是它在 `X` 上的投影
  `Prod.fst '' F`。余解析集是补集为解析集的集合，写成 `IsAnalytic Aᶜ`。
* Mathlib 的解析集 `MeasureTheory.AnalyticSet` 的定义是"空集，或者 `ℕ^ℕ` 在连续映射下的像"。
  `isAnalytic_iff_analyticSet` 证明对波兰空间两者相同：一个方向是 Mathlib 的 `IsClosed.analyticSet`
  和 `AnalyticSet.image_of_continuous`，另一个方向取连续映射的图像，它是闭集。
* 命题 25.2 和定理 25.3 经过这个等价引用 Mathlib 的定理，各声明的注释写出所引的名字。
* 定理 25.4 只有陈述：Mathlib 没有解析集的可测性、Baire 性质和完全集性质。Baire 性质是第 0.6 节的
  `AC.Sec06.HasBaireProperty`，完全集性质是第 24 章的 `AC.Ch24.HasPerfectSetProperty`（定义 24.2）。
* Borel 集是 `MeasurableSet[borel X]`，即包含全部开集的最小 σ-代数中的集合，与第 0.6 节相同。
-/

namespace AC.Ch25

universe u

open Set MeasureTheory
open AC.Sec06 (HasBaireProperty)
open AC.Ch24 (HasPerfectSetProperty)

/-! ## 定义 25.2 -/

/-- 定义 25.2：`A` 是解析集，即有闭集 `F ⊆ X × ℕ^ℕ`，`A` 是 `F` 在 `X` 上的投影。 -/
def IsAnalytic {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ F : Set (X × (ℕ → ℕ)), IsClosed F ∧ A = Prod.fst '' F

/-- 定义 25.2 之后：闭集是解析集，它是 `C × ℕ^ℕ` 的投影。 -/
theorem IsClosed.isAnalytic {X : Type u} [TopologicalSpace X] {C : Set X} (hC : IsClosed C) :
    IsAnalytic C :=
  ⟨C ×ˢ univ, hC.prod isClosed_univ, by
    ext x
    simp⟩

/-- 定义 25.2：对波兰空间 `X`，正文的解析集就是 Mathlib 的 `AnalyticSet`（空集，或者 `ℕ^ℕ` 在连续
映射下的像）。 -/
theorem isAnalytic_iff_analyticSet {X : Type u} [TopologicalSpace X] [PolishSpace X] (A : Set X) :
    IsAnalytic A ↔ AnalyticSet A := by
  constructor
  · -- 闭集是 `ℕ^ℕ` 的连续像（Mathlib 的 `IsClosed.analyticSet`），投影是连续映射。
    rintro ⟨F, hF, rfl⟩
    exact hF.analyticSet.image_of_continuous continuous_fst
  · intro h
    rw [AnalyticSet] at h
    rcases h with rfl | ⟨f, hf, rfl⟩
    · exact ⟨∅, isClosed_empty, by simp⟩
    · -- `range f` 是闭集 `{(x, z) | f z = x}` 的投影。
      refine ⟨{p | f p.2 = p.1}, isClosed_eq (hf.comp continuous_snd) continuous_fst, ?_⟩
      ext x
      simp [eq_comm]

/-! ## 命题 25.2 -/

/-- 命题 25.2 第 1 条：非空集合 `B ⊆ ℕ^ℕ` 是解析集，当且仅当有连续映射 `g : ℕ^ℕ → ℕ^ℕ` 使
`B = g[ℕ^ℕ]`。经过 `isAnalytic_iff_analyticSet`，这就是 Mathlib 的 `AnalyticSet` 的定义。 -/
theorem isAnalytic_iff_exists_range {B : Set (ℕ → ℕ)} (hB : B.Nonempty) :
    IsAnalytic B ↔ ∃ g : (ℕ → ℕ) → (ℕ → ℕ), Continuous g ∧ B = range g := by
  rw [isAnalytic_iff_analyticSet, AnalyticSet]
  constructor
  · rintro (rfl | ⟨g, hg, rfl⟩)
    · exact absurd hB Set.not_nonempty_empty
    · exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact Or.inr ⟨g, hg, rfl⟩

/-- 命题 25.2 第 2 条：解析集 `A ⊆ ℕ^ℕ` 在连续映射 `f` 下的像是解析集（Mathlib 的
`AnalyticSet.image_of_continuous`）。 -/
theorem IsAnalytic.image {A : Set (ℕ → ℕ)} (hA : IsAnalytic A) {f : (ℕ → ℕ) → (ℕ → ℕ)}
    (hf : Continuous f) : IsAnalytic (f '' A) := by
  rw [isAnalytic_iff_analyticSet] at hA ⊢
  exact hA.image_of_continuous hf

/-- 命题 25.2 第 2 条：解析集 `A ⊆ ℕ^ℕ` 在连续映射 `f` 下的原像是解析集（Mathlib 的
`AnalyticSet.preimage`）。 -/
theorem IsAnalytic.preimage {A : Set (ℕ → ℕ)} (hA : IsAnalytic A) {f : (ℕ → ℕ) → (ℕ → ℕ)}
    (hf : Continuous f) : IsAnalytic (f ⁻¹' A) := by
  rw [isAnalytic_iff_analyticSet] at hA ⊢
  exact hA.preimage hf

/-- 命题 25.2 第 3 条：`ℕ^ℕ` 的一列解析子集的并是解析集（Mathlib 的 `AnalyticSet.iUnion`）。 -/
theorem isAnalytic_iUnion {A : ℕ → Set (ℕ → ℕ)} (hA : ∀ n, IsAnalytic (A n)) :
    IsAnalytic (⋃ n, A n) := by
  simp only [isAnalytic_iff_analyticSet] at hA ⊢
  exact AnalyticSet.iUnion hA

/-- 命题 25.2 第 3 条的特例：两个解析集的并是解析集（Mathlib 的 `AnalyticSet.iUnion`，指标取 `Bool`）。 -/
theorem IsAnalytic.union {A B : Set (ℕ → ℕ)} (hA : IsAnalytic A) (hB : IsAnalytic B) :
    IsAnalytic (A ∪ B) := by
  rw [isAnalytic_iff_analyticSet] at hA hB ⊢
  rw [union_eq_iUnion]
  exact AnalyticSet.iUnion fun b => by cases b <;> simpa

/-- 命题 25.2 第 3 条：`ℕ^ℕ` 的一列解析子集的交是解析集（Mathlib 的 `AnalyticSet.iInter`）。 -/
theorem isAnalytic_iInter {A : ℕ → Set (ℕ → ℕ)} (hA : ∀ n, IsAnalytic (A n)) :
    IsAnalytic (⋂ n, A n) := by
  simp only [isAnalytic_iff_analyticSet] at hA ⊢
  exact AnalyticSet.iInter hA

/-- 命题 25.2 第 4 条：`ℕ^ℕ` 的每个 Borel 集是解析集（Mathlib 的 `MeasurableSet.analyticSet`）。 -/
theorem isAnalytic_of_measurableSet {B : Set (ℕ → ℕ)} (hB : MeasurableSet[borel (ℕ → ℕ)] B) :
    IsAnalytic B := by
  let _ : MeasurableSpace (ℕ → ℕ) := borel (ℕ → ℕ)
  have _ : BorelSpace (ℕ → ℕ) := ⟨rfl⟩
  rw [isAnalytic_iff_analyticSet]
  exact hB.analyticSet

/-- 命题 25.2 第 4 条：`ℕ^ℕ` 的 Borel 集的补集是解析集。 -/
theorem isAnalytic_compl_of_measurableSet {B : Set (ℕ → ℕ)}
    (hB : MeasurableSet[borel (ℕ → ℕ)] B) : IsAnalytic Bᶜ :=
  isAnalytic_of_measurableSet hB.compl

/-- 命题 25.2 第 4 条：`ℕ^ℕ` 的 Borel 集在连续映射下的像是解析集。 -/
theorem isAnalytic_image_of_measurableSet {B : Set (ℕ → ℕ)}
    (hB : MeasurableSet[borel (ℕ → ℕ)] B) {f : (ℕ → ℕ) → (ℕ → ℕ)} (hf : Continuous f) :
    IsAnalytic (f '' B) :=
  (isAnalytic_of_measurableSet hB).image hf

/-! ## 定理 25.3 -/

/-- 定理 25.3（Suslin 定理）：设 `X` 是波兰空间，`A ⊆ X`。`A` 是 Borel 集，当且仅当 `A` 与 `X \ A`
都是解析集。从左到右是 Mathlib 的 `MeasurableSet.analyticSet`，从右到左是 Mathlib 的
`AnalyticSet.measurableSet_of_compl`，它由 Luzin 的分离定理 `AnalyticSet.measurablySeparable`
得到。 -/
theorem measurableSet_iff_isAnalytic_and_compl {X : Type u} [TopologicalSpace X] [PolishSpace X]
    (A : Set X) : MeasurableSet[borel X] A ↔ IsAnalytic A ∧ IsAnalytic Aᶜ := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  rw [isAnalytic_iff_analyticSet, isAnalytic_iff_analyticSet]
  constructor
  · intro h
    exact ⟨h.analyticSet, h.compl.analyticSet⟩
  · rintro ⟨h1, h2⟩
    exact h1.measurableSet_of_compl h2

/-! ## 定理 25.4 -/

/-- 定理 25.4（Suslin、Luzin、Sierpiński）的陈述：设依赖选择公理成立。`ℝ` 的每个解析子集都是
Lebesgue 可测集，有 Baire 性质，有完全集性质；`ℕ^ℕ` 的解析子集有 Baire 性质和完全集性质；
`ℝ` 的余解析子集是 Lebesgue 可测集，有 Baire 性质。 -/
def AnalyticRegularity : Prop :=
  AC.DependentChoice.{0} →
    (∀ A : Set ℝ, IsAnalytic A →
      AC.Sec06.IsLebesgueMeasurable A ∧ HasBaireProperty A ∧ HasPerfectSetProperty A) ∧
    (∀ A : Set (ℕ → ℕ), IsAnalytic A → HasBaireProperty A ∧ HasPerfectSetProperty A) ∧
    (∀ A : Set ℝ, IsAnalytic Aᶜ → AC.Sec06.IsLebesgueMeasurable A ∧ HasBaireProperty A)

end AC.Ch25
