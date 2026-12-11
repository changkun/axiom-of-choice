import AC.Sec05
import AC.Sec06.Measure
import AC.Ch25.Projective
import AC.Ch26.Uniformization

/-!
# Borel 集、解析集和射影集的一致化（定理 26.1 至 26.4、26.6）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 一致化写成图像（`IsUniformization`），见 `AC.Ch26.Uniformization`。解析集、余解析集和射影层级用
  第 25 章的 `AC.Ch25.IsAnalytic`、`AC.Ch25.IsSigma1`、`AC.Ch25.IsPi1`；余解析集是 `IsPi1 1`。
  射影决定性是第 25 章的 `AC.Ch25.ProjectiveDeterminacy`。
* 波兰空间写成带 `PolishSpace` 的拓扑空间，`X × Y` 带乘积拓扑，Borel 集是 `MeasurableSet[borel _]`。
  可数集是第 0.5 节的 `AC.Sec05.IsCountable`，Lebesgue 可测是第 0.6 节的 `AC.Sec06.IsLebesgueMeasurable`。
* `X` 的解析子集生成的 σ-代数是 `analyticSigma X`。
* 定理 26.1 至 26.4、26.6 只有陈述，标注〔依赖选择〕写成以 `AC.DependentChoice` 为前提的蕴含。
  定理 26.1 的"特别地"由第一句推出，这一步有证明（`not_isBorelUniformization_of_not_isAnalytic`）。
* 定理 26.5 以第 16 章的可构造性公理为前提，它的陈述在 `AC.Ch26.Constructible` 中。
-/

namespace AC.Ch26

universe u

open Set MeasureTheory
open AC.Ch25 (IsAnalytic IsSigma1 IsPi1 ProjectiveDeterminacy)

/-- 26.3 节：`X` 的解析子集生成的 σ-代数，即包含全部解析子集的最小 σ-代数。 -/
@[instance_reducible]
def analyticSigma (X : Type u) [TopologicalSpace X] : MeasurableSpace X :=
  MeasurableSpace.generateFrom {A | IsAnalytic A}

/-! ## 定理 26.1 -/

/-- 定理 26.1（没有 Borel 一致化的闭集）的陈述：设依赖选择公理成立。存在闭集
`P ⊆ ℕ^ℕ × ℕ^ℕ`，它的任何一致化的图像都不是解析集；特别地，`P` 没有 Borel 一致化。 -/
def ClosedSetWithoutBorelUniformization : Prop :=
  AC.DependentChoice.{0} → ∃ P : Set ((ℕ → ℕ) × (ℕ → ℕ)), IsClosed P ∧
    (∀ G, IsUniformization P G → ¬ IsAnalytic G) ∧ ∀ G, ¬ IsBorelUniformization P G

/-- 定理 26.1 的"特别地"：`P ⊆ ℕ^ℕ × ℕ^ℕ` 的任何一致化的图像都不是解析集时，`P` 没有 Borel 一致化。
Borel 一致化的图像是 Borel 集（26.1 节，`IsBorelUniformization.measurableSet`），Borel 集是解析集
（第 25 章命题 25.2 第 4 条，这里对波兰空间 `ℕ^ℕ × ℕ^ℕ` 引用 Mathlib 的 `MeasurableSet.analyticSet`）。 -/
theorem not_isBorelUniformization_of_not_isAnalytic {P : Set ((ℕ → ℕ) × (ℕ → ℕ))}
    (h : ∀ G, IsUniformization P G → ¬ IsAnalytic G) : ∀ G, ¬ IsBorelUniformization P G := by
  intro G hG
  have hGm := hG.measurableSet
  refine h G hG.1 ?_
  let _ : MeasurableSpace ((ℕ → ℕ) × (ℕ → ℕ)) := borel _
  have _ : BorelSpace ((ℕ → ℕ) × (ℕ → ℕ)) := ⟨rfl⟩
  rw [AC.Ch25.isAnalytic_iff_analyticSet]
  exact hGm.analyticSet

/-! ## 定理 26.2 -/

/-- 定理 26.2 第 1 条（Luzin–Novikov 定理）的陈述：设依赖选择公理成立，`X`、`Y` 是波兰空间，
`P ⊆ X × Y` 是 Borel 集，每条截线 `P_x` 都是可数集（可以是空集）。则 `P` 的投影是 Borel 集，
`P` 有 Borel 一致化。 -/
def LusinNovikovBorel : Prop :=
  AC.DependentChoice.{u} →
    ∀ (X Y : Type u) [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
      (P : Set (X × Y)), MeasurableSet[borel (X × Y)] P → (∀ x, AC.Sec05.IsCountable (slice P x)) →
      MeasurableSet[borel X] (proj P) ∧ ∃ G, IsBorelUniformization P G

/-- 定理 26.2 第 2 条（Luzin–Novikov 定理）的陈述：在第 1 条的假设下，有一列 Borel 集 `G n`，每个都是
`P` 的某个一致化的图像，并且 `P = ⋃ G n`。 -/
def LusinNovikovEnumeration : Prop :=
  AC.DependentChoice.{u} →
    ∀ (X Y : Type u) [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
      (P : Set (X × Y)), MeasurableSet[borel (X × Y)] P → (∀ x, AC.Sec05.IsCountable (slice P x)) →
      ∃ G : ℕ → Set (X × Y), (∀ n, MeasurableSet[borel (X × Y)] (G n) ∧ IsUniformization P (G n)) ∧
        P = ⋃ n, G n

/-! ## 定理 26.3 -/

/-- 定理 26.3（Jankov–von Neumann 一致化定理）的陈述：设依赖选择公理成立，`X`、`Y` 是波兰空间，
`P ⊆ X × Y` 是解析集。则 `P` 有一致化 `f`，使 `Y` 的每个开集 `U` 的原像 `f⁻¹[U]` 属于 `X` 的解析
子集生成的 σ-代数；`X = ℝ` 时这样的 `f` 还是 Lebesgue 可测的（第二个合取项对 `X = ℝ` 重述第一项，
并加上每个 `f⁻¹[U]` 是 Lebesgue 可测集）。 -/
def JankovVonNeumann : Prop :=
  AC.DependentChoice.{u} →
    (∀ (X Y : Type u) [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
      (P : Set (X × Y)), IsAnalytic P → ∃ G, IsUniformization P G ∧
        ∀ U : Set Y, IsOpen U → MeasurableSet[analyticSigma X] (preimg G U)) ∧
    (∀ (Y : Type u) [TopologicalSpace Y] [PolishSpace Y] (P : Set (ℝ × Y)), IsAnalytic P →
      ∃ G, IsUniformization P G ∧
        (∀ U : Set Y, IsOpen U → MeasurableSet[analyticSigma ℝ] (preimg G U)) ∧
        ∀ U : Set Y, IsOpen U → AC.Sec06.IsLebesgueMeasurable (preimg G U))

/-! ## 定理 26.4 -/

/-- 定理 26.4 第 1 条（Novikov–Kondô 一致化定理）的陈述：设依赖选择公理成立，`X`、`Y` 是波兰空间。
每个余解析集 `P ⊆ X × Y` 都有一个一致化，它的图像是余解析集。 -/
def NovikovKondoCoanalytic : Prop :=
  AC.DependentChoice.{u} →
    ∀ (X Y : Type u) [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
      (P : Set (X × Y)), IsPi1 1 P → ∃ G, IsUniformization P G ∧ IsPi1 1 G

/-- 定理 26.4 第 2 条（Novikov–Kondô 一致化定理）的陈述：设依赖选择公理成立，`X`、`Y` 是波兰空间。
每个 `Σ¹_2` 集 `P ⊆ X × Y` 都有一个一致化，它的图像是 `Σ¹_2` 集。 -/
def NovikovKondoSigma12 : Prop :=
  AC.DependentChoice.{u} →
    ∀ (X Y : Type u) [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
      (P : Set (X × Y)), IsSigma1 2 P → ∃ G, IsUniformization P G ∧ IsSigma1 2 G

/-! ## 定理 26.6 -/

/-- 定理 26.6 第 1 条（射影决定性下的一致化）的陈述：设依赖选择公理和射影决定性成立，`X`、`Y` 是波兰
空间。对每个自然数 `n`，每个 `Π¹_(2n+1)` 集和每个 `Σ¹_(2n+2)` 集 `P ⊆ X × Y` 都有一个一致化，它的图像
与 `P` 属于同一类。 -/
def ProjectiveDeterminacyUniformization : Prop :=
  AC.DependentChoice.{u} → ProjectiveDeterminacy →
    ∀ (X Y : Type u) [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
      (n : ℕ),
      (∀ P : Set (X × Y), IsPi1 (2 * n + 1) P → ∃ G, IsUniformization P G ∧ IsPi1 (2 * n + 1) G) ∧
      (∀ P : Set (X × Y), IsSigma1 (2 * n + 2) P →
        ∃ G, IsUniformization P G ∧ IsSigma1 (2 * n + 2) G)

/-- 定理 26.6 第 2 条的陈述：设依赖选择公理和射影决定性成立。存在 `Π¹_2` 集 `P ⊆ ℕ^ℕ × ℕ^ℕ`，它的任何
一致化的图像都不是 `Σ¹_3` 集。 -/
def ProjectiveDeterminacyNoSigma13Uniformization : Prop :=
  AC.DependentChoice.{0} → ProjectiveDeterminacy →
    ∃ P : Set ((ℕ → ℕ) × (ℕ → ℕ)), IsPi1 2 P ∧ ∀ G, IsUniformization P G → ¬ IsSigma1 3 G

end AC.Ch26
