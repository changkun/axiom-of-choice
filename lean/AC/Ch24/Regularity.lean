import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import AC.Sec06.Measure
import AC.Sec06.Topology
import AC.Ch10.Bernstein
import AC.Ch24.Choice
import AC.Ch24.OpenGames

/-!
# 正则性质与 Borel 决定性（定义 24.2，定理 24.5、24.6，推论 24.7，定理 24.8）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 贫集、Baire 性质、完全集是第 0.6 节对一般的拓扑空间定义的 `AC.Sec06.IsMeagerSet`、
  `AC.Sec06.HasBaireProperty`、`AC.Sec06.IsPerfectSet`。`ℕ^ℕ` 和 `{0,1}^ℕ`
  （`ℕ → Bool`）带 Mathlib 的乘积拓扑。完全集性质（定义 24.2）是 `HasPerfectSetProperty`，
  可数用第 0.5 节的 `AC.Sec05.IsCountable`。
* 定理 24.5：Banach–Mazur 博弈的招是非空有限序列 `NEList`，第 14 章的博弈对任意的招的集合
  写出，所以 `G**(B)` 就是招取自 `NEList` 的 `G(bmSet B)`；各招接起来的序列是 `concatPlay`。
  这里写两条的陈述，证明在 `AC.Ch24.BanachMazur` 中。
* 定理 24.6：三条性质各写成一个值为命题的定义，只写陈述。
* 推论 24.7：以决定性公理和定理 24.6 的完全集性质一条为假设，按正文的证明；非空完全集与 `ℝ`
  等势用第 10 章的 `AC.Ch10.equiv_real_of_isPerfectSet`。由此也得到第 21 章定理 21.3 的第 1、3 条。
* 定理 24.8：Borel 集是 Mathlib 的 `borel (ℕ → ℕ)` 的成员，即包含全体开集的最小 σ-代数的成员，
  与第 0.6 节相同；只写陈述。
-/

namespace AC.Ch24

open AC.Ch14 AC.Sec05 Ordinal MeasureTheory
open AC.Sec06 (IsMeagerSet HasBaireProperty IsPerfectSet)

universe u

/-! ## 定义 24.2 -/

/-- 定义 24.2：`B` 有完全集性质，即 `B` 是可数集，或者 `B` 包含一个非空的完全集。 -/
def HasPerfectSetProperty {X : Type u} [TopologicalSpace X] (B : Set X) : Prop :=
  IsCountable B ∨ ∃ P ⊆ B, P.Nonempty ∧ IsPerfectSet P

/-! ## 定理 24.5：Banach–Mazur 博弈 -/

/-- 24.5 节：Banach–Mazur 博弈的招，即自然数的非空有限序列。 -/
abbrev NEList : Type := {s : List ℕ // s ≠ []}

/-- 24.5 节：把对局 `p` 的各招依次接起来得到的序列 `s₀⌢s₁⌢s₂⌢⋯`。各招非空，前 `k + 1` 招
接起来的长度大于 `k`，第 `k` 项从那里读出。 -/
def concatPlay (p : ℕ → NEList) (k : ℕ) : ℕ :=
  ((List.range (k + 1)).flatMap fun i => (p i).1).getD k 0

/-- 24.5 节：Banach–Mazur 博弈 `G**(B)` 的获胜集，即各招接起来属于 `B` 的对局。 -/
def bmSet (B : Set (ℕ → ℕ)) : Set (ℕ → NEList) := {p | concatPlay p ∈ B}

/-- 定理 24.5 第 1 条：如果 II 在 `G**(B)` 中有必胜策略，那么 `B` 是贫集。 -/
def BanachMazurII : Prop :=
  ∀ B : Set (ℕ → ℕ), (∃ τ : StrategyII NEList, IsWinningII (bmSet B) τ) → IsMeagerSet B

/-- 定理 24.5 第 2 条：如果 I 在 `G**(B)` 中有必胜策略，那么有非空有限序列 `s`，使 `N_s \ B`
是贫集。 -/
def BanachMazurI : Prop :=
  ∀ B : Set (ℕ → ℕ), (∃ σ : StrategyI NEList, IsWinningI (bmSet B) σ) →
    ∃ s : List ℕ, s ≠ [] ∧ IsMeagerSet (basicOpen s \ B)

/-! ## 定理 24.6：决定性公理推出正则性质 -/

/-- 定理 24.6（Lebesgue 可测）：设决定性公理成立。则 `ℝ` 的每个子集都是 Lebesgue 可测的。 -/
def DeterminacyImpliesMeasurable : Prop :=
  AC.Ch21.Determinacy → ∀ B : Set ℝ, AC.Sec06.IsLebesgueMeasurable B

/-- 定理 24.6（Baire 性质）：设决定性公理成立。则 `ℝ`、`ℕ^ℕ` 和 `{0,1}^ℕ` 的每个子集都有
Baire 性质。 -/
def DeterminacyImpliesBaireProperty : Prop :=
  AC.Ch21.Determinacy → (∀ B : Set ℝ, HasBaireProperty B) ∧
    (∀ B : Set (ℕ → ℕ), HasBaireProperty B) ∧ ∀ B : Set (ℕ → Bool), HasBaireProperty B

/-- 定理 24.6（完全集性质）：设决定性公理成立。则 `ℝ`、`ℕ^ℕ` 和 `{0,1}^ℕ` 的每个子集都有
完全集性质。 -/
def DeterminacyImpliesPerfectSetProperty : Prop :=
  AC.Ch21.Determinacy →
    (∀ B : Set ℝ, HasPerfectSetProperty B) ∧
      (∀ B : Set (ℕ → ℕ), HasPerfectSetProperty B) ∧ ∀ B : Set (ℕ → Bool), HasPerfectSetProperty B

/-! ## 推论 24.7 -/

/-- 推论 24.7 第 1 条：设决定性公理成立，并设定理 24.6 的完全集性质一条成立。则 `ℝ` 的每个
不可数子集都与 `ℝ` 等势。 -/
theorem equiv_real_of_not_isCountable (hPSP : DeterminacyImpliesPerfectSetProperty)
    (hAD : AC.Ch21.Determinacy) (B : Set ℝ) (hB : ¬ IsCountable B) : Nonempty (B ≃ ℝ) := by
  -- 由定理 24.6，`B` 包含非空完全集 `P`。
  rcases (hPSP hAD).1 B with hc | ⟨P, hPB, hne, hP⟩
  · exact absurd hc hB
  -- `ℝ ≈ P`（引理 10.4 第 1 条），`P ⊆ B`，所以 `ℝ` 单射进 `B`；`B` 又单射进 `ℝ`。
  obtain ⟨e⟩ := AC.Ch10.equiv_real_of_isPerfectSet hP hne
  -- 由 Cantor–Bernstein 定理，`B ≈ ℝ`。
  exact Function.Embedding.antisymm ⟨Subtype.val, Subtype.val_injective⟩
    (e.symm.toEmbedding.trans ⟨Set.inclusion hPB, Set.inclusion_injective hPB⟩)

/-- 推论 24.7 第 2 条的前一半：设决定性公理成立，并设定理 24.6 的完全集性质一条成立。则不存在
从 `ω₁` 到 `ℝ` 的单射。 -/
theorem not_omegaOne_embedding_real (hPSP : DeterminacyImpliesPerfectSetProperty)
    (hAD : AC.Ch21.Determinacy) : ¬ Nonempty (Set.Iio (ω₁ : Ordinal.{0}) ↪ ℝ) := by
  rintro ⟨g⟩
  -- `B` 是 `g` 的值域，`B ≈ ω₁`。
  let eB : Set.Iio (ω₁ : Ordinal.{0}) ≃ Set.range g := Equiv.ofInjective g g.injective
  -- `B` 不可数，否则 `ω₁` 可数。
  have hB : ¬ IsCountable (Set.range g) := fun h =>
    AC.Ch21.not_isCountable_omega_one (isCountable_of_embedding ⟨eB.toEmbedding⟩ h)
  -- 由第 1 条，`B ≈ ℝ`；`B` 沿 `g` 继承 `ω₁` 的良序，所以 `ℝ` 可以良序化，与推论 24.3 矛盾。
  obtain ⟨e⟩ := equiv_real_of_not_isCountable hPSP hAD _ hB
  have : IsWellOrder (Set.Iio (ω₁ : Ordinal.{0})) (· < ·) := isWellOrder_lt
  exact (not_wellOrderable_of_determinacy.{0} hAD).2.1
    ⟨_, AC.Ch03.isWellOrder_of_injective (· < ·) (fun x => eB.symm (e.symm x))
      (eB.symm.injective.comp e.symm.injective)⟩

/-- 推论 24.7 第 2 条的后一半：设决定性公理成立。则不存在从 `ℝ` 到 `ω₁` 的单射：沿这样的单射
把 `ω₁` 的良序搬回 `ℝ`，与推论 24.3 矛盾。 -/
theorem not_real_embedding_omegaOne (hAD : AC.Ch21.Determinacy) :
    ¬ Nonempty (ℝ ↪ Set.Iio (ω₁ : Ordinal.{0})) := by
  rintro ⟨f⟩
  have : IsWellOrder (Set.Iio (ω₁ : Ordinal.{0})) (· < ·) := isWellOrder_lt
  exact (not_wellOrderable_of_determinacy.{0} hAD).2.1
    ⟨_, AC.Ch03.isWellOrder_of_injective (· < ·) f f.injective⟩

/-- 定理 21.3 第 1 条，由推论 24.3、24.7：设定理 24.6 的完全集性质一条成立。则决定性公理推出
`ℝ` 的每个不可数子集都与 `ℝ` 等势，Cantor 的说法和 `CH` 都成立。 -/
theorem determinacyImpliesCantorCH_of_perfectSetProperty
    (hPSP : DeterminacyImpliesPerfectSetProperty) : AC.Ch21.DeterminacyImpliesCantorCH := by
  intro hAD
  have h := AC.Ch21.determinacy_conclusions (equiv_real_of_not_isCountable hPSP hAD)
    (not_wellOrderable_of_determinacy.{0} hAD).2.1
  exact ⟨equiv_real_of_not_isCountable hPSP hAD, h.1, h.2.1⟩

/-- 定理 21.3 第 3 条，由推论 24.3、24.7：设定理 24.6 的完全集性质一条成立。则决定性公理推出
`|ω₁| ≤ |ℝ|` 和 `|ℝ| ≤ |ω₁|` 都不成立，`2^ℵ₀ = ℵ₁` 也不成立。 -/
theorem determinacyImpliesIncomparable_of_perfectSetProperty
    (hPSP : DeterminacyImpliesPerfectSetProperty) : AC.Ch21.DeterminacyImpliesIncomparable :=
  fun hAD => (AC.Ch21.determinacy_conclusions (equiv_real_of_not_isCountable hPSP hAD)
    (not_wellOrderable_of_determinacy.{0} hAD).2.1).2.2

/-! ## 定理 24.8 -/

/-- 定理 24.8（Borel 决定性定理，Martin）：如果 `A ⊆ ℕ^ℕ` 是 Borel 集，那么 `G(A)` 是决定的。
Borel 集是 `ℕ^ℕ` 的乘积拓扑中包含全体开集的最小 σ-代数 `borel (ℕ → ℕ)` 的成员。 -/
def BorelDeterminacy : Prop :=
  ∀ A : Set (ℕ → ℕ), MeasurableSet[borel (ℕ → ℕ)] A → IsDetermined A

end AC.Ch24
