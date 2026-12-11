import AC.Ch14.Games
import AC.Ch23.Universe
import AC.Ch25.Analytic

/-!
# 射影层级与射影决定性（定义 25.3、25.4，定理 25.5、25.7、25.8）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。本文件只有定义和陈述。

* 定义 25.3 写成对 `n` 递归、对全体拓扑空间同时定义的谓词 `IsSigma1 n A`：第 `1` 层是解析集
  `IsAnalytic`，第 `n + 1` 层由 `X × ℕ^ℕ` 中补集属于第 `n` 层的集合在 `X` 上的投影组成。
  第 `0` 层没有集合，只是为了让编号与正文一致。`IsPi1 n A` 说 `A` 的补集属于第 `n` 层，
  `IsDelta1 n A` 说两者都成立，`IsProjective A` 说 `A` 属于某个第 `n ≥ 1` 层。
* 定理 25.5 的三条和定理 25.7 只有陈述。正文所说的波兰空间写成带 `PolishSpace` 的拓扑空间。
* 定义 25.4：`ℕ^ℕ` 的每个射影子集 `A` 都使第 14 章的博弈 `G(A)` 是决定的（`AC.Ch14.IsDetermined`）。
* 定理 25.7 的结论中，Lebesgue 可测是第 0.6 节的 `AC.Sec06.IsLebesgueMeasurable`，Baire 性质是
  第 0.6 节的 `AC.Sec06.HasBaireProperty`，完全集性质是第 24 章的 `AC.Ch24.HasPerfectSetProperty`。
* 定理 25.8 只有陈述。Woodin 基数和可测基数是第 23 章的 `AC.Ch23.IsWoodin`（定义 23.5）和
  `AC.Ch23.IsMeasurable`（定义 23.2）。Woodin 基数与第 23 章一样取在 Mathlib 的 `ZFSet.{0}` 中；
  可测基数、实数集和策略是 Lean 最低一层的对象。陈述说的是 Lean 中造出的这些对象，不是 ZFC 中的
  可证性；Lean 中选择公理成立，所以陈述没有选择原理的前提。
-/

namespace AC.Ch25

universe u

open Set MeasureTheory
open AC.Sec06 (HasBaireProperty)
open AC.Ch24 (HasPerfectSetProperty)

/-! ## 定义 25.3 -/

/-- 定义 25.3（射影层级）：`IsSigma1 n A` 说 `A` 属于 `Σ¹_n`。`Σ¹_1` 由解析集组成，`Σ¹_(n+1)` 由
`X × ℕ^ℕ` 的 `Π¹_n` 子集在 `X` 上的投影组成；对全体拓扑空间同时递归定义。`n = 0` 时没有集合。 -/
def IsSigma1 : ℕ → ∀ {X : Type u} [TopologicalSpace X], Set X → Prop
  | 0, _, _, _ => False
  | 1, _, _, A => IsAnalytic A
  | n + 2, X, _, A => ∃ B : Set (X × (ℕ → ℕ)), IsSigma1 (n + 1) Bᶜ ∧ A = Prod.fst '' B

/-- 定义 25.3：`A` 属于 `Π¹_n`，即 `A` 的补集属于 `Σ¹_n`。 -/
def IsPi1 (n : ℕ) {X : Type u} [TopologicalSpace X] (A : Set X) : Prop := IsSigma1 n Aᶜ

/-- 定义 25.3：`A` 属于 `Δ¹_n = Σ¹_n ∩ Π¹_n`。 -/
def IsDelta1 (n : ℕ) {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  IsSigma1 n A ∧ IsPi1 n A

/-- 定义 25.3：`A` 是射影集，即属于某个 `Σ¹_n`，`n ≥ 1`。 -/
def IsProjective {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ n, 1 ≤ n ∧ IsSigma1 n A

/-- 定义 25.3：`Σ¹_1` 由解析集组成。 -/
theorem isSigma1_one_iff {X : Type u} [TopologicalSpace X] {A : Set X} :
    IsSigma1 1 A ↔ IsAnalytic A := Iff.rfl

/-- 定义 25.3：`Σ¹_(n+1)` 由 `X × ℕ^ℕ` 的 `Π¹_n` 子集在 `X` 上的投影组成（`n ≥ 1`）。 -/
theorem isSigma1_succ_iff {n : ℕ} (hn : 1 ≤ n) {X : Type u} [TopologicalSpace X] {A : Set X} :
    IsSigma1 (n + 1) A ↔ ∃ B : Set (X × (ℕ → ℕ)), IsPi1 n B ∧ A = Prod.fst '' B := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-! ## 定理 25.5 -/

/-- 定理 25.5 第 1 条的陈述：设 `X` 是波兰空间，`n ≥ 1`，则 `Σ¹_n ∪ Π¹_n ⊆ Δ¹_(n+1)`。 -/
def ProjectiveInclusion : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] (n : ℕ), 1 ≤ n →
    ∀ A : Set X, IsSigma1 n A ∨ IsPi1 n A → IsDelta1 (n + 1) A

/-- 定理 25.5 第 2 条的陈述：设可数选择公理成立，`n ≥ 1`。对波兰空间 `X`、`Y`，`Σ¹_n` 对可数并、
可数交、连续映射下的原像和像封闭；`Π¹_n` 对可数并、可数交和连续映射下的原像封闭；`X` 的 `Δ¹_n`
子集组成包含全部 Borel 集的 σ-代数（第 0.6 节的 `IsSigmaAlgebra`）。 -/
def ProjectiveClosure : Prop :=
  AC.CountableChoice.{u} → ∀ n : ℕ, 1 ≤ n →
    (∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] (A : ℕ → Set X),
      (∀ k, IsSigma1 n (A k)) → IsSigma1 n (⋃ k, A k) ∧ IsSigma1 n (⋂ k, A k)) ∧
    (∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] (A : ℕ → Set X),
      (∀ k, IsPi1 n (A k)) → IsPi1 n (⋃ k, A k) ∧ IsPi1 n (⋂ k, A k)) ∧
    (∀ (X Y : Type u) [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
      (f : X → Y), Continuous f →
        (∀ B : Set Y, IsSigma1 n B → IsSigma1 n (f ⁻¹' B)) ∧
        (∀ B : Set Y, IsPi1 n B → IsPi1 n (f ⁻¹' B)) ∧
        (∀ A : Set X, IsSigma1 n A → IsSigma1 n (f '' A))) ∧
    (∀ (X : Type u) [TopologicalSpace X] [PolishSpace X],
      AC.Sec06.IsSigmaAlgebra {A : Set X | IsDelta1 n A} ∧
        ∀ A : Set X, MeasurableSet[borel X] A → IsDelta1 n A)

/-- 定理 25.5 第 3 条的陈述：对每个 `n ≥ 1`，`Σ¹_n(ℕ^ℕ) ≠ Π¹_n(ℕ^ℕ)`。 -/
def ProjectiveStrict : Prop :=
  ∀ n : ℕ, 1 ≤ n → {A : Set (ℕ → ℕ) | IsSigma1 n A} ≠ {A | IsPi1 n A}

/-! ## 定义 25.4 与定理 25.7 -/

/-- 定义 25.4（射影决定性）：`ℕ^ℕ` 的每个射影子集 `A` 都是决定的，即在无穷博弈 `G(A)` 中总有一方
有必胜策略（第 14 章的 `AC.Ch14.IsDetermined`）。 -/
def ProjectiveDeterminacy : Prop :=
  ∀ A : Set (ℕ → ℕ), IsProjective A → AC.Ch14.IsDetermined A

/-- 定理 25.7 的陈述：设依赖选择公理和射影决定性成立。则 `ℝ` 的每个射影子集都是 Lebesgue 可测集，
有 Baire 性质，有完全集性质；`ℕ^ℕ` 的射影子集有 Baire 性质和完全集性质。 -/
def ProjectiveDeterminacyRegularity : Prop :=
  AC.DependentChoice.{0} → ProjectiveDeterminacy →
    (∀ A : Set ℝ, IsProjective A →
      AC.Sec06.IsLebesgueMeasurable A ∧ HasBaireProperty A ∧ HasPerfectSetProperty A) ∧
    (∀ A : Set (ℕ → ℕ), IsProjective A → HasBaireProperty A ∧ HasPerfectSetProperty A)

/-- 定理 25.8 的假设：有 `n` 个 Woodin 基数 `δ 0 < ⋯ < δ (n - 1)`（第 23 章），并且有一个可测基数
`κ` 大于它们。 -/
def WoodinsBelowMeasurable (n : ℕ) : Prop :=
  ∃ δ : Fin n → Cardinal.{0}, StrictMono δ ∧ (∀ i, AC.Ch23.IsWoodin (δ i)) ∧
    ∃ κ : Cardinal.{0}, AC.Ch23.IsMeasurable κ ∧ ∀ i, δ i < κ

/-- 定理 25.8（Martin、Steel）的陈述：设有 `n` 个 Woodin 基数，并且有一个可测基数大于它们，则
`ℕ^ℕ` 的每个 `Π¹_(n+1)` 子集都是决定的；对每个 `n` 都有这样的基数时，射影决定性成立。 -/
def LargeCardinalsDeterminacy : Prop :=
  (∀ n : ℕ, WoodinsBelowMeasurable n →
      ∀ A : Set (ℕ → ℕ), IsPi1 (n + 1) A → AC.Ch14.IsDetermined A) ∧
    ((∀ n : ℕ, WoodinsBelowMeasurable n) → ProjectiveDeterminacy)

end AC.Ch25
