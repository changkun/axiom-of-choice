import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import AC.Ch19.OmegaOne
import AC.Ch16.Hierarchy
import AC.Ch23.Universe
import AC.Ch38.WellOrder

/-!
# 不可达基数和可构造宇宙中的不可达基数（定义 19.3，定理 19.3、19.4，推论 19.2，命题 19.3 第 3 条）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 定义 19.3 照正文不用选择公理的说法写出：`κ` 是强极限基数，当且仅当对每个 `λ < κ`，`𝒫(λ)`
  （`Set (Set.Iio λ)`）与某个 `μ < κ` 等势；正则是本章的 `IsRegular`，阿列夫是第 5 章的初始序数
  `AC.Ch05.IsInitialOrdinal`，`ω_ (α + 1)` 是第 5 章的阿列夫 `ω_{α+1}`。有选择公理时它们就是 Mathlib 的
  `Cardinal.IsInaccessible` 等，第 23 章用的是后者。
* "在 `𝐋` 中"的说法与第 23 章对 `HOD` 的写法相同：`𝐋` 是第 16 章的 `AC.Ch16.Constructible`，它是 Mathlib 的
  `ZFSet` 的子集，`ZFSet` 是 Lean 中造出的那一个集合论模型；序数 `κ` 在其中是 `κ.toZFSet`，函数是有序对的集合，
  双射是第 23 章的 `AC.Ch23.IsBijection`。定义 19.1 至 19.3 相对于 `𝐋`：函数、双射和 `λ` 的子集都取 `𝐋` 中的，
  `𝐋` 中的 `𝒫(λ)` 是 `λ` 的可构造子集组成的集合。正则写成"`𝐋` 中没有从某个 `β < κ` 到 `κ` 的严格递增函数，
  它的值在 `κ` 中无界"：这样的函数就是 `β` 到它的值域的序同构，值域是序型为 `β` 的共尾子集。
* 定理 19.3、19.4 和推论 19.2 的后一半只写陈述。`V` 一边的假设用 Lean 的类型（`Ordinal`、`ℝ`）写出，
  与第 16、23 章相同。推论 19.2 的前一半是第 38 章的定理 38.2；`perfectSetInaccessibleInL_of_omegaOne`
  照正文由定理 19.3 第 2 条的陈述推出后一半。
* 命题 19.3 第 3 条：照正文。不可达基数对定义 19.3 和第 23 章所用的 Mathlib 的 `Cardinal.IsInaccessible` 各陈述
  一次。可测基数是第 23 章的 `AC.Ch23.IsMeasurable`，它正则是定理 23.4 的
  `AC.Ch23.IsMeasurable.isRegular`（Mathlib 的 `Cardinal.IsRegular`）；`isRegular_ord_of_isRegular` 把它换成
  本章的正则：序型小于 `κ` 的共尾子集的基数小于 `κ`，这与 Mathlib 的共尾度 `Order.cof_le` 矛盾。
-/

namespace AC.Ch19

universe u

open Ordinal Set AC.Ch16

/-! ## 定义 19.3 -/

/-- 定义 19.3 第 1 条：`κ` 是强极限基数：对每个 `λ < κ`，`𝒫(λ)` 可以良序化，并且它的基数小于 `κ`，
即 `𝒫(λ)` 与某个 `μ < κ` 等势。 -/
def IsStrongLimit (κ : Ordinal.{u}) : Prop :=
  ∀ l < κ, ∃ μ < κ, Nonempty (Set (Set.Iio l) ≃ Set.Iio μ)

/-- 定义 19.3 第 2 条：`κ` 是不可达基数：不可数的阿列夫，正则，并且是强极限基数。 -/
def IsInaccessible (κ : Ordinal.{u}) : Prop :=
  ω < κ ∧ Ch05.IsInitialOrdinal κ ∧ IsRegular κ ∧ IsStrongLimit κ

/-- 定义 19.3 第 3 条：`κ` 是弱不可达基数：不可数的阿列夫，正则，不等于任何 `ω_{α+1}`。 -/
def IsWeaklyInaccessible (κ : Ordinal.{u}) : Prop :=
  ω < κ ∧ Ch05.IsInitialOrdinal κ ∧ IsRegular κ ∧ ∀ α : Ordinal.{u}, κ ≠ ω_ (α + 1)

/-! ## 在 𝐋 中 -/

/-- 定理 19.3 所用：序数 `κ` 在 `𝐋` 中是初始序数（定义 5.9 相对于 `𝐋`）：`𝐋` 中没有从更小的序数到 `κ` 的双射。 -/
def IsLInitial (κ : Ordinal.{u}) : Prop :=
  ∀ β < κ, ∀ f : ZFSet.{u}, f ∈ Constructible → ¬ Ch23.IsBijection f β.toZFSet κ.toZFSet

/-- 定理 19.3 所用：`κ` 在 `𝐋` 中是正则的（定义 19.2 相对于 `𝐋`）：`𝐋` 中没有 `κ` 的序型小于 `κ` 的共尾子集，
即 `𝐋` 中没有从某个 `β < κ` 到 `κ` 的严格递增函数 `f`，它的值在 `κ` 中无界。 -/
def IsLRegular (κ : Ordinal.{u}) : Prop :=
  ¬ ∃ β < κ, ∃ f : ZFSet.{u}, f ∈ Constructible ∧ f ∈ ZFSet.funs β.toZFSet κ.toZFSet ∧
    (∀ a b ξ ζ : Ordinal.{u}, ZFSet.pair a.toZFSet ξ.toZFSet ∈ f → ZFSet.pair b.toZFSet ζ.toZFSet ∈ f →
      a < b → ξ < ζ) ∧
    ∀ γ < κ, ∃ a ξ : Ordinal.{u}, γ ≤ ξ ∧ ZFSet.pair a.toZFSet ξ.toZFSet ∈ f

/-- 定理 19.3 所用：`κ` 在 `𝐋` 中是强极限基数（定义 19.3 第 1 条相对于 `𝐋`）：对每个 `λ < κ`，`𝐋` 中的
`𝒫(λ)`，即 `λ` 的可构造子集组成的集合，与某个 `μ < κ` 之间有 `𝐋` 中的双射。 -/
def IsLStrongLimit (κ : Ordinal.{u}) : Prop :=
  ∀ l < κ, ∃ μ < κ, ∃ f : ZFSet.{u}, f ∈ Constructible ∧
    Ch23.IsBijection f μ.toZFSet ((ZFSet.powerset l.toZFSet).sep fun X => X ∈ Constructible)

/-- 定理 19.3 所用：`κ` 在 `𝐋` 中是不可达基数（定义 19.3 第 2 条相对于 `𝐋`）：`κ > ω`，并且在 `𝐋` 中
`κ` 是初始序数、正则、强极限基数。 -/
def IsLInaccessible (κ : Ordinal.{u}) : Prop :=
  ω < κ ∧ IsLInitial κ ∧ IsLRegular κ ∧ IsLStrongLimit κ

/-! ## 定理 19.3 -/

/-- 定理 19.3 第 1 条的陈述：弱不可达基数在 `𝐋` 中是不可达基数。只有陈述，没有证明。 -/
def WeaklyInaccessibleInL : Prop :=
  ∀ κ : Ordinal.{u}, IsWeaklyInaccessible κ → IsLInaccessible κ

/-- 定理 19.3 第 2 条的陈述：设 `ω₁` 是正则基数，并且不存在从 `ω₁` 到 `ℝ` 的单射。则 `ω₁` 在 `𝐋` 中是不可达
基数。只有陈述，没有证明。 -/
def OmegaOneInaccessibleInL : Prop :=
  IsRegular Ch20.omega1 → IsEmpty (Set.Iio Ch20.omega1 ↪ ℝ) → IsLInaccessible.{0} Ch20.omega1

/-! ## 推论 19.2 -/

/-- 推论 19.2 前一半：设 `ℝ` 的每个不可数子集都包含非空的完全集。则不存在从 `ω₁` 到 `ℝ` 的单射。这是第 38 章的
定理 38.2（`AC.Ch38.no_omegaOne_of_perfectSubsets`，那里 `ω₁` 是 Mathlib 的 `ω₁`，由第 20 章的
`AC.Ch20.omega1_eq` 与这里的相同）。 -/
theorem no_omega1_embedding_real_of_perfectSubsets
    (h : ∀ B : Set ℝ, ¬ Sec05.IsCountable B → ∃ P ⊆ B, P.Nonempty ∧ Sec06.IsPerfectSet P) :
    IsEmpty (Set.Iio Ch20.omega1 ↪ ℝ) := by
  rw [Ch20.omega1_eq]
  exact not_nonempty_iff.1 (Ch38.no_omegaOne_of_perfectSubsets h).1

/-- 推论 19.2 后一半的陈述：设 `ω₁` 是正则基数，并且 `ℝ` 的每个不可数子集都包含非空的完全集。则 `ω₁` 在 `𝐋`
中是不可达基数。只有陈述，没有证明。 -/
def PerfectSetInaccessibleInL : Prop :=
  IsRegular Ch20.omega1 →
    (∀ B : Set ℝ, ¬ Sec05.IsCountable B → ∃ P ⊆ B, P.Nonempty ∧ Sec06.IsPerfectSet P) →
      IsLInaccessible.{0} Ch20.omega1

/-- 推论 19.2 后一半由定理 19.3 第 2 条推出：以定理 19.3 第 2 条的陈述为假设，照正文用前一半。 -/
theorem perfectSetInaccessibleInL_of_omegaOne (h : OmegaOneInaccessibleInL) :
    PerfectSetInaccessibleInL :=
  fun hreg hP => h hreg (no_omega1_embedding_real_of_perfectSubsets hP)

/-! ## 定理 19.4 -/

/-- 定理 19.4（Shelah）的陈述：设可数选择公理成立，并且每个实数集都 Lebesgue 可测（第 0.6 节的
`IsLebesgueMeasurable`）。则 `ω₁` 在 `𝐋` 中是不可达基数。只有陈述，没有证明。 -/
def MeasurableInaccessibleInL : Prop :=
  CountableChoice.{0} → (∀ B : Set ℝ, Sec06.IsLebesgueMeasurable B) → IsLInaccessible.{0} Ch20.omega1

/-! ## 命题 19.3 第 3 条 -/

/-- 命题 19.3 第 3 条的证明所用：Mathlib 意义下的正则基数 `κ`（共尾度等于 `κ`）在定义 19.2 的意义下也是正则的。
设 `κ` 有序型 `β < κ` 的共尾子集 `X`，则 `X` 的基数是 `β` 的基数，小于 `κ`，而 Mathlib 的 `Order.cof_le` 说共尾
子集的基数不小于共尾度。 -/
theorem isRegular_ord_of_isRegular {κ : Cardinal.{u}} (h : κ.IsRegular) : IsRegular κ.ord := by
  refine ⟨hasCofinalOfType_self _, fun β ⟨X, hX, ⟨e⟩⟩ => not_lt.1 fun hβ => ?_⟩
  have h1 : Order.cof (Set.Iio κ.ord) ≤ Cardinal.mk X := Order.cof_le hX
  rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, ← Cardinal.mk_congr e.toEquiv,
    Cardinal.mk_Iio_ordinal, Cardinal.lift_le] at h1
  exact absurd (h.le_cof_ord.trans h1) (not_le.2 (Cardinal.lt_ord.1 hβ))

/-- 命题 19.3 第 3 条的证明所用：设每个不可数的阿列夫都是奇异基数。则没有不可数的 Mathlib 意义下的正则基数：
`κ.ord` 是不可数的初始序数，由 `isRegular_ord_of_isRegular` 在定义 19.2 的意义下正则。 -/
theorem not_isRegular_of_allSingular
    (h : ∀ κ : Ordinal.{u}, ω < κ → Ch05.IsInitialOrdinal κ → IsSingular κ) {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 < κ) : ¬ κ.IsRegular := fun hreg => by
  have hω : (ω : Ordinal.{u}) < κ.ord := Cardinal.lt_ord.2 (by rw [Ordinal.card_omega0]; exact hκ)
  have hini : Ch05.IsInitialOrdinal κ.ord := (Ch05.isInitialOrdinal_iff _).2 (Ordinal.isInitial_ord κ)
  exact not_isSingular_of_isRegular (isRegular_ord_of_isRegular hreg) (h _ hω hini)

/-- 命题 19.3 第 3 条：设每个不可数的阿列夫都是奇异基数。则不存在不可达基数，也不存在可测基数。不可达基数
按定义是正则的，定义 19.3 的说法和第 23 章所用的 Mathlib 的 `Cardinal.IsInaccessible` 都是这样；由定理 23.4，
可测基数也是正则的。 -/
theorem no_inaccessible_measurable_of_allSingular
    (h : ∀ κ : Ordinal.{u}, ω < κ → Ch05.IsInitialOrdinal κ → IsSingular κ) :
    (∀ κ : Ordinal.{u}, ¬ IsInaccessible κ) ∧ (∀ κ : Cardinal.{u}, ¬ κ.IsInaccessible) ∧
      ∀ κ : Cardinal.{u}, ¬ Ch23.IsMeasurable κ :=
  ⟨fun κ ⟨hω, hini, hreg, _⟩ => not_isSingular_of_isRegular hreg (h κ hω hini),
    fun _ hκ => not_isRegular_of_allSingular h hκ.aleph0_lt hκ.isRegular,
    fun _ hκ => not_isRegular_of_allSingular h hκ.1 hκ.isRegular⟩

end AC.Ch19
