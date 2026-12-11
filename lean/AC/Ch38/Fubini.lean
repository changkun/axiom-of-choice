import Mathlib.MeasureTheory.Measure.Prod
import AC.Sec06.Measure
import AC.Ch26.Applications
import AC.Ch26.Uniformization

/-!
# 平面上的良序（定理 38.3、38.4）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 直线上的 Lebesgue 外测度和 Lebesgue 可测集是第 0.6 节的 `AC.Sec06.lebesgueOuter` 和
  `AC.Sec06.IsLebesgueMeasurable`。"除一个零测集以外的每个 `y`"写成"不满足条件的 `y` 组成的集合
  外测度为 `0`"，与第 26 章相同。
* 本书的库没有平面上的 Lebesgue 测度 `m₂`，这里用 Mathlib 的：`ℝ × ℝ` 上的 `volume` 是两个
  `volume` 的乘积测度（`MeasureTheory.Measure.volume_eq_prod`），平面上的 Lebesgue 可测集是对它
  零测可测的集合 `NullMeasurableSet E volume`，即与某个 Borel 集只差一个零测集的集合。
* 竖直截线 `E_x` 是第 26 章的 `AC.Ch26.slice E x`，水平截线 `E^y` 是 `hslice E y`（例 38.3）。
* 设可数选择公理成立，第 0.6 节的 `m*` 与 Mathlib 的 `volume` 在 `ℝ` 的每个子集上相等
  （第 26 章的 `AC.Ch26.lebesgueOuter_eq_volume`），Lebesgue 可测集是对 `volume` 零测可测的集合
  （`AC.Ch26.nullMeasurableSet_of_isLebesgueMeasurable`）；反过来的 `isLebesgueMeasurable_of_nullMeasurableSet`
  在这里证明。
* 定理 38.3：引用 Mathlib 的 `MeasureTheory.Measure.measure_ae_null_of_prod_null` 和
  `MeasureTheory.Measure.measure_prod_null_of_ae_null`，水平截线由 `measurePreserving_swap` 化为竖直截线。
* 定理 38.4：照正文的证明。两种情形共同的一步（按水平线和按竖线各用一次定理 38.3 第 2 条）是
  `false_of_slices`。测度的计算只用第 0.6 节的定理 0.6.6（外测度的单调性、有限次可加性、单点和区间的外测度）；
  可数选择公理只用在定理 38.3 和第 26 章的 `nullMeasurableSet_of_isLebesgueMeasurable` 上。
* `countableChoice_holds`：可数选择公理在 `AC` 中可以证明，上面的证明不用它。
-/

namespace AC.Ch38

universe u v

open Set MeasureTheory
open AC.Sec06 (IsLebesgueMeasurable lebesgueOuter lebesgueOuter_mono lebesgueOuter_union_le
  lebesgueOuter_empty)
open AC.Ch26 (slice)
open scoped ENNReal

/-- 例 38.3：平面集合 `P` 的水平截线 `P^y = {x | (x, y) ∈ P}`。竖直截线 `P_x` 是第 26 章的 `slice P x`。 -/
def hslice {X : Type u} {Y : Type v} (P : Set (X × Y)) (y : Y) : Set X := {x | (x, y) ∈ P}

/-- 定理 38.3 的证明所用：设可数选择公理成立，对 Mathlib 的 `volume` 零测可测的实数集是第 0.6 节意义下的
Lebesgue 可测集：它是一个 Borel 集与一个零测集的并。第 26 章的 `nullMeasurableSet_of_isLebesgueMeasurable`
是反方向。 -/
theorem isLebesgueMeasurable_of_nullMeasurableSet (hCC : AC.CountableChoice.{0}) {A : Set ℝ}
    (hA : NullMeasurableSet A volume) : IsLebesgueMeasurable A := by
  obtain ⟨t, htA, ht, hae⟩ := hA.exists_measurable_subset_ae_eq
  have h0 : volume (A \ t) = 0 := (ae_eq_set.1 hae).2
  have hN : IsLebesgueMeasurable (A \ t) :=
    AC.Sec06.isLebesgueMeasurable_of_null (by rw [AC.Ch26.lebesgueOuter_eq_volume hCC, h0])
  have hA' : A = t ∪ (A \ t) := (union_sdiff_cancel htA).symm
  rw [hA']
  exact MeasurableSet.union (m := AC.Ch26.lebesgueSigma hCC)
    (AC.Ch26.isLebesgueMeasurable_of_measurableSet hCC ht) hN

/-- 定理 38.3 的证明所用：`ℝ` 的子集的外测度为 `0`，当且仅当它对 Mathlib 的 `volume` 是零测集（设可数选择
公理成立）。 -/
theorem lebesgueOuter_eq_zero_iff (hCC : AC.CountableChoice.{0}) (A : Set ℝ) :
    lebesgueOuter A = 0 ↔ volume A = 0 := by
  rw [AC.Ch26.lebesgueOuter_eq_volume hCC]

/-- 定理 38.3 第 1 条的竖直截线的情形：设可数选择公理成立，`E` 是平面上的 Lebesgue 可测集，则除一个零测集
以外的每个 `x`，`E_x` 是 Lebesgue 可测集。取 Borel 集 `t ⊆ E`，`E \ t` 是零测集；由 Mathlib 的
`measure_ae_null_of_prod_null`，除一个零测集以外，`E \ t` 的截线是零测集，这时 `E_x` 是 Borel 集 `t_x` 与零测集的并。 -/
theorem slice_measurable_ae (hCC : AC.CountableChoice.{0}) {E : Set (ℝ × ℝ)}
    (hE : NullMeasurableSet E volume) :
    lebesgueOuter {x | ¬ IsLebesgueMeasurable (slice E x)} = 0 := by
  obtain ⟨t, htE, ht, hae⟩ := hE.exists_measurable_subset_ae_eq
  have hD : (volume : Measure ℝ).prod volume (E \ t) = 0 := (ae_eq_set.1 hae).2
  have hnull := Measure.measure_ae_null_of_prod_null hD
  -- 除一个 `volume` 零测集以外，`(E \ t)_x` 是零测集。
  have hbad : volume {x | volume (Prod.mk x ⁻¹' (E \ t)) ≠ 0} = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hnull
    simpa using hnull
  rw [lebesgueOuter_eq_zero_iff hCC]
  refine measure_mono_null (fun x hx => ?_) hbad
  by_contra h0
  simp only [ne_eq, mem_ofPred_eq, not_not] at h0
  apply hx
  refine isLebesgueMeasurable_of_nullMeasurableSet hCC ?_
  -- `E_x = t_x ∪ (E \ t)_x`。
  have hsplit : slice E x = Prod.mk x ⁻¹' t ∪ Prod.mk x ⁻¹' (E \ t) := by
    ext y
    simp only [slice, mem_ofPred_eq, mem_union, mem_preimage, mem_sdiff]
    constructor
    · intro hy
      by_cases hyt : (x, y) ∈ t
      · exact Or.inl hyt
      · exact Or.inr ⟨hy, hyt⟩
    · rintro (hy | hy)
      · exact htE hy
      · exact hy.1
  rw [hsplit]
  exact (measurable_prodMk_left ht).nullMeasurableSet.union (NullMeasurableSet.of_null h0)

/-- 定理 38.3 第 2 条的竖直截线的情形：设可数选择公理成立，`E` 是平面上的 Lebesgue 可测集，则 `m₂(E) = 0`
当且仅当除一个零测集以外的每个 `x` 满足 `m(E_x) = 0`。从左到右是 Mathlib 的 `measure_ae_null_of_prod_null`；
从右到左取 Borel 集 `t ⊆ E`，它与 `E` 只差一个零测集，用 Mathlib 的 `measure_prod_null_of_ae_null`。 -/
theorem volume_eq_zero_iff_slice (hCC : AC.CountableChoice.{0}) {E : Set (ℝ × ℝ)}
    (hE : NullMeasurableSet E volume) :
    volume E = 0 ↔ lebesgueOuter {x | lebesgueOuter (slice E x) ≠ 0} = 0 := by
  -- 两边都化成 Mathlib 的 `volume`。
  have hset : {x | lebesgueOuter (slice E x) ≠ 0} = {x | volume (Prod.mk x ⁻¹' E) ≠ 0} := by
    ext x
    simp only [mem_ofPred_eq, ne_eq, lebesgueOuter_eq_zero_iff hCC]
    rfl
  rw [hset, lebesgueOuter_eq_zero_iff hCC, Measure.volume_eq_prod]
  constructor
  · intro h
    have hnull := Measure.measure_ae_null_of_prod_null h
    rw [Filter.EventuallyEq, ae_iff] at hnull
    simpa using hnull
  · intro h
    obtain ⟨t, htE, ht, hae⟩ := hE.exists_measurable_subset_ae_eq
    rw [Measure.volume_eq_prod] at hae
    rw [← measure_congr hae]
    refine Measure.measure_prod_null_of_ae_null ht ?_
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx => ?_) h
    simp only [mem_ofPred_eq, Pi.zero_apply] at hx ⊢
    intro h0
    exact hx (measure_mono_null (preimage_mono htE) h0)

/-- 定理 38.3 的证明所用：`E` 的水平截线 `E^y` 就是 `E` 在 `(x, y) ↦ (y, x)` 下的原像的竖直截线。 -/
theorem hslice_eq_slice_swap (E : Set (ℝ × ℝ)) (y : ℝ) :
    hslice E y = slice (Prod.swap ⁻¹' E) y := rfl

/-- 定理 38.3 的证明所用：交换两个坐标保持平面上的 Lebesgue 可测性和 `m₂`（Mathlib 的 `measurePreserving_swap`）。 -/
theorem swap_nullMeasurableSet {E : Set (ℝ × ℝ)} (hE : NullMeasurableSet E volume) :
    NullMeasurableSet (Prod.swap ⁻¹' E) volume ∧ volume (Prod.swap ⁻¹' E) = volume E := by
  have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  exact ⟨hE.preimage hmp.quasiMeasurePreserving, hmp.measure_preimage hE⟩

/-- 定理 38.3 第 1 条（零测集的 Fubini 定理）：设可数选择公理成立，`E ⊆ ℝ²` 是 Lebesgue 可测集。则除一个
零测集以外的每个 `y`，`E^y` 是 Lebesgue 可测集；除一个零测集以外的每个 `x`，`E_x` 是 Lebesgue 可测集。 -/
theorem fubini_measurable (hCC : AC.CountableChoice.{0}) {E : Set (ℝ × ℝ)}
    (hE : NullMeasurableSet E volume) :
    lebesgueOuter {y | ¬ IsLebesgueMeasurable (hslice E y)} = 0 ∧
      lebesgueOuter {x | ¬ IsLebesgueMeasurable (slice E x)} = 0 := by
  refine ⟨?_, slice_measurable_ae hCC hE⟩
  simp only [hslice_eq_slice_swap]
  exact slice_measurable_ae hCC (swap_nullMeasurableSet hE).1

/-- 定理 38.3 第 2 条（零测集的 Fubini 定理）：设可数选择公理成立，`E ⊆ ℝ²` 是 Lebesgue 可测集。则
`m₂(E) = 0`，当且仅当除一个零测集以外的每个 `y` 满足 `m(E^y) = 0`，当且仅当除一个零测集以外的每个 `x`
满足 `m(E_x) = 0`。 -/
theorem fubini_null (hCC : AC.CountableChoice.{0}) {E : Set (ℝ × ℝ)}
    (hE : NullMeasurableSet E volume) :
    (volume E = 0 ↔ lebesgueOuter {y | lebesgueOuter (hslice E y) ≠ 0} = 0) ∧
      (volume E = 0 ↔ lebesgueOuter {x | lebesgueOuter (slice E x) ≠ 0} = 0) := by
  refine ⟨?_, volume_eq_zero_iff_slice hCC hE⟩
  rw [← (swap_nullMeasurableSet hE).2]
  simp only [hslice_eq_slice_swap]
  exact volume_eq_zero_iff_slice hCC (swap_nullMeasurableSet hE).1

/-! ## 定理 38.4 -/

/-- 定理 38.4 的证明所用：外测度不为 `0` 的集合非空。 -/
theorem nonempty_of_lebesgueOuter_ne_zero {A : Set ℝ} (h : lebesgueOuter A ≠ 0) : A.Nonempty := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact absurd lebesgueOuter_empty h
  · exact hne

/-- 定理 38.4 的证明所用：两个外测度为 `0` 的集合 `N`、`N'` 从 `A` 中去掉，外测度不减少（有限次可加性）。 -/
theorem lebesgueOuter_le_diff {A N N' : Set ℝ} (hN : lebesgueOuter N = 0)
    (hN' : lebesgueOuter N' = 0) : lebesgueOuter A ≤ lebesgueOuter (A \ (N ∪ N')) := by
  calc lebesgueOuter A ≤ lebesgueOuter ((A \ (N ∪ N')) ∪ (N ∪ N')) :=
        lebesgueOuter_mono fun x hx => by
          by_cases h : x ∈ N ∪ N'
          · exact Or.inr h
          · exact Or.inl ⟨hx, h⟩
    _ ≤ lebesgueOuter (A \ (N ∪ N')) + lebesgueOuter (N ∪ N') := lebesgueOuter_union_le _ _
    _ ≤ lebesgueOuter (A \ (N ∪ N')) + (lebesgueOuter N + lebesgueOuter N') :=
        add_le_add le_rfl (lebesgueOuter_union_le _ _)
    _ = lebesgueOuter (A \ (N ∪ N')) := by rw [hN, hN', add_zero, add_zero]

/-- 定理 38.4 的证明中两种情形共同的一步：设可数选择公理成立，`E` 是平面上的 Lebesgue 可测集，`N` 是零测集，
`A` 的外测度不为 `0`。如果 `y ∉ N` 时 `m(E^y) = 0`，并且 `x ∈ A \ N` 时 `m*(E_x) ≥ m*(A)`，那么矛盾。
按水平线看，由定理 38.3 第 2 条 `m₂(E) = 0`；按竖线看，有零测集 `N₂`，`x ∉ N₂` 时 `m(E_x) = 0`；
`A \ (N ∪ N₂)` 的外测度不小于 `m*(A)`，从中取一点 `x`。 -/
theorem false_of_slices (hCC : AC.CountableChoice.{0}) {E : Set (ℝ × ℝ)}
    (hE : NullMeasurableSet E volume) {A N : Set ℝ} (hN : lebesgueOuter N = 0)
    (hA : lebesgueOuter A ≠ 0) (hh : ∀ y, y ∉ N → lebesgueOuter (hslice E y) = 0)
    (hv : ∀ x ∈ A, x ∉ N → lebesgueOuter A ≤ lebesgueOuter (slice E x)) : False := by
  -- 按水平线看：除 `N` 以外每个 `E^y` 都是零测集，所以 `m₂(E) = 0`。
  have h1 : lebesgueOuter {y | lebesgueOuter (hslice E y) ≠ 0} = 0 :=
    le_antisymm ((lebesgueOuter_mono fun y (hy : lebesgueOuter (hslice E y) ≠ 0) =>
      by_contra fun hyN => hy (hh y hyN)).trans hN.le) zero_le
  have hE0 : volume E = 0 := (fubini_null hCC hE).1.2 h1
  -- 按竖线看：有零测集 `N₂`，`x ∉ N₂` 时 `m(E_x) = 0`。
  have hN2 := (fubini_null hCC hE).2.1 hE0
  set N2 := {x | lebesgueOuter (slice E x) ≠ 0}
  -- `A \ (N ∪ N₂)` 的外测度不为 `0`，取其中一点 `x`。
  have hle := lebesgueOuter_le_diff (A := A) hN hN2
  obtain ⟨x, hxA, hxN⟩ := nonempty_of_lebesgueOuter_ne_zero fun h0 =>
    hA (le_antisymm (hle.trans h0.le) zero_le)
  have hx0 : lebesgueOuter (slice E x) = 0 := by_contra fun h => hxN (Or.inr h)
  have hx := hv x hxA fun h => hxN (Or.inl h)
  rw [hx0] at hx
  exact hA (le_antisymm hx zero_le)

/-- 定理 38.4（实数的良序在平面上不可测）：设可数选择公理成立，`r` 是区间 `[0, 1]` 上的良序（`r a b` 读作
`a ≺ b`）。则 `W = {(x, y) ∈ [0, 1]² | x ≺ y}` 不是 `ℝ²` 的 Lebesgue 可测集。 -/
theorem not_nullMeasurableSet_wellOrder (hCC : AC.CountableChoice.{0})
    (r : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 → Prop) [IsWellOrder (Icc (0 : ℝ) 1) r] :
    ¬ NullMeasurableSet
      {p : ℝ × ℝ | ∃ (h₁ : p.1 ∈ Icc (0 : ℝ) 1) (h₂ : p.2 ∈ Icc (0 : ℝ) 1), r ⟨p.1, h₁⟩ ⟨p.2, h₂⟩}
      volume := by
  intro hW
  set W : Set (ℝ × ℝ) :=
    {p | ∃ (h₁ : p.1 ∈ Icc (0 : ℝ) 1) (h₂ : p.2 ∈ Icc (0 : ℝ) 1), r ⟨p.1, h₁⟩ ⟨p.2, h₂⟩} with hWdef
  have hwf : WellFounded r := IsWellOrder.wf
  -- `I(y) = W^y` 是排在 `y` 前面的点；单元素集是零测集；`m*([0, 1]) = 1`。
  have hpt : ∀ x : ℝ, lebesgueOuter {x} = 0 := fun x =>
    AC.Sec06.lebesgueOuter_countable (countable_singleton x)
  have hI1 : lebesgueOuter (Icc (0 : ℝ) 1) ≠ 0 := by
    rw [(AC.Sec06.lebesgueOuter_Ico_Icc zero_le_one).2]
    simp
  have hsliceI : ∀ y, y ∉ Icc (0 : ℝ) 1 → hslice W y = ∅ := by
    intro y hy
    ext x
    simp only [hslice, hWdef, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨-, h₂, -⟩
    exact hy h₂
  -- `[0, 1] ⊆ W_x ∪ I(x) ∪ {x}`：由三分律，`z ∈ [0, 1]` 排在 `x` 后面、等于 `x` 或排在 `x` 前面。
  have hcover : ∀ (S : Set ℝ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1), x ∈ S → S ⊆ Icc (0 : ℝ) 1 →
      S ⊆ slice (W ∩ S ×ˢ S) x ∪ (hslice W x ∪ {x}) := by
    intro S x hx hxS hS z hz
    rcases trichotomous_of r ⟨x, hx⟩ ⟨z, hS hz⟩ with h | h | h
    · exact Or.inl ⟨⟨hx, hS hz, h⟩, hxS, hz⟩
    · exact Or.inr (Or.inr (congrArg Subtype.val h).symm)
    · exact Or.inr (Or.inl ⟨hS hz, hx, h⟩)
  -- `m*(S) ≤ m*(E_x)`，只要 `I(x)` 是零测集。
  have hvert : ∀ (S : Set ℝ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1), x ∈ S → S ⊆ Icc (0 : ℝ) 1 →
      lebesgueOuter (hslice W x) = 0 → lebesgueOuter S ≤ lebesgueOuter (slice (W ∩ S ×ˢ S) x) := by
    intro S x hx hxS hS h0
    calc lebesgueOuter S ≤ lebesgueOuter (slice (W ∩ S ×ˢ S) x ∪ (hslice W x ∪ {x})) :=
          lebesgueOuter_mono (hcover S x hx hxS hS)
      _ ≤ lebesgueOuter (slice (W ∩ S ×ˢ S) x) + (lebesgueOuter (hslice W x) + lebesgueOuter {x}) :=
          (lebesgueOuter_union_le _ _).trans (add_le_add le_rfl (lebesgueOuter_union_le _ _))
      _ = lebesgueOuter (slice (W ∩ S ×ˢ S) x) := by rw [h0, hpt, add_zero, add_zero]
  -- 由定理 38.3 第 1 条，使 `I(y)` 不可测的 `y` 组成零测集 `N₀`。
  set N0 := {y | ¬ IsLebesgueMeasurable (hslice W y)} with hN0def
  have hN0 : lebesgueOuter N0 = 0 := (fubini_measurable hCC hW).1
  by_cases hcase : ∀ y ∈ Icc (0 : ℝ) 1, y ∉ N0 → lebesgueOuter (hslice W y) = 0
  · -- 情形一：每个 `y ∈ G = [0, 1] \ N₀` 都满足 `m(I(y)) = 0`。取 `A = [0, 1]`，`E = W`。
    have hWI : W ∩ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 = W := by
      refine inter_eq_left.2 fun p hp => ?_
      obtain ⟨h₁, h₂, -⟩ := hp
      exact ⟨h₁, h₂⟩
    refine false_of_slices hCC hW hN0 hI1 (fun y hy => ?_) (fun x hx hxN => ?_)
    · by_cases hyI : y ∈ Icc (0 : ℝ) 1
      · exact hcase y hyI hy
      · rw [hsliceI y hyI, lebesgueOuter_empty]
    · have := hvert (Icc (0 : ℝ) 1) x hx hx subset_rfl (hcase x hx hxN)
      rwa [hWI] at this
  · -- 情形二：有 `y ∈ G` 使 `m(I(y)) > 0`。取这样的 `y` 中排在最前的一个 `y*`。
    push Not at hcase
    obtain ⟨y₀, hy₀I, hy₀N, hy₀⟩ := hcase
    obtain ⟨a, ⟨haN, hapos⟩, hmin⟩ := hwf.has_min
      {a : Icc (0 : ℝ) 1 | a.1 ∉ N0 ∧ lebesgueOuter (hslice W a.1) ≠ 0} ⟨⟨y₀, hy₀I⟩, hy₀N, hy₀⟩
    -- `x ∈ G` 并且 `x ≺ y*` 时，`m(I(x)) = 0`。
    have hsmall : ∀ b : Icc (0 : ℝ) 1, b.1 ∉ N0 → r b a → lebesgueOuter (hslice W b.1) = 0 :=
      fun b hbN hba => by_contra fun h => hmin b ⟨hbN, h⟩ hba
    -- `I* = I(y*)` 可测，`E = W ∩ (I* × I*)` 可测。
    set Istar := hslice W a.1 with hIstar
    have hIm : IsLebesgueMeasurable Istar := by
      by_contra h
      exact haN h
    have hInm : NullMeasurableSet Istar volume :=
      AC.Ch26.nullMeasurableSet_of_isLebesgueMeasurable hCC hIm
    have hE : NullMeasurableSet (W ∩ Istar ×ˢ Istar) volume := by
      refine hW.inter ?_
      rw [Measure.volume_eq_prod]
      exact hInm.prod hInm
    have hIsub : Istar ⊆ Icc (0 : ℝ) 1 := fun x hx => hx.1
    refine false_of_slices hCC hE hN0 hapos (fun y hy => ?_) (fun x hx hxN => ?_)
    · -- 按水平线看：`y ∈ I*` 时 `E^y ⊆ I(y)`，`m(I(y)) = 0`；`y ∉ I*` 时 `E^y = ∅`。
      by_cases hyI : y ∈ Istar
      · obtain ⟨hy₁, ha₁, hya⟩ := hyI
        refine le_antisymm ?_ zero_le
        calc lebesgueOuter (hslice (W ∩ Istar ×ˢ Istar) y) ≤ lebesgueOuter (hslice W y) :=
              lebesgueOuter_mono fun x hx => hx.1
          _ = 0 := hsmall ⟨y, hy₁⟩ hy (by convert hya)
      · have : hslice (W ∩ Istar ×ˢ Istar) y = ∅ := by
          ext x
          simp only [hslice, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_empty_iff_false, iff_false]
          rintro ⟨-, -, hy'⟩
          exact hyI hy'
        rw [this, lebesgueOuter_empty]
    · -- 按竖线看：`x ∈ I* ∩ G` 时 `I(x)` 是零测集，`m*(E_x) ≥ m*(I*)`。
      obtain ⟨hx₁, ha₁, hxa⟩ := id hx
      exact hvert Istar x hx₁ hx hIsub (hsmall ⟨x, hx₁⟩ hxN (by convert hxa))

/-- 定理 38.3、38.4 之后：可数选择公理在 `AC` 中可以证明，Lean 内置的选择公理直接给出选择函数
（`Set.Nonempty.some`）。所以定理 38.3、38.4 不靠假设也成立；上面的证明不用这个声明。 -/
theorem countableChoice_holds : AC.CountableChoice.{0} :=
  fun _ hS => ⟨fun n => (hS n).some, fun n => (hS n).some_mem⟩

end AC.Ch38
