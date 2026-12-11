import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.PiL2
import AC.Sec06.Measure
import AC.Ch26.Selection
import AC.Ch26.Descriptive

/-!
# 应用：Filippov 引理、可测的决策规则、Aumann 积分（引理 26.1，命题 26.2，定义 26.3，命题 26.3）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* `ℝⁿ` 是 `EuclideanSpace ℝ (Fin n)`，与第 11 章相同，`‖y‖` 是它的范数，即长度。
* Lebesgue 可测集是第 0.6 节的 `AC.Sec06.IsLebesgueMeasurable`，Lebesgue 外测度是 `AC.Sec06.lebesgueOuter`；
  "对几乎每个 `t ∈ E` 成立"写成"不成立的 `t ∈ E` 组成的集合外测度为 `0`"。
* Lebesgue 积分用 Mathlib 的积分：可积是 `IntegrableOn`，积分是 `∫ t in Icc 0 1, f t`，它们对 Mathlib 的
  Lebesgue 测度 `volume` 定义，取值在 `ℝⁿ` 中的函数的积分就是按坐标的积分。设可数选择公理成立时，
  `volume` 与 `lebesgueOuter` 在每个集合上相等（`lebesgueOuter_eq_volume`），第 0.6 节意义下 Lebesgue
  可测的集合是 Mathlib 意义下关于 `volume` 零测可测的集合（`nullMeasurableSet_of_isLebesgueMeasurable`）。
* 定义在区间 `[a, b]` 上的函数写成定义在 `ℝ` 上的函数，只用它在区间上的值。
* 引理 26.1 照正文的证明思路证明，命题 26.3 照正文证明。两者以可数选择公理 `CountableChoice.{0}` 为
  假设，用在 Lebesgue 测度的理论中：由第 0.6 节的定理 0.6.7（`lebesgue_sigmaAlgebra_measure`）得到
  Lebesgue 可测集组成的 σ-代数 `lebesgueSigma`，把定理 26.7 用于它；命题 26.3 还由第 0.6 节的外测度的
  可数次可加性把它与 Mathlib 的 `volume` 联系起来。
* 引理 26.1 的证明与思路有三处不同：开集写成一列闭集 `C_k` 的并（Mathlib 的
  `IsOpen.exists_iUnion_isClosed`），不用闭球；紧集 `U ∩ C_k` 的可数稠密子集由 Mathlib 的
  `IsSeparable.exists_countable_dense_subset` 取出，正文给出一条规则；在 `E` 之外令 `F(t) = U`，
  把定理 26.7 用于整个 `ℝ`，正文在 `E` 之外令 `u` 取一个固定的点。`x'` 是 Mathlib 的 `deriv x`，它的
  Borel 可测性是 Mathlib 的 `measurable_deriv`。
* 命题 26.2 只有陈述。普遍可测是 `IsUniversallyMeasurable`，决策规则是 `IsDecisionRule`，
  最优的代价 `g*` 是 `optimalCost`。
-/

namespace AC.Ch26

universe u

open Set MeasureTheory Filter
open AC.Sec06 (IsLebesgueMeasurable lebesgueOuter)
open scoped ENNReal

/-! ## Lebesgue 测度与 Mathlib 的 `volume` -/

/-- 26.6 节：设可数选择公理成立，Lebesgue 可测集组成 `ℝ` 上的 σ-代数（定理 0.6.7 第 2 条）。 -/
@[instance_reducible]
def lebesgueSigma (hCC : AC.CountableChoice.{0}) : MeasurableSpace ℝ where
  MeasurableSet' := IsLebesgueMeasurable
  measurableSet_empty := (AC.Sec06.lebesgue_sigmaAlgebra_measure hCC).1.1
  measurableSet_compl := (AC.Sec06.lebesgue_sigmaAlgebra_measure hCC).1.2.1
  measurableSet_iUnion := (AC.Sec06.lebesgue_sigmaAlgebra_measure hCC).1.2.2

/-- 26.6 节：设可数选择公理成立，Borel 集是 Lebesgue 可测集（定理 0.6.7 第 2 条）。 -/
theorem isLebesgueMeasurable_of_measurableSet (hCC : AC.CountableChoice.{0}) {A : Set ℝ}
    (hA : MeasurableSet A) : IsLebesgueMeasurable A := by
  rw [BorelSpace.measurable_eq (α := ℝ)] at hA
  exact (AC.Sec06.lebesgue_sigmaAlgebra_measure hCC).2.1 A hA

/-- 26.6 节：设可数选择公理成立，则 `m*(A) ≤ volume A`。Mathlib 的 `volume` 在 `A` 上的值是覆盖 `A` 的
可数多个集合 `s_i` 的 `length s_i` 之和的下确界，`length s` 是包含 `s` 的区间 `(a, b]` 的长度的下确界；
`m*` 对可数并次可加（第 0.6 节，用到假设），并且 `m*((a, b]) ≤ b - a`。 -/
theorem lebesgueOuter_le_volume (hCC : AC.CountableChoice.{0}) (A : Set ℝ) :
    lebesgueOuter A ≤ volume A := by
  have hle : AC.Sec06.lebesgueOuterMeasure hCC ≤ StieltjesFunction.id.outer := by
    refine OuterMeasure.le_ofFunction.2 fun s => ?_
    rw [StieltjesFunction.length_eq]
    refine le_iInf fun a => le_iInf fun b => le_iInf fun hs => ?_
    have hs' : s ⊆ Ioc a b := fun x hx => hs ⟨hx, fun h => not_isBot x h⟩
    show lebesgueOuter s ≤ _
    rcases le_or_gt a b with hab | hab
    · calc lebesgueOuter s ≤ lebesgueOuter (Icc a b) :=
            AC.Sec06.lebesgueOuter_mono (hs'.trans Ioc_subset_Icc_self)
        _ = ENNReal.ofReal (b - a) := (AC.Sec06.lebesgueOuter_Ico_Icc hab).2
        _ = _ := rfl
    · rw [Ioc_eq_empty (not_lt.2 hab.le), subset_empty_iff] at hs'
      rw [hs', AC.Sec06.lebesgueOuter_empty]
      exact zero_le
  have hv : volume A = StieltjesFunction.id.outer A := by
    rw [Real.volume_val, StieltjesFunction.measure_def]
    rfl
  rw [hv]
  exact hle A

/-- 26.6 节：设可数选择公理成立，则第 0.6 节的外测度 `m*` 与 Mathlib 的 Lebesgue 测度 `volume` 在每个
集合上相等。另一个方向是第 0.6 节的 `volume_le_lebesgueOuter`。 -/
theorem lebesgueOuter_eq_volume (hCC : AC.CountableChoice.{0}) (A : Set ℝ) :
    lebesgueOuter A = volume A :=
  le_antisymm (lebesgueOuter_le_volume hCC A) (AC.Sec06.volume_le_lebesgueOuter A)

/-- 26.6 节：设可数选择公理成立，Lebesgue 可测集是 Mathlib 意义下关于 `volume` 零测可测的集合：与某个
Borel 集只差一个零测集。先对有界的部分 `B = A ∩ [-k, k]` 证明：取包含 `B` 的、测度相同的 Borel 集 `C`，
用 `C` 检验 `B` 的可测性，得到 `C \ B` 是零测集。 -/
theorem nullMeasurableSet_of_isLebesgueMeasurable (hCC : AC.CountableChoice.{0}) {A : Set ℝ}
    (hA : IsLebesgueMeasurable A) : NullMeasurableSet A volume := by
  have hk : ∀ k : ℕ, NullMeasurableSet (A ∩ Icc (-(k : ℝ)) k) volume := by
    intro k
    set B := A ∩ Icc (-(k : ℝ)) k
    have hBL : IsLebesgueMeasurable B :=
      MeasurableSet.inter (m := lebesgueSigma hCC) hA
        (isLebesgueMeasurable_of_measurableSet hCC measurableSet_Icc)
    set C := toMeasurable volume B
    have hBC : B ⊆ C := subset_toMeasurable _ _
    have hvC : volume C = volume B := measure_toMeasurable (μ := volume) B
    have hfin : volume B ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt (by simp [Real.volume_Icc])).ne
    have hcar := hBL C
    rw [lebesgueOuter_eq_volume hCC, lebesgueOuter_eq_volume hCC, lebesgueOuter_eq_volume hCC,
      inter_eq_right.2 hBC, hvC] at hcar
    have h0 : volume (C \ B) = 0 := by
      have h2 : volume B + 0 = volume B + volume (C \ B) := by rw [add_zero]; exact hcar
      exact ((ENNReal.add_right_inj hfin).1 h2).symm
    refine (measurableSet_toMeasurable volume B).nullMeasurableSet.congr ?_
    rw [ae_eq_set]
    exact ⟨h0, by rw [sdiff_eq_empty.2 hBC, measure_empty]⟩
  have hA' : A = ⋃ k : ℕ, A ∩ Icc (-(k : ℝ)) k := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := exists_nat_ge |x|
      exact ⟨k, hx, abs_le.1 hk⟩
    · rintro ⟨-, hx, -⟩
      exact hx
  rw [hA']
  exact NullMeasurableSet.iUnion hk

/-- 26.6 节：设可数选择公理成立，`f : ℝ → E` 的每个开集原像都是 Lebesgue 可测集时，`f` 在 Mathlib 的意义下
对 `volume` 限制在任何集合上几乎处处强可测，这是 Mathlib 的积分对被积函数的可测性要求。 -/
theorem aestronglyMeasurable_of_isLebesgueMeasurable (hCC : AC.CountableChoice.{0}) {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ → E} (hf : ∀ U : Set E, IsOpen U → IsLebesgueMeasurable (f ⁻¹' U)) (s : Set ℝ) :
    AEStronglyMeasurable f (volume.restrict s) := by
  have hm : @Measurable (NullMeasurableSpace ℝ volume) E _ _ f :=
    measurable_of_isOpen fun U hU => nullMeasurableSet_of_isLebesgueMeasurable hCC (hf U hU)
  have hnm : NullMeasurable f volume := hm
  exact hnm.aemeasurable.aestronglyMeasurable.restrict

/-! ## 引理 26.1 -/

/-- 引理 26.1 的证明所用：`K` 是紧集，`D ⊆ K` 在 `K` 中稠密，`g` 连续。则 `g` 在 `K` 上有零点，当且仅当
对每个 `j`，有 `d ∈ D` 使 `‖g(d)‖ < 1/(j+1)`。从右到左取 `‖g‖` 在紧集 `K` 上的最小值点。 -/
theorem exists_zero_iff_of_isCompact {E F : Type*} [MetricSpace E] [NormedAddCommGroup F]
    {K D : Set E} (hK : IsCompact K) (hDK : D ⊆ K) (hKD : K ⊆ closure D) {g : E → F}
    (hg : Continuous g) : (∃ w ∈ K, g w = 0) ↔ ∀ j : ℕ, ∃ d ∈ D, ‖g d‖ < 1 / ((j : ℝ) + 1) := by
  constructor
  · rintro ⟨w, hwK, hw⟩ j
    have hO : IsOpen {w' | ‖g w'‖ < 1 / ((j : ℝ) + 1)} :=
      isOpen_lt (continuous_norm.comp hg) continuous_const
    have hwO : w ∈ {w' | ‖g w'‖ < 1 / ((j : ℝ) + 1)} := by
      simp only [mem_ofPred_eq, hw, norm_zero]
      positivity
    obtain ⟨d, hdO, hdD⟩ := mem_closure_iff.1 (hKD hwK) _ hO hwO
    exact ⟨d, hdD, hdO⟩
  · intro h
    obtain ⟨d₀, hd₀, -⟩ := h 0
    obtain ⟨w, hwK, hmin⟩ := hK.exists_isMinOn ⟨d₀, hDK hd₀⟩ (continuous_norm.comp hg).continuousOn
    refine ⟨w, hwK, norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))⟩
    by_contra hpos
    push Not at hpos
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hpos
    obtain ⟨d, hdD, hd⟩ := h j
    have := hmin (hDK hdD)
    simp only [mem_ofPred_eq, Function.comp_apply] at this
    linarith

/-- 引理 26.1（Filippov 引理）：设可数选择公理成立，`a < b`，`U ⊆ ℝ^m` 是非空紧集，
`f : [a, b] × ℝⁿ × ℝ^m → ℝⁿ` 连续，`x : [a, b] → ℝⁿ` 连续，并且对几乎每个 `t ∈ [a, b]`，`x` 在 `t` 处
可导，导数属于 `{f(t, x(t), u) | u ∈ U}`。则有 Lebesgue 可测的 `u : [a, b] → U`，对几乎每个 `t` 都有
`x'(t) = f(t, x(t), u(t))`。 -/
theorem filippov (hCC : AC.CountableChoice.{0}) {n m : ℕ} {a b : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (_hab : a < b) (hU : U.Nonempty) (hUc : IsCompact U)
    (hf : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hx : ContinuousOn x (Icc a b))
    (hae : lebesgueOuter {t | t ∈ Icc a b ∧ ¬ ∃ v, HasDerivAt x v t ∧ ∃ w ∈ U, f t (x t) w = v} = 0) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
      (∀ V, IsOpen V → IsLebesgueMeasurable {t | t ∈ Icc a b ∧ u t ∈ V}) ∧
      (∀ t ∈ Icc a b, u t ∈ U) ∧
      lebesgueOuter {t | t ∈ Icc a b ∧ ¬ HasDerivAt x (f t (x t) (u t)) t} = 0 := by
  classical
  set N := {t | t ∈ Icc a b ∧ ¬ ∃ v, HasDerivAt x v t ∧ ∃ w ∈ U, f t (x t) w = v} with hN
  -- `E`：使 `x'(t)` 存在并且属于 `{f(t, x(t), u) | u ∈ U}` 的 `t ∈ [a, b]`。
  set E := Icc a b \ N with hE
  have hEdiff : ∀ t ∈ E, HasDerivAt x (deriv x t) t ∧ ∃ w ∈ U, f t (x t) w = deriv x t := by
    rintro t ⟨ht, htN⟩
    have : ∃ v, HasDerivAt x v t ∧ ∃ w ∈ U, f t (x t) w = v := by
      by_contra h
      exact htN ⟨ht, h⟩
    obtain ⟨v, hv, w, hwU, hw⟩ := this
    rw [hv.deriv]
    exact ⟨hv, w, hwU, hw⟩
  -- 对固定的 `t ∈ [a, b]`，`w ↦ f(t, x(t), w)` 连续；对固定的 `w`，`t ↦ f(t, x(t), w)` 在 `[a, b]` 上连续。
  have hcw : ∀ t ∈ Icc a b, Continuous fun w => f t (x t) w := fun t ht =>
    hf.comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      fun w => ⟨ht, mem_univ _⟩
  have hct : ∀ w, ContinuousOn (fun t => f t (x t) w) (Icc a b) := fun w =>
    hf.comp (continuousOn_id.prodMk (hx.prodMk continuousOn_const)) fun t ht => ⟨ht, mem_univ _⟩
  -- 可数选择：Lebesgue 可测集组成 σ-代数（定理 0.6.7）；`E` 与 `[a, b]` 只差一个零测集。
  have hIccL : MeasurableSet[lebesgueSigma hCC] (Icc a b) :=
    isLebesgueMeasurable_of_measurableSet hCC measurableSet_Icc
  have hEL : MeasurableSet[lebesgueSigma hCC] E :=
    MeasurableSet.diff (m := lebesgueSigma hCC) hIccL (AC.Sec06.isLebesgueMeasurable_of_null hae)
  -- `F(t) = {u ∈ U | f(t, x(t), u) = x'(t)}`（`t ∈ E`），在 `E` 之外 `F(t) = U`。
  let G : ℝ → Set (EuclideanSpace ℝ (Fin m)) := fun t =>
    if t ∈ E then {w | w ∈ U ∧ f t (x t) w = deriv x t} else U
  have hGU : ∀ t, G t ⊆ U := by
    intro t w hw
    by_cases ht : t ∈ E
    · simp only [G, ite_eq_left ht] at hw
      exact hw.1
    · simpa only [G, ite_eq_right ht] using hw
  have hGcl : ∀ t, IsClosed (G t) := by
    intro t
    by_cases ht : t ∈ E
    · simp only [G, ite_eq_left ht]
      exact hUc.isClosed.inter (isClosed_eq (hcw t ht.1) continuous_const)
    · simp only [G, ite_eq_right ht]
      exact hUc.isClosed
  have hGne : ∀ t, (G t).Nonempty := by
    intro t
    by_cases ht : t ∈ E
    · simp only [G, ite_eq_left ht]
      obtain ⟨-, w, hwU, hw⟩ := hEdiff t ht
      exact ⟨w, hwU, hw⟩
    · simp only [G, ite_eq_right ht]
      exact hU
  -- 对紧集 `K`，`{t ∈ [a, b] | 有 u ∈ K 使 f(t, x(t), u) = x'(t)}` 是 Borel 集：它由 `K` 的一个可数稠密
  -- 子集 `D` 写成 `[a, b] ∩ ⋂_j ⋃_(d ∈ D) {t | |f(t, x(t), d) - x'(t)| < 1/(j+1)}`。
  borelize (EuclideanSpace ℝ (Fin n))
  have hmeasK : ∀ K : Set (EuclideanSpace ℝ (Fin m)), IsCompact K →
      MeasurableSet {t | t ∈ Icc a b ∧ ∃ w ∈ K, f t (x t) w = deriv x t} := by
    intro K hK
    obtain ⟨D, hDK, hDc, hKD⟩ :=
      (TopologicalSpace.IsSeparable.of_separableSpace K).exists_countable_dense_subset
    let h : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n) := fun d =>
      (Icc a b).piecewise (fun t => f t (x t) d) 0
    have hhm : ∀ d, Measurable (h d) := fun d =>
      (hct d).measurable_piecewise continuousOn_const measurableSet_Icc
    have heq : {t | t ∈ Icc a b ∧ ∃ w ∈ K, f t (x t) w = deriv x t} =
        Icc a b ∩ ⋂ j : ℕ, ⋃ d ∈ D, {t | ‖h d t - deriv x t‖ < 1 / ((j : ℝ) + 1)} := by
      ext t
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨ht, hex⟩
        refine ⟨ht, ?_⟩
        have := (exists_zero_iff_of_isCompact hK hDK hKD
          ((hcw t ht).sub continuous_const) (g := fun w => f t (x t) w - deriv x t)).1
          (by obtain ⟨w, hwK, hw⟩ := hex; exact ⟨w, hwK, by rw [hw, sub_self]⟩)
        intro j
        obtain ⟨d, hdD, hd⟩ := this j
        refine ⟨d, hdD, ?_⟩
        simpa only [h, piecewise_eq_of_mem _ _ _ ht] using hd
      · rintro ⟨ht, hall⟩
        refine ⟨ht, ?_⟩
        obtain ⟨w, hwK, hw⟩ := (exists_zero_iff_of_isCompact hK hDK hKD
          ((hcw t ht).sub continuous_const) (g := fun w => f t (x t) w - deriv x t)).2 (by
            intro j
            obtain ⟨d, hdD, hd⟩ := hall j
            refine ⟨d, hdD, ?_⟩
            simpa only [h, piecewise_eq_of_mem _ _ _ ht] using hd)
        exact ⟨w, hwK, sub_eq_zero.1 hw⟩
    rw [heq]
    exact measurableSet_Icc.inter (MeasurableSet.iInter fun j => MeasurableSet.biUnion hDc
      fun d _ => measurableSet_lt ((hhm d).sub (measurable_deriv x)).norm measurable_const)
  -- `F` 对 Lebesgue 可测集组成的 σ-代数可测：开集 `V` 是一列闭集 `C_k` 的并，`U ∩ C_k` 是紧集。
  have hGm : IsMeasurableSetValued (lebesgueSigma hCC) G := by
    intro V hV
    obtain ⟨C, hCc, -, hCV, -⟩ := hV.exists_iUnion_isClosed
    have heq : {t | (G t ∩ V).Nonempty} =
        (E ∩ ⋃ k, {t | t ∈ Icc a b ∧ ∃ w ∈ U ∩ C k, f t (x t) w = deriv x t}) ∪
          (Eᶜ ∩ {_t | (U ∩ V).Nonempty}) := by
      ext t
      by_cases ht : t ∈ E
      · simp only [G, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff,
          mem_iUnion, ht, ite_true, true_and, not_true_eq_false, false_and, or_false]
        rw [← hCV]
        constructor
        · rintro ⟨w, ⟨hwU, hw⟩, hwC⟩
          obtain ⟨k, hk⟩ := mem_iUnion.1 hwC
          exact ⟨k, ht.1, w, ⟨hwU, hk⟩, hw⟩
        · rintro ⟨k, -, w, ⟨hwU, hk⟩, hw⟩
          exact ⟨w, ⟨hwU, hw⟩, mem_iUnion.2 ⟨k, hk⟩⟩
      · simp only [G, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, ht, ite_false,
          false_and, false_or, not_false_eq_true, true_and]
    rw [heq]
    refine MeasurableSet.union (m := lebesgueSigma hCC)
      (MeasurableSet.inter (m := lebesgueSigma hCC) hEL
        (MeasurableSet.iUnion (m := lebesgueSigma hCC) fun k =>
          isLebesgueMeasurable_of_measurableSet hCC (hmeasK _ (hUc.inter_right (hCc k)))))
      (MeasurableSet.inter (m := lebesgueSigma hCC) hEL.compl ?_)
    by_cases hUV : (U ∩ V).Nonempty
    · simp only [hUV, ofPred_true]
      exact @MeasurableSet.univ _ (lebesgueSigma hCC)
    · simp only [hUV, ofPred_false]
      exact @MeasurableSet.empty _ (lebesgueSigma hCC)
  -- 定理 26.7：`F` 有 Lebesgue 可测的选择函数 `u`。
  obtain ⟨u, hsel, hmeas⟩ := exists_measurable_selection (lebesgueSigma hCC) G hGm hGcl hGne
  refine ⟨u, fun V hV => ?_, fun t _ => hGU t (hsel t), ?_⟩
  · exact MeasurableSet.inter (m := lebesgueSigma hCC) hIccL (hmeas V hV)
  · -- 不满足结论的 `t ∈ [a, b]` 都在零测集 `[a, b] \ E` 中。
    refine le_antisymm ((AC.Sec06.lebesgueOuter_mono ?_).trans hae.le) zero_le
    rintro t ⟨ht, hbad⟩
    by_contra htN
    have htE : t ∈ E := ⟨ht, htN⟩
    have hu := hsel t
    simp only [G, ite_eq_left htE] at hu
    exact hbad (hu.2 ▸ (hEdiff t htE).1)

/-! ## 命题 26.2 -/

section DecisionRules

variable {X : Type u} {Y : Type u}

/-- 26.6 节：`E ⊆ X` 普遍可测，即对 `X` 的 Borel 集上的每个概率测度 `μ`，都有 Borel 集 `B ⊆ E ⊆ B'`
使 `μ(B' \ B) = 0`。 -/
def IsUniversallyMeasurable [TopologicalSpace X] (E : Set X) : Prop :=
  letI : MeasurableSpace X := borel X
  ∀ μ : Measure X, IsProbabilityMeasure μ →
    ∃ B B' : Set X, MeasurableSet B ∧ MeasurableSet B' ∧ B ⊆ E ∧ E ⊆ B' ∧ μ (B' \ B) = 0

/-- 26.6 节：函数 `φ` 普遍可测，即每个开集的原像都普遍可测。 -/
def IsUniversallyMeasurableFun [TopologicalSpace X] [TopologicalSpace Y] (φ : X → Y) : Prop :=
  ∀ V : Set Y, IsOpen V → IsUniversallyMeasurable (φ ⁻¹' V)

/-- 26.6 节：`φ` 是决策规则，即在每个状态 `x` 取一个允许的行动 `φ(x) ∈ D_x`。它就是集合族 `(D_x)` 的
选择函数。 -/
def IsDecisionRule (D : Set (X × Y)) (φ : X → Y) : Prop := ∀ x, (x, φ x) ∈ D

/-- 命题 26.2：最优的代价 `g*(x) = inf {g(x, y) | y ∈ D_x}`。 -/
noncomputable def optimalCost (D : Set (X × Y)) (g : X × Y → ℝ) (x : X) : ℝ :=
  sInf ((fun y => g (x, y)) '' slice D x)

/-- 命题 26.2 第 1 条（可测的决策规则）的陈述：设依赖选择公理成立，`X`、`Y` 是波兰空间，`D ⊆ X × Y` 是
Borel 集，每条截线 `D_x` 非空，`g : D → ℝ` 是有下界的 Borel 函数（写成定义在 `X × Y` 上、只用它在 `D`
上的值的函数）。则对每个 `ε > 0` 有决策规则 `φ`，每个 `x` 都满足 `g(x, φ(x)) ≤ g*(x) + ε`，并且 `Y` 的
每个开集的原像属于 `X` 的解析子集生成的 σ-代数。 -/
def MeasurableDecisionRuleApprox : Prop :=
  AC.DependentChoice.{u} →
    ∀ (X Y : Type u) [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
      (D : Set (X × Y)) (g : X × Y → ℝ), MeasurableSet[borel (X × Y)] D → (∀ x, (slice D x).Nonempty) →
      (∀ V : Set ℝ, IsOpen V → MeasurableSet[borel (X × Y)] (D ∩ g ⁻¹' V)) →
      (∃ c, ∀ p ∈ D, c ≤ g p) →
      ∀ ε > 0, ∃ φ : X → Y, IsDecisionRule D φ ∧ (∀ x, g (x, φ x) ≤ optimalCost D g x + ε) ∧
        ∀ V : Set Y, IsOpen V → MeasurableSet[analyticSigma X] (φ ⁻¹' V)

/-- 命题 26.2 第 2 条的陈述：在第 1 条的假设下，令 `I` 为使某个 `y ∈ D_x` 满足 `g(x, y) = g*(x)` 的 `x`
组成的集合。则 `I` 普遍可测，并且有普遍可测的决策规则 `φ`，对每个 `x ∈ I` 都有 `g(x, φ(x)) = g*(x)`。 -/
def MeasurableDecisionRuleOptimal : Prop :=
  AC.DependentChoice.{u} →
    ∀ (X Y : Type u) [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
      (D : Set (X × Y)) (g : X × Y → ℝ), MeasurableSet[borel (X × Y)] D → (∀ x, (slice D x).Nonempty) →
      (∀ V : Set ℝ, IsOpen V → MeasurableSet[borel (X × Y)] (D ∩ g ⁻¹' V)) →
      (∃ c, ∀ p ∈ D, c ≤ g p) →
      IsUniversallyMeasurable {x | ∃ y ∈ slice D x, g (x, y) = optimalCost D g x} ∧
        ∃ φ : X → Y, IsUniversallyMeasurableFun φ ∧ IsDecisionRule D φ ∧
          ∀ x, (∃ y ∈ slice D x, g (x, y) = optimalCost D g x) → g (x, φ x) = optimalCost D g x

end DecisionRules

/-! ## 定义 26.3 与命题 26.3 -/

/-- 定义 26.3（Aumann 积分）：从 `[0, 1]` 到 `ℝⁿ` 的集值映射 `F` 的可积选择函数的积分组成的集合。可积
选择函数是在 `[0, 1]` 上可积、对几乎每个 `t ∈ [0, 1]` 满足 `f(t) ∈ F(t)` 的函数。 -/
def aumannIntegral {n : ℕ} (F : ℝ → Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∃ f : ℝ → EuclideanSpace ℝ (Fin n), IntegrableOn f (Icc 0 1) ∧
    (∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), f t ∈ F t) ∧ ∫ t in Icc (0 : ℝ) 1, f t = v}

/-- 命题 26.3（Aumann 积分非空）：设可数选择公理成立，`F` 是从 `[0, 1]` 到 `ℝⁿ` 的集值映射，每个 `F(t)`
是非空闭集，`F` 对 Lebesgue 可测集组成的 σ-代数可测，并且有可积函数 `h`，使每个 `t ∈ [0, 1]` 和每个
`y ∈ F(t)` 都满足 `‖y‖ ≤ h(t)`。则 `F` 的 Aumann 积分非空。证明照正文：由定理 26.7 得到可测的选择函数，
它被 `h` 控制，所以可积。 -/
theorem aumannIntegral_nonempty (hCC : AC.CountableChoice.{0}) {n : ℕ}
    (F : ℝ → Set (EuclideanSpace ℝ (Fin n))) (hclosed : ∀ t ∈ Icc (0 : ℝ) 1, IsClosed (F t))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, (F t).Nonempty)
    (hF : ∀ V, IsOpen V → IsLebesgueMeasurable {t | t ∈ Icc (0 : ℝ) 1 ∧ (F t ∩ V).Nonempty})
    (h : ℝ → ℝ) (hh : IntegrableOn h (Icc 0 1))
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ F t, ‖y‖ ≤ h t) :
    (aumannIntegral F).Nonempty := by
  -- 在 `[0, 1]` 之外令 `F'(t)` 为整个空间，把 `F` 看成定义在 `ℝ` 上的集值映射。
  classical
  let F' : ℝ → Set (EuclideanSpace ℝ (Fin n)) := fun t => if t ∈ Icc (0 : ℝ) 1 then F t else univ
  -- 可数选择：Lebesgue 可测集组成 σ-代数 `lebesgueSigma hCC`（定理 0.6.7）。
  have hIcc : MeasurableSet[lebesgueSigma hCC] (Icc (0 : ℝ) 1) :=
    isLebesgueMeasurable_of_measurableSet hCC measurableSet_Icc
  have hF' : IsMeasurableSetValued (lebesgueSigma hCC) F' := by
    intro V hV
    have : {t | (F' t ∩ V).Nonempty} =
        {t | t ∈ Icc (0 : ℝ) 1 ∧ (F t ∩ V).Nonempty} ∪ ((Icc (0 : ℝ) 1)ᶜ ∩ {_t | V.Nonempty}) := by
      ext t
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · simp only [F', mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, ht, ite_true,
          true_and, not_true_eq_false, false_and, or_false]
      · simp only [F', mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, ht, ite_false,
          univ_inter, false_and, false_or, not_false_eq_true, true_and]
    rw [this]
    refine MeasurableSet.union (m := lebesgueSigma hCC) (hF V hV)
      (MeasurableSet.inter (m := lebesgueSigma hCC) hIcc.compl ?_)
    by_cases hVn : V.Nonempty
    · simp only [hVn, ofPred_true]
      exact @MeasurableSet.univ _ (lebesgueSigma hCC)
    · simp only [hVn, ofPred_false]
      exact @MeasurableSet.empty _ (lebesgueSigma hCC)
  have hclosed' : ∀ t, IsClosed (F' t) := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · simp only [F', ite_eq_left ht]
      exact hclosed t ht
    · simp only [F', ite_eq_right ht]
      exact isClosed_univ
  have hne' : ∀ t, (F' t).Nonempty := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · simp only [F', ite_eq_left ht]
      exact hne t ht
    · simp only [F', ite_eq_right ht]
      exact univ_nonempty
  -- 定理 26.7：`F'` 有 Lebesgue 可测的选择函数 `f`。
  obtain ⟨f, hsel, hmeas⟩ := exists_measurable_selection (lebesgueSigma hCC) F' hF' hclosed' hne'
  have hfF : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ F t := by
    intro t ht
    have := hsel t
    simpa only [F', ite_eq_left ht] using this
  -- `‖f(t)‖ ≤ h(t)`，所以 `f` 可积。
  borelize (EuclideanSpace ℝ (Fin n))
  have hsm : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) :=
    aestronglyMeasurable_of_isLebesgueMeasurable hCC hmeas _
  have hae : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), t ∈ Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hint : IntegrableOn f (Icc 0 1) :=
    Integrable.mono' hh hsm (hae.mono fun t ht => hbound t ht (f t) (hfF t ht))
  exact ⟨_, f, hint, hae.mono fun t ht => hfF t ht, rfl⟩

end AC.Ch26
