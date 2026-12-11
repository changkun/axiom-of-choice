import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Log.Base
import AC.Ch44.Defs

/-!
# 区间上的阈值与可测条件下的基本定理（命题 44.1，定理 44.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* `[0, 1]` 是 `ℝ` 的子类型 `Icc 0 1`，带 Borel σ-代数（Mathlib 的 `Subtype.borelSpace`）；`Fin n → Icc 0 1`
  上的乘积 σ-代数就是它的 Borel σ-代数（`Pi.borelSpace`），所以可测集就是正文的 Borel 集。
* 命题 44.1：照正文证明。`u` 是实数集的下确界，点列 `vₖ`、`wₖ` 照正文的公式给出，两次极限是 Mathlib 的
  `Monotone.measure_iUnion` 和 `Antitone.measure_iInter`（可数可加性），乘积集合的测度是 `Measure.pi_pi`。
  标注中的可数选择来自定义 44.1 的乘积测度；Mathlib 构造 `Measure.pi` 时 Lean 内置的选择公理随时可用，
  Lean 不检查这里只用到可数选择，所以陈述不带这个假设，标注以正文的说明为准。不等式对每个自然数 `n` 陈述。
* 定理 44.1：只有陈述 `FundamentalTheorem`，以可数选择公理为前提。
-/

namespace AC.Ch44

open MeasureTheory Set
open scoped ENNReal symmDiff

/-- 命题 44.1：阈值类 `{[0, s] | 0 ≤ s ≤ 1} ∪ {∅}`。`[0, 1]` 是 `ℝ` 的子类型 `Icc 0 1`，`[0, s]` 是其中的
`Iic s`。 -/
def thresholds : Set (Set (Icc (0 : ℝ) 1)) := {h | h = ∅ ∨ ∃ s, h = Iic s}

/-- 命题 44.1：学习规则 `A`。写成"有标签为 `1` 的 `xᵢ` 使 `x ≤ xᵢ`"的点组成的集合：有标签为 `1` 的点时
它是 `[0, s]`，`s` 是其中最大的一个；没有时它是空集。 -/
def thresholdRule : Rule (Icc (0 : ℝ) 1) := fun _ S => {x | ∃ i, (S i).2 = true ∧ x ≤ (S i).1}

/-- 命题 44.1 的证明所用：`A` 的值是 `∅` 或 `[0, s]`，`s` 是标签为 `1` 的点中最大的一个。 -/
theorem thresholdRule_mem {c : Set (Icc (0 : ℝ) 1)} {n : ℕ} (x : Fin n → Icc (0 : ℝ) 1) :
    thresholdRule n (labeled c x) ∈ thresholds := by
  classical
  by_cases h : ∃ i, (labeled c x i).2 = true
  · obtain ⟨i₀, hi₀⟩ := h
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => (labeled c x i).2 = true)
      (fun i => (labeled c x i).1) ⟨i₀, by simpa using hi₀⟩
    refine Or.inr ⟨(labeled c x i).1, ?_⟩
    ext y
    simp only [thresholdRule, mem_ofPred_eq, mem_Iic]
    constructor
    · rintro ⟨j, hj, hy⟩
      exact hy.trans (hmax j (by simpa using hj))
    · intro hy
      exact ⟨i, by simpa using hi, hy⟩
  · refine Or.inl (eq_empty_iff_forall_notMem.2 fun y ⟨i, hi, _⟩ => h ⟨i, hi⟩)

/-- 命题 44.1：设 `μ` 是 `[0, 1]` 的 Borel 集上的概率测度，`c` 属于阈值类，`0 < ε < 1`。则误差大于 `ε`
的样本组成的集合包含于一个 `μ^n` 测度不超过 `(1 - ε)^n` 的可测集。 -/
theorem threshold_bad_subset (μ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ]
    {c : Set (Icc (0 : ℝ) 1)} (hc : c ∈ thresholds) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (n : ℕ) :
    ∃ Q : Set (Fin n → Icc (0 : ℝ) 1), MeasurableSet Q ∧
      Measure.pi (fun _ => μ) Q ≤ ENNReal.ofReal ((1 - ε) ^ n) ∧
      {x | ENNReal.ofReal ε < μ (thresholdRule n (labeled c x) ∆ c)} ⊆ Q := by
  rcases hc with rfl | ⟨t, rfl⟩
  · -- `c = ∅`：没有标签为 `1` 的点，`A` 给出 `∅`，误差为 `0`。
    refine ⟨∅, MeasurableSet.empty, by simp, fun x hx => ?_⟩
    have hA : thresholdRule n (labeled ∅ x) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun y ⟨i, hi, _⟩ => by simp [labeled] at hi
    simp [hA] at hx
  -- `c = [0, t]`。`A` 的值包含于 `c`，误差是 `μ(c \ A(x̄, c))`。
  have hAsub : ∀ x : Fin n → Icc (0 : ℝ) 1, thresholdRule n (labeled (Iic t) x) ⊆ Iic t := by
    rintro x y ⟨i, hi, hy⟩
    exact hy.trans ((labeled_snd _ _ _).1 hi)
  have herr : ∀ x, thresholdRule n (labeled (Iic t) x) ∆ Iic t =
      Iic t \ thresholdRule n (labeled (Iic t) x) := fun x => symmDiff_of_le (hAsub x)
  by_cases hct : μ (Iic t) ≤ ENNReal.ofReal ε
  · -- `μ(c) ≤ ε`：误差总不超过 `ε`，取空集。
    refine ⟨∅, MeasurableSet.empty, by simp, fun x hx => ?_⟩
    simp only [mem_ofPred_eq, herr] at hx
    exact absurd ((measure_mono sdiff_subset).trans hct) (not_le.2 hx)
  push Not at hct
  -- `S v = (v, t]`，`v` 取实数值。
  set S : ℝ → Set (Icc (0 : ℝ) 1) := fun v => {x | v < (x : ℝ) ∧ x ≤ t} with hSdef
  have hSmono : ∀ v v', v ≤ v' → S v' ⊆ S v := fun v v' h x hx => ⟨h.trans_lt hx.1, hx.2⟩
  have hSmeas : ∀ v, MeasurableSet (S v) := fun v =>
    (measurableSet_lt measurable_const measurable_subtype_coe).inter measurableSet_Iic
  -- `V = {v ∈ [0, t] | μ((v, t]) ≤ ε}`，`u` 是它的下确界。
  set V : Set ℝ := {v | 0 ≤ v ∧ v ≤ t ∧ μ (S v) ≤ ENNReal.ofReal ε} with hVdef
  have htV : (t : ℝ) ∈ V := by
    refine ⟨t.2.1, le_rfl, ?_⟩
    have : S t = ∅ := eq_empty_iff_forall_notMem.2 fun x hx =>
      absurd (lt_of_lt_of_le hx.1 (show (x : ℝ) ≤ t from hx.2)) (lt_irrefl _)
    simp [this]
  have hVne : V.Nonempty := ⟨t, htV⟩
  have hVbdd : BddBelow V := ⟨0, fun v hv => hv.1⟩
  set u := sInf V with hudef
  have hu0 : 0 ≤ u := le_csInf hVne fun v hv => hv.1
  have hut : u ≤ t := csInf_le hVbdd htV
  -- 每个满足 `u < v ≤ t` 的 `v` 都在 `V` 中。
  have hVup : ∀ v, u < v → v ≤ t → v ∈ V := by
    intro v huv hvt
    obtain ⟨w, hwV, hwv⟩ := exists_lt_of_csInf_lt hVne huv
    exact ⟨hwV.1.trans hwv.le, hvt, (measure_mono (hSmono w v hwv.le)).trans hwV.2.2⟩
  -- 第一，`μ((u, t]) ≤ ε`。
  have hfirst : μ (S u) ≤ ENNReal.ofReal ε := by
    rcases eq_or_lt_of_le hut with heq | hlt
    · have : S u = ∅ := eq_empty_iff_forall_notMem.2 fun x hx =>
        absurd (lt_of_lt_of_le hx.1 (show (x : ℝ) ≤ t from hx.2)) (by rw [heq]; exact lt_irrefl _)
      simp [this]
    -- `vₖ = u + (t - u)/(k + 1)`，`(u, t]` 是递增的集合 `(vₖ, t]` 之并。
    set v : ℕ → ℝ := fun k => u + (t - u) / (k + 1) with hvdef
    have hvu : ∀ k, u < v k := fun k => by
      have : 0 < (t - u) / (k + 1) := div_pos (by linarith) (by positivity)
      simp only [hvdef]; linarith
    have hvt : ∀ k, v k ≤ t := fun k => by
      have : (t - u) / (k + 1) ≤ t - u :=
        div_le_self (by linarith) (by have := (Nat.cast_nonneg (α := ℝ) k); linarith)
      simp only [hvdef]; linarith
    have hmono : Monotone fun k => S (v k) := by
      intro j k hjk
      apply hSmono
      simp only [hvdef]
      have : (t - u) / ((k : ℝ) + 1) ≤ (t - u) / ((j : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 1)
      linarith
    have hunion : S u = ⋃ k, S (v k) := by
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨hux, hxt⟩
        obtain ⟨k, hk⟩ := exists_nat_gt ((t - u) / ((x : ℝ) - u))
        refine ⟨k, ?_, hxt⟩
        have hpos : 0 < (x : ℝ) - u := by linarith
        have hk1 : (t - u) / ((x : ℝ) - u) < k + 1 := by linarith
        have : (t - u) / ((k : ℝ) + 1) < (x : ℝ) - u := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ hpos] at hk1
          linarith
        simp only [hvdef]; linarith
      · rintro ⟨k, hk, hxt⟩
        exact ⟨(hvu k).trans hk, hxt⟩
    rw [hunion, hmono.measure_iUnion]
    exact iSup_le fun k => (hVup (v k) (hvu k) (hvt k)).2.2
  -- 第二，`μ([u, t]) ≥ ε`。
  set T : Set (Icc (0 : ℝ) 1) := {x | u ≤ (x : ℝ)} ∩ Iic t with hTdef
  have hTmeas : MeasurableSet T :=
    (measurableSet_le measurable_const measurable_subtype_coe).inter measurableSet_Iic
  have hsecond : ENNReal.ofReal ε ≤ μ T := by
    rcases eq_or_lt_of_le hu0 with heq | hpos
    · -- `u = 0`：`[u, t] = c`。
      have : T = Iic t := by
        ext x
        simp only [hTdef, mem_inter_iff, mem_ofPred_eq, mem_Iic, and_iff_right_iff_imp]
        intro _
        rw [← heq]; exact x.2.1
      rw [this]; exact hct.le
    -- `wₖ = u - u/(k + 2)`，`[u, t]` 是递减的集合 `(wₖ, t]` 之交。
    set w : ℕ → ℝ := fun k => u - u / (k + 2) with hwdef
    have hwu : ∀ k, w k < u := fun k => by
      have : 0 < u / (k + 2) := div_pos hpos (by positivity)
      simp only [hwdef]; linarith
    have hw0 : ∀ k, 0 ≤ w k := fun k => by
      have : u / ((k : ℝ) + 2) ≤ u :=
        div_le_self hu0 (by have := (Nat.cast_nonneg (α := ℝ) k); linarith)
      simp only [hwdef]; linarith
    have hanti : Antitone fun k => S (w k) := by
      intro j k hjk
      apply hSmono
      simp only [hwdef]
      have : u / ((k : ℝ) + 2) ≤ u / ((j : ℝ) + 2) :=
        div_le_div_of_nonneg_left hu0 (by positivity) (by exact_mod_cast Nat.add_le_add_right hjk 2)
      linarith
    have hinter : T = ⋂ k, S (w k) := by
      ext x
      simp only [hTdef, mem_inter_iff, mem_ofPred_eq, mem_Iic, mem_iInter]
      constructor
      · rintro ⟨hux, hxt⟩ k
        exact ⟨(hwu k).trans_le hux, hxt⟩
      · intro h
        refine ⟨?_, (h 0).2⟩
        by_contra hxu
        push Not at hxu
        obtain ⟨k, hk⟩ := exists_nat_gt (u / (u - (x : ℝ)))
        have hd : 0 < u - (x : ℝ) := by linarith
        have hk2 : u / (u - (x : ℝ)) < k + 2 := by linarith
        have : u / ((k : ℝ) + 2) < u - (x : ℝ) := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ hd] at hk2
          linarith
        have := (h k).1
        simp only [hwdef] at this
        linarith
    -- `wₖ < u`，所以 `wₖ ∉ V`，`μ((wₖ, t]) > ε`。
    have hbig : ∀ k, ENNReal.ofReal ε ≤ μ (S (w k)) := fun k => by
      have hnot : w k ∉ V := notMem_of_lt_csInf (hwu k) hVbdd
      simp only [hVdef, mem_ofPred_eq, not_and, not_le] at hnot
      exact (hnot (hw0 k) ((hwu k).le.trans hut)).le
    rw [hinter, hanti.measure_iInter (fun k => (hSmeas (w k)).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    exact le_iInf hbig
  -- 样本中有一点属于 `[u, t]` 时，误差不超过 `μ((u, t]) ≤ ε`。
  have hgood : ∀ x : Fin n → Icc (0 : ℝ) 1, (∃ i, x i ∈ T) →
      μ (thresholdRule n (labeled (Iic t) x) ∆ Iic t) ≤ ENNReal.ofReal ε := by
    rintro x ⟨i, hiu, hit⟩
    rw [herr]
    refine (measure_mono fun y hy => ?_).trans hfirst
    obtain ⟨hyt, hyA⟩ := hy
    refine ⟨?_, hyt⟩
    have : ¬ y ≤ x i := fun hle => hyA ⟨i, (labeled_snd _ _ _).2 hit, hle⟩
    push Not at this
    exact lt_of_le_of_lt hiu (show ((x i : Icc (0 : ℝ) 1) : ℝ) < y from this)
  -- 误差大于 `ε` 的样本都属于 `([0, 1] \ [u, t])^n`。
  refine ⟨univ.pi fun _ => Tᶜ, MeasurableSet.univ_pi fun _ => hTmeas.compl, ?_, ?_⟩
  · rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      prob_compl_eq_one_sub hTmeas, ENNReal.ofReal_pow (by linarith),
      ENNReal.ofReal_sub _ hε0.le, ENNReal.ofReal_one]
    exact pow_le_pow_left₀ zero_le (tsub_le_tsub_left hsecond 1) n
  · intro x hx
    simp only [mem_pi, mem_univ, mem_compl_iff, forall_const]
    intro i hi
    exact absurd (hgood x ⟨i, hi⟩) (not_le.2 hx)

/-- 命题 44.1、44.3 的证明所用：`0 < ε < 1`、`δ > 0` 时，`n = ⌈ε⁻¹ log(1/δ)⌉` 满足
`(1 - ε)^n ≤ e^{-εn} ≤ δ`。 -/
theorem one_sub_pow_ceil_le {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) :
    (1 - ε) ^ ⌈ε⁻¹ * Real.log (1 / δ)⌉₊ ≤ δ := by
  set N := ⌈ε⁻¹ * Real.log (1 / δ)⌉₊
  have hN : ε⁻¹ * Real.log (1 / δ) ≤ N := Nat.le_ceil _
  have hlog : Real.log (1 / δ) ≤ N * ε := by
    rw [inv_mul_le_iff₀ hε0] at hN; linarith
  calc (1 - ε) ^ N ≤ Real.exp (-ε) ^ N :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg ε) N
    _ = Real.exp (N * -ε) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (Real.log δ) := by
        apply Real.exp_le_exp.2
        rw [one_div, Real.log_inv] at hlog
        linarith
    _ = δ := Real.exp_log hδ0

/-- 命题 44.1：`A` 以样本量 `n(ε, δ) = ⌈ε⁻¹ log(1/δ)⌉` 学会阈值类。 -/
theorem threshold_learns :
    LearnsWith thresholds thresholdRule (fun ε δ => ⌈ε⁻¹ * Real.log (1 / δ)⌉₊) := by
  refine ⟨fun c _ n x => thresholdRule_mem x, fun ε δ hε0 hε1 hδ0 _ μ _ c hc => ?_⟩
  obtain ⟨Q, hQm, hQμ, hsub⟩ := threshold_bad_subset μ hc hε0 hε1 ⌈ε⁻¹ * Real.log (1 / δ)⌉₊
  exact ⟨Q, hQm, hQμ.trans (ENNReal.ofReal_le_ofReal (one_sub_pow_ceil_le hε0 hε1 hδ0)), hsub⟩

/-! ## 定理 44.1 -/

/-- 定理 44.1：样本量的下界 `max{(4/ε) log₂(2/δ), (8d/ε) log₂(13/ε)}`。 -/
noncomputable def sampleBound (d : ℕ) (ε δ : ℝ) : ℝ :=
  max (4 / ε * Real.logb 2 (2 / δ)) (8 * d / ε * Real.logb 2 (13 / ε))

/-- 定理 44.1（Blumer、Ehrenfeucht、Haussler、Warmuth）：设可数选择公理成立，`ℋ` 是 `[0, 1]` 上由 Borel 集
组成的普遍可分的假设类，`VC(ℋ) = d`。则对 Borel 集上的每个概率测度 `μ`、每个 Borel 集 `c`、每对
`0 < ε, δ < 1` 和每个不小于下界的 `n`，有可测集 `Q ⊆ [0, 1]^n`，`μ^n(Q) ≤ δ`，使得 `x̄ ∉ Q` 时，`ℋ` 中在每个
`xᵢ` 处都与 `c` 取同样标签的每个 `h` 都满足 `μ(h ∆ c) ≤ ε`；特别地，`ℋ` 的每个相符的学习规则都以样本量
`⌈下界⌉` 学会 `ℋ`，`ℋ` 是可学习的。 -/
def FundamentalTheorem : Prop :=
  AC.CountableChoice.{0} →
    ∀ ℋ : Set (Set (Icc (0 : ℝ) 1)), IsHypothesisClass ℋ → UniversallySeparable ℋ →
      ∀ d : ℕ, HasVCDim ℋ d →
        (∀ (μ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ] (c : Set (Icc (0 : ℝ) 1)),
          MeasurableSet c → ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
            ∀ n : ℕ, sampleBound d ε δ ≤ n →
              ∃ Q : Set (Fin n → Icc (0 : ℝ) 1), MeasurableSet Q ∧
                Measure.pi (fun _ => μ) Q ≤ ENNReal.ofReal δ ∧
                ∀ x ∉ Q, ∀ h ∈ ℋ, (∀ i, x i ∈ h ↔ x i ∈ c) → μ (h ∆ c) ≤ ENNReal.ofReal ε) ∧
          (∀ A : Rule (Icc (0 : ℝ) 1), IsLearningRule ℋ A → IsConsistent ℋ A →
            LearnsWith ℋ A fun ε δ => ⌈sampleBound d ε δ⌉₊) ∧
          Learnable ℋ

end AC.Ch44
