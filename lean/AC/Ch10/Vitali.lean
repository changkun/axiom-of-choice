import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Denumerable
import AC.Ch01
import AC.Ch10.MeasureProblem

/-!
# Vitali 集（引理 10.2、定义 10.2、定理 10.1、引理 10.3、定理 10.2、推论 10.1、命题 10.1、定理 10.3）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 等价类 `x + ℚ` 写成 `ratClass x`，即 `q ↦ x + q` 的像。
* 定理 10.1 以选择公理为假设，按正文由第 1 章的 `AC.Ch01.transversal_of_ac` 取截面。
* 定理 10.2 照正文的五步证明，`D` 的排列来自 Mathlib 的 `nonempty_equiv_of_countable`。
* 推论 10.1、命题 10.1 以可数选择公理为假设，测度是第 0.6 节的 `lebesgueOuter`，
  可数可加性来自定理 0.6.7（`AC.Sec06.lebesgue_sigmaAlgebra_measure`）。命题 10.1 第 1、2 条
  用可数次可加性（定理 0.6.7 第 1 条）代替正文的可数可加性。
* 定理 10.3 以选择公理为假设，由定理 10.1 和定理 10.2 得到。
-/

namespace AC.Ch10

open MeasureTheory Set AC.Sec06
open scoped ENNReal

/-! ## 有理差的等价类（引理 10.2） -/

/-- 第 10.2 节：`x` 所在的等价类 `x + ℚ = {x + q : q ∈ ℚ}`。 -/
def ratClass (x : ℝ) : Set ℝ := range fun q : ℚ => x + q

/-- 第 10.2 节：`y ∈ x + ℚ` 当且仅当 `y - x` 是有理数。 -/
theorem mem_ratClass {x y : ℝ} : y ∈ ratClass x ↔ ∃ q : ℚ, y - x = q := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q, by ring⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, by linarith⟩

/-- 第 10.2 节：`y ∈ x + ℚ` 时，两者的等价类相同。 -/
theorem ratClass_eq_of_mem {x y : ℝ} (h : y ∈ ratClass x) : ratClass y = ratClass x := by
  obtain ⟨q, hq⟩ := mem_ratClass.1 h
  ext z
  simp only [mem_ratClass]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r + q, by push_cast; linarith⟩
  · rintro ⟨r, hr⟩
    exact ⟨r - q, by push_cast; linarith⟩

/-- 第 10.2 节：`x ∈ x + ℚ`。 -/
theorem self_mem_ratClass (x : ℝ) : x ∈ ratClass x := ⟨0, by simp⟩

/-- 引理 10.2 第 1 条：`x + ℚ` 与 `ℕ` 等势。`q ↦ x + q` 是从 `ℚ` 到 `x + ℚ` 的双射，
`ℚ ≈ ℕ` 是 Mathlib 的 `Denumerable ℚ`。 -/
theorem ratClass_equiv_nat (x : ℝ) : Nonempty (ratClass x ≃ ℕ) := by
  have hinj : Function.Injective fun q : ℚ => x + q := fun q r h => by
    simpa using h
  exact ⟨(Equiv.ofInjective _ hinj).symm.trans (Denumerable.eqv ℚ)⟩

/-- 引理 10.2 第 2 条：`x + ℚ` 与每个非空开区间 `(a, b)` 相交，特别地与 `[0,1)` 相交。 -/
theorem ratClass_inter_Ioo (x : ℝ) :
    (∀ a b : ℝ, a < b → (ratClass x ∩ Ioo a b).Nonempty) ∧ (ratClass x ∩ Ico 0 1).Nonempty := by
  have h : ∀ a b : ℝ, a < b → (ratClass x ∩ Ioo a b).Nonempty := by
    intro a b hab
    -- 取有理数 `q` 使 `a - x < q < b - x`。
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show a - x < b - x by linarith)
    exact ⟨x + q, ⟨q, rfl⟩, by linarith, by linarith⟩
  refine ⟨h, ?_⟩
  obtain ⟨y, hy, hy'⟩ := h 0 1 one_pos
  exact ⟨y, hy, Ioo_subset_Ico_self hy'⟩

/-- 引理 10.2 第 3 条：不同的等价类不相交，它们的并是 `ℝ`。 -/
theorem ratClass_partition :
    (∀ x y : ℝ, ratClass x ≠ ratClass y → Disjoint (ratClass x) (ratClass y)) ∧
      ⋃ x, ratClass x = univ := by
  refine ⟨fun x y hxy => Set.disjoint_left.2 fun z hzx hzy => hxy ?_, ?_⟩
  · rw [← ratClass_eq_of_mem hzx, ← ratClass_eq_of_mem hzy]
  · exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, self_mem_ratClass x⟩

/-! ## Vitali 集的存在（定理 10.1） -/

/-- 定义 10.2：`V ⊆ [0,1)` 与每个等价类 `x + ℚ` 恰有一个公共元素。 -/
def IsVitali (V : Set ℝ) : Prop := V ⊆ Ico 0 1 ∧ ∀ x : ℝ, ∃! v, v ∈ V ∩ ratClass x

/-- 定理 10.1：设选择公理成立，则存在 Vitali 集。集合族 `{(x + ℚ) ∩ [0,1) : x ∈ ℝ}` 的成员非空、
两两不交，由第 1 章的定理 1.4 有截面 `T`，`V = T ∩ [0,1)`。 -/
theorem exists_vitali (hAC : AxiomOfChoice.{0}) : ∃ V : Set ℝ, IsVitali V := by
  let 𝒜 : Set (Set ℝ) := range fun x : ℝ => ratClass x ∩ Ico 0 1
  have hne : ∀ A ∈ 𝒜, A.Nonempty := by
    rintro _ ⟨x, rfl⟩
    exact (ratClass_inter_Ioo x).2
  have hdisj : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → Disjoint A B := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hAB
    have hxy : ratClass x ≠ ratClass y := fun h => hAB (by simp only [h])
    exact ((ratClass_partition.1 x y hxy).mono inter_subset_left inter_subset_left)
  -- 选择公理只在这里用到。
  obtain ⟨T, hT⟩ := Ch01.transversal_of_ac hAC 𝒜 hne hdisj
  refine ⟨T ∩ Ico 0 1, inter_subset_right, fun x => ?_⟩
  -- `V ∩ (x + ℚ) = T ∩ ((x + ℚ) ∩ [0,1))`。
  obtain ⟨v, hv, huniq⟩ := hT _ ⟨x, rfl⟩
  refine ⟨v, ⟨⟨hv.1, hv.2.2⟩, hv.2.1⟩, fun w hw => huniq w ⟨hw.1.1, hw.2, hw.1.2⟩⟩

/-! ## 有理平移的副本（引理 10.3） -/

/-- 第 10.3 节：`D = {q ∈ ℚ : -1 < q < 1}`。 -/
def D : Set ℚ := {q | -1 < q ∧ q < 1}

/-- 引理 10.3 第 1 条的证明：与每个等价类至多有一个公共元素的集合，不同的有理平移不相交。 -/
theorem translate_disjoint_of_subsingleton {A : Set ℝ} (hA : ∀ x, (A ∩ ratClass x).Subsingleton)
    {q r : ℚ} (hqr : q ≠ r) : Disjoint ((· + (q : ℝ)) '' A) ((· + (r : ℝ)) '' A) := by
  rw [Set.disjoint_left]
  rintro z ⟨v, hv, rfl⟩ ⟨w, hw, hwz⟩
  -- `v - w = q - r` 是有理数，`v`、`w` 属于同一个等价类。
  have hvw : v ∈ ratClass w := mem_ratClass.2 ⟨r - q, by push_cast; linarith⟩
  have := hA w ⟨hv, hvw⟩ ⟨hw, self_mem_ratClass w⟩
  subst this
  exact hqr (by exact_mod_cast (add_left_cancel hwz).symm)

/-- 引理 10.3 第 1 条：设 `V` 是 Vitali 集，有理数 `q ≠ r`，则 `(V + q) ∩ (V + r) = ∅`。 -/
theorem IsVitali.translate_disjoint {V : Set ℝ} (hV : IsVitali V) {q r : ℚ} (hqr : q ≠ r) :
    Disjoint ((· + (q : ℝ)) '' V) ((· + (r : ℝ)) '' V) :=
  translate_disjoint_of_subsingleton (fun x _ ha _ hb => (hV.2 x).unique ha hb) hqr

/-- 引理 10.3 第 2 条：设 `V` 是 Vitali 集，则 `[0,1) ⊆ ⋃_{q ∈ D} (V + q) ⊆ [-1, 2)`。 -/
theorem IsVitali.translates_cover {V : Set ℝ} (hV : IsVitali V) :
    Ico 0 1 ⊆ ⋃ q ∈ D, (· + (q : ℝ)) '' V ∧ (⋃ q ∈ D, (· + (q : ℝ)) '' V) ⊆ Ico (-1) 2 := by
  refine ⟨fun x hx => ?_, ?_⟩
  · -- `v` 是 `V` 与 `x + ℚ` 的公共元素，`q = x - v`。
    obtain ⟨v, ⟨hvV, hvx⟩, -⟩ := hV.2 x
    obtain ⟨q, hq⟩ := mem_ratClass.1 hvx
    have hv01 := hV.1 hvV
    have hqD : -q ∈ D := by
      constructor
      · have : ((-q : ℚ) : ℝ) > -1 := by push_cast; linarith [hx.1, hx.2, hv01.1, hv01.2]
        exact_mod_cast this
      · have : ((-q : ℚ) : ℝ) < 1 := by push_cast; linarith [hx.1, hx.2, hv01.1, hv01.2]
        exact_mod_cast this
    exact mem_iUnion₂.2 ⟨-q, hqD, v, hvV, by push_cast; linarith⟩
  · intro y hy
    obtain ⟨q, hqD, v, hvV, rfl⟩ := mem_iUnion₂.1 hy
    have hv01 := hV.1 hvV
    have h1 : (-1 : ℝ) < q := by exact_mod_cast hqD.1
    have h2 : (q : ℝ) < 1 := by exact_mod_cast hqD.2
    exact ⟨by linarith [hv01.1], by linarith [hv01.2]⟩

/-! ## 定理 10.2 和推论 10.1 -/

/-- 定理 10.2 的证明所用：`D` 是可数无穷集，有从 `ℕ` 到 `D` 的双射。 -/
theorem nonempty_equiv_D : Nonempty (ℕ ≃ D) := by
  have hinf : D.Infinite := by
    -- `D` 含有无穷多个元素 `1/(n+2)`。
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (1 : ℚ) / (n + 2)) ?_ ?_
    · intro m n h
      have : ((m : ℚ) + 2) = n + 2 := by
        have h' : (1 : ℚ) / (m + 2) = 1 / (n + 2) := h
        rwa [one_div, one_div, inv_inj] at h'
      exact_mod_cast add_right_cancel this
    · intro n
      have hpos : (0 : ℚ) < 1 / (n + 2) := by positivity
      have hlt : (1 : ℚ) / (n + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)]
      exact ⟨by linarith, hlt⟩
  have := hinf.to_subtype
  exact nonempty_equiv_of_countable

/-- 定理 10.2：设 `μ` 在 σ-代数 `𝒮` 上解决了测度问题，则任何 Vitali 集都不属于 `𝒮`。 -/
theorem IsVitali.not_mem {𝒮 : Set (Set ℝ)} {μ : Set ℝ → ℝ≥0∞} (h : SolvesMeasureProblem 𝒮 μ)
    {V : Set ℝ} (hV : IsVitali V) : V ∉ 𝒮 := by
  intro hVS
  -- 取定从 `ℕ` 到 `D` 的双射 `n ↦ q n`，令 `V n = V + q n`，`a = μ(V)`。
  obtain ⟨e⟩ := nonempty_equiv_D
  let Vn : ℕ → Set ℝ := fun n => (· + ((e n : ℚ) : ℝ)) '' V
  set a := μ V with ha
  -- 第一步：平移不变性。
  have hVn : ∀ n, Vn n ∈ 𝒮 ∧ μ (Vn n) = a := fun n => h.2.2.1 V hVS _
  -- 第二步：`U = ⋃ V n` 属于 `𝒮`，并且 `[0,1) ⊆ U ⊆ [-1, 2)`。
  let U := ⋃ n, Vn n
  have hU : U ∈ 𝒮 := h.1.2.2 Vn fun n => (hVn n).1
  have hUeq : U = ⋃ q ∈ D, (· + (q : ℝ)) '' V := by
    ext y
    simp only [U, Vn, mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨e n, (e n).2, hn⟩
    · rintro ⟨q, hq, hy⟩
      exact ⟨e.symm ⟨q, hq⟩, by simpa using hy⟩
  have hcover := hV.translates_cover
  rw [← hUeq] at hcover
  -- 第三步：可数可加性。`V n` 两两不相交。
  have hd : Pairwise fun i j => Disjoint (Vn i) (Vn j) := by
    intro i j hij
    refine hV.translate_disjoint fun h' => hij (e.injective (Subtype.ext h'))
  have hsum : μ U = ∑' _n : ℕ, a := by
    rw [h.2.1.2 Vn (fun n => (hVn n).1) hd]
    exact tsum_congr fun n => (hVn n).2
  -- 第四步：单调性。`1 = μ([0,1)) ≤ μ(U) ≤ μ([-1,2)) = 3`。
  have h1 : 1 ≤ μ U := by
    rw [← h.2.2.2.2]
    exact h.mono h.2.2.2.1 hU hcover.1
  have h3 : μ U ≤ 3 := by
    rw [← h.measure_Ico_neg_one_two.2]
    exact h.mono hU h.measure_Ico_neg_one_two.1 hcover.2
  -- 第五步：比较。
  rcases eq_or_ne a 0 with ha0 | ha0
  · rw [hsum, ha0, tsum_zero] at h1
    exact absurd h1 (by norm_num)
  · rw [hsum, ENNReal.tsum_const_eq_top_of_ne_zero ha0] at h3
    exact absurd h3 (by simp)

/-- 推论 10.1：设可数选择公理成立，则每个 Vitali 集都不是 Lebesgue 可测集。 -/
theorem IsVitali.not_lebesgueMeasurable (hCC : CountableChoice.{0}) {V : Set ℝ}
    (hV : IsVitali V) : ¬ IsLebesgueMeasurable V :=
  hV.not_mem (lebesgue_solvesMeasureProblem hCC)

/-! ## 命题 10.1 -/

/-- 命题 10.1 的证明所用：设可数选择公理成立，可数多个外测度为 `0` 的集合的并的外测度是 `0`。 -/
theorem lebesgueOuter_iUnion_null (hCC : CountableChoice.{0}) {ι : Type*} [Countable ι]
    (A : ι → Set ℝ) (h : ∀ i, lebesgueOuter (A i) = 0) : lebesgueOuter (⋃ i, A i) = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [iUnion_of_empty]
    exact lebesgueOuter_empty
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    rw [← hf.iUnion_comp]
    refine le_antisymm ((lebesgueOuter_iUnion_le hCC _).trans ?_) zero_le
    simp [h]

/-- 命题 10.1 第 1 条：设可数选择公理成立，`A` 与每个等价类至多有一个公共元素。
如果 `A` 是 Lebesgue 可测集，那么 `m(A) = 0`。 -/
theorem measure_zero_of_subsingleton (hCC : CountableChoice.{0}) {A : Set ℝ}
    (hA : ∀ x, (A ∩ ratClass x).Subsingleton) (hm : IsLebesgueMeasurable A) :
    lebesgueOuter A = 0 := by
  have hL := lebesgue_solvesMeasureProblem hCC
  -- 对每个 `n`，`B n = A ∩ [-n, n)` 可测，测度为 `0`。
  have hB : ∀ n : ℕ, lebesgueOuter (A ∩ Ico (-(n : ℝ)) n) = 0 := by
    intro n
    set B := A ∩ Ico (-(n : ℝ)) n with hBdef
    have hBm : IsLebesgueMeasurable B := sigma_inter_mem hL.1 hm (hL.Ico_mem _ _)
    -- 对每个 `k`，`B + j/k`（`j < k`）两两不相交，都包含于 `[-n, n+1)`，所以 `k · m(B) ≤ 2n + 1`。
    have hk : ∀ k : ℕ, (k : ℝ≥0∞) * lebesgueOuter B ≤ ENNReal.ofReal (2 * n + 1) := by
      intro k
      let T : Fin k → Set ℝ := fun j => (· + ((j : ℚ) / k : ℚ)) '' B
      have hTm : ∀ j, T j ∈ {E : Set ℝ | IsLebesgueMeasurable E} := fun j =>
        (isLebesgueMeasurable_translate hBm _).1
      have hTd : Pairwise fun i j => Disjoint (T i) (T j) := by
        intro i j hij
        refine translate_disjoint_of_subsingleton
          (fun x => (hA x).anti (inter_subset_inter_left _ inter_subset_left)) ?_
        intro h'
        apply hij
        have hk0 : (k : ℚ) ≠ 0 := by
          have := i.pos
          exact_mod_cast this.ne'
        have : ((i : ℕ) : ℚ) = (j : ℕ) := by
          field_simp at h'
          exact h'
        exact Fin.ext (by exact_mod_cast this)
      have hsub : (⋃ j, T j) ⊆ Ico (-(n : ℝ)) (n + 1) := by
        intro y hy
        obtain ⟨j, b, hb, rfl⟩ := mem_iUnion.1 hy
        have hj0 : (0 : ℝ) ≤ ((j : ℚ) / k : ℚ) := by
          push_cast
          positivity
        have hj1 : (((j : ℚ) / k : ℚ) : ℝ) < 1 := by
          have hkpos : (0 : ℝ) < k := by exact_mod_cast j.pos
          push_cast
          rw [div_lt_one hkpos]
          exact_mod_cast j.2
        exact ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩
      calc (k : ℝ≥0∞) * lebesgueOuter B = ∑ _j : Fin k, lebesgueOuter B := by simp
        _ = ∑ j, lebesgueOuter (T j) :=
            Finset.sum_congr rfl fun j _ => (lebesgueOuter_translate B _).symm
        _ = lebesgueOuter (⋃ j, T j) := (hL.finite_additive T hTm hTd).symm
        _ ≤ lebesgueOuter (Ico (-(n : ℝ)) (n + 1)) := lebesgueOuter_mono hsub
        _ = ENNReal.ofReal (2 * n + 1) := by
            rw [(lebesgueOuter_Ico_Icc (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).1]
            ring_nf
    by_contra hne
    obtain ⟨k, hk'⟩ := ENNReal.exists_nat_mul_gt hne (ENNReal.ofReal_ne_top (r := 2 * n + 1))
    exact absurd (hk k) (not_le.2 hk')
  -- `A` 是各个 `B n` 的并，由可数次可加性，`m(A) = 0`。
  have hA' : A = ⋃ n : ℕ, A ∩ Ico (-(n : ℝ)) n := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_Ico]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      exact ⟨n, hx, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    · rintro ⟨n, hx, -⟩
      exact hx
  rw [hA']
  exact lebesgueOuter_iUnion_null hCC _ hB

/-- 命题 10.1 第 2 条：设可数选择公理成立。如果 `A` 与每个等价类恰有一个公共元素，那么 `A` 是不可测集。 -/
theorem not_lebesgueMeasurable_of_unique (hCC : CountableChoice.{0}) {A : Set ℝ}
    (hA : ∀ x, ∃! a, a ∈ A ∩ ratClass x) : ¬ IsLebesgueMeasurable A := by
  intro hm
  have h0 := measure_zero_of_subsingleton hCC (fun x _ ha _ hb => (hA x).unique ha hb) hm
  -- `ℝ = ⋃_{q ∈ ℚ} (A + q)`。
  have hR : (univ : Set ℝ) = ⋃ q : ℚ, (· + (q : ℝ)) '' A := by
    refine (eq_univ_of_forall fun x => ?_).symm
    obtain ⟨a, ⟨ha, hax⟩, -⟩ := hA x
    obtain ⟨q, hq⟩ := mem_ratClass.1 hax
    exact mem_iUnion.2 ⟨-q, a, ha, by push_cast; linarith⟩
  have hnull : lebesgueOuter (univ : Set ℝ) = 0 := by
    rw [hR]
    exact lebesgueOuter_iUnion_null hCC _ fun q => by rw [lebesgueOuter_translate, h0]
  -- 但 `m(ℝ) ≥ m([0,1)) = 1`。
  have h1 : lebesgueOuter (Ico (0 : ℝ) 1) = 1 := by
    rw [(lebesgueOuter_Ico_Icc zero_le_one).1]
    simp
  have := lebesgueOuter_mono (subset_univ (Ico (0 : ℝ) 1))
  rw [h1, hnull] at this
  exact absurd this (by norm_num)

/-- 命题 10.1 第 3 条：设可数选择公理成立。每个 Vitali 集 `V` 满足 `m*(V) > 0`，
而 `V` 的每个 Lebesgue 可测子集的测度都是 `0`。 -/
theorem IsVitali.outer_pos_and_null_subsets (hCC : CountableChoice.{0}) {V : Set ℝ}
    (hV : IsVitali V) :
    0 < lebesgueOuter V ∧ ∀ E ⊆ V, IsLebesgueMeasurable E → lebesgueOuter E = 0 := by
  refine ⟨pos_iff_ne_zero.2 fun h0 => ?_, fun E hE hm => ?_⟩
  · -- 如果 `m*(V) = 0`，由定理 0.6.6 第 5 条，`V` 可测，与第 2 条矛盾。
    exact not_lebesgueMeasurable_of_unique hCC hV.2 (isLebesgueMeasurable_of_null h0)
  · refine measure_zero_of_subsingleton hCC (fun x => ?_) hm
    exact fun a ha b hb => (hV.2 x).unique ⟨hE ha.1, ha.2⟩ ⟨hE hb.1, hb.2⟩

/-! ## 定理 10.3 -/

/-- 定理 10.3：设选择公理成立，则 `𝒫(ℝ)` 上没有解决测度问题的测度。 -/
theorem not_solvesMeasureProblem_univ (hAC : AxiomOfChoice.{0}) :
    ¬ ∃ μ : Set ℝ → ℝ≥0∞, SolvesMeasureProblem univ μ := by
  rintro ⟨μ, hμ⟩
  obtain ⟨V, hV⟩ := exists_vitali hAC
  exact hV.not_mem hμ (mem_univ V)

/-- 定理 10.3（"也就是说"的形式）：设选择公理成立，则没有函数 `μ : 𝒫(ℝ) → [0, ∞]` 同时满足
`μ(∅) = 0`、可数可加性、平移不变性和 `μ([0,1)) = 1`。 -/
theorem no_translation_invariant_measure (hAC : AxiomOfChoice.{0}) :
    ¬ ∃ μ : Set ℝ → ℝ≥0∞, μ ∅ = 0 ∧
      (∀ E : ℕ → Set ℝ, Pairwise (fun i j => Disjoint (E i) (E j)) →
        μ (⋃ n, E n) = ∑' n, μ (E n)) ∧
      (∀ (A : Set ℝ) (x : ℝ), μ ((· + x) '' A) = μ A) ∧ μ (Ico 0 1) = 1 := by
  rintro ⟨μ, h0, hadd, htr, h1⟩
  refine not_solvesMeasureProblem_univ hAC ⟨μ, ?_, ?_, ?_, mem_univ _, h1⟩
  · exact ⟨mem_univ _, fun _ _ => mem_univ _, fun _ _ => mem_univ _⟩
  · exact ⟨h0, fun E _ hd => hadd E hd⟩
  · exact fun A _ x => ⟨mem_univ _, htr A x⟩

end AC.Ch10
