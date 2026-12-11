import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import AC.Sec06.Measure

/-!
# 测度问题（定义 10.1、引理 10.1、命题 10.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

σ-代数和测度用第 0.6 节的 `AC.Sec06.IsSigmaAlgebra` 和 `AC.Sec06.IsMeasureOn`；测度写成定义在
全体子集上的函数 `μ : Set ℝ → ℝ≥0∞`，它在 σ-代数以外的值不起作用。`A + x` 写成像集 `(· + x) '' A`。

* 定义 10.1：`SolvesMeasureProblem 𝒮 μ`。
* 引理 10.1：按正文的证明，有限多个集合补上空集后用可数可加性。
* 命题 10.2：按正文的证明。短的半开区间是两个 `[0,1)` 的平移之交，长的是可数多个短的之并
  （正文用有限多个），开区间是半开区间之并；Borel 集由以有理数为端点的开区间生成，这是 Mathlib 的
  `Real.borel_eq_generateFrom_Ioo_rat`。区间的测度先对 `[0, m/n)` 算出，再用单调性夹逼。
* `lebesgue_solvesMeasureProblem`：设可数选择公理成立，第 0.6 节的 Lebesgue 测度在 Lebesgue 可测集上
  解决了测度问题。它是推论 10.1 的证明的第一句。
-/

namespace AC.Ch10

open MeasureTheory Set AC.Sec06
open scoped ENNReal

/-- 定义 10.1：`μ` 在 σ-代数 `𝒮` 上解决了测度问题：`μ` 是 `𝒮` 上的测度，有平移不变性，
`[0,1) ∈ 𝒮` 并且 `μ([0,1)) = 1`。 -/
def SolvesMeasureProblem (𝒮 : Set (Set ℝ)) (μ : Set ℝ → ℝ≥0∞) : Prop :=
  IsSigmaAlgebra 𝒮 ∧ IsMeasureOn 𝒮 μ ∧
    (∀ A ∈ 𝒮, ∀ x : ℝ, (· + x) '' A ∈ 𝒮 ∧ μ ((· + x) '' A) = μ A) ∧
    Ico 0 1 ∈ 𝒮 ∧ μ (Ico 0 1) = 1

/-- 第 10 章所用：`y ∈ A + x` 当且仅当 `y - x ∈ A`。 -/
theorem mem_translate {A : Set ℝ} {x y : ℝ} : y ∈ (· + x) '' A ↔ y - x ∈ A := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨y - x, h, by ring⟩

/-! ## σ-代数的封闭性（引理 10.1 第 2 条的证明所用） -/

section Sigma

variable {𝒮 : Set (Set ℝ)}

/-- 引理 10.1 的证明所用：σ-代数对两个集合的并封闭。 -/
theorem sigma_union_mem (h : IsSigmaAlgebra 𝒮) {A B : Set ℝ} (hA : A ∈ 𝒮) (hB : B ∈ 𝒮) :
    A ∪ B ∈ 𝒮 := by
  have : (⋃ n : ℕ, if n = 0 then A else B) = A ∪ B := by
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨n, hn⟩
      by_cases h0 : n = 0
      · simp only [h0, ite_true] at hn; exact Or.inl hn
      · simp only [h0, ite_false] at hn; exact Or.inr hn
    · rintro (hx | hx)
      · exact ⟨0, by simpa using hx⟩
      · exact ⟨1, by simpa using hx⟩
  rw [← this]
  exact h.2.2 _ fun n => by split_ifs <;> assumption

/-- 引理 10.1 的证明所用：σ-代数对两个集合的交封闭。 -/
theorem sigma_inter_mem (h : IsSigmaAlgebra 𝒮) {A B : Set ℝ} (hA : A ∈ 𝒮) (hB : B ∈ 𝒮) :
    A ∩ B ∈ 𝒮 := by
  have := h.2.1 _ (sigma_union_mem h (h.2.1 _ hA) (h.2.1 _ hB))
  rwa [compl_union, compl_compl, compl_compl] at this

/-- 引理 10.1 的证明所用：σ-代数对差集封闭。 -/
theorem sigma_diff_mem (h : IsSigmaAlgebra 𝒮) {A B : Set ℝ} (hA : A ∈ 𝒮) (hB : B ∈ 𝒮) :
    A \ B ∈ 𝒮 :=
  sigma_inter_mem h hA (h.2.1 _ hB)

end Sigma

/-! ## 测度的有限可加性和单调性 -/

section Measure

variable {𝒮 : Set (Set ℝ)} {μ : Set ℝ → ℝ≥0∞}

/-- 引理 10.1 第 1 条的证明：σ-代数上的测度有限可加。补上空集，用可数可加性。 -/
theorem measure_iUnion_fin (h𝒮 : IsSigmaAlgebra 𝒮) (hμ : IsMeasureOn 𝒮 μ) {k : ℕ}
    (A : Fin k → Set ℝ) (hA : ∀ i, A i ∈ 𝒮) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    μ (⋃ i, A i) = ∑ i, μ (A i) := by
  -- `E n = A n`（`n < k`），否则 `E n = ∅`。
  let E : ℕ → Set ℝ := fun n => if hn : n < k then A ⟨n, hn⟩ else ∅
  have hE : ∀ n, E n ∈ 𝒮 := fun n => by
    simp only [E]
    split_ifs
    · exact hA _
    · exact h𝒮.1
  have hEd : Pairwise fun i j => Disjoint (E i) (E j) := by
    intro i j hij
    simp only [E]
    split_ifs with hi hj
    · exact hd fun h => hij (congrArg Fin.val h)
    all_goals simp
  have hU : (⋃ n, E n) = ⋃ i, A i := by
    ext x
    simp only [mem_iUnion, E]
    constructor
    · rintro ⟨n, hn⟩
      split_ifs at hn with h
      · exact ⟨_, hn⟩
      · exact absurd hn (notMem_empty x)
    · rintro ⟨i, hi⟩
      exact ⟨i.1, by simpa [i.2] using hi⟩
  rw [← hU, hμ.2 E hE hEd, tsum_eq_sum (s := Finset.range k)]
  · rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [E, i.2]
  · intro n hn
    have : ¬ n < k := fun h => hn (Finset.mem_range.2 h)
    simp [E, this, hμ.1]

/-- 引理 10.1 第 1 条的特例：两个不相交的集合。 -/
theorem measure_union (h𝒮 : IsSigmaAlgebra 𝒮) (hμ : IsMeasureOn 𝒮 μ) {A B : Set ℝ}
    (hA : A ∈ 𝒮) (hB : B ∈ 𝒮) (hd : Disjoint A B) : μ (A ∪ B) = μ A + μ B := by
  have hU : (⋃ i, ![A, B] i) = A ∪ B := by
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (hx | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
  have := measure_iUnion_fin h𝒮 hμ (k := 2) ![A, B] (fun i => by fin_cases i <;> assumption)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [hd.symm])
  simpa [Fin.sum_univ_two, hU] using this

/-- 引理 10.1 第 2 条的证明：σ-代数上的测度单调。 -/
theorem measure_mono_of_mem (h𝒮 : IsSigmaAlgebra 𝒮) (hμ : IsMeasureOn 𝒮 μ) {A B : Set ℝ}
    (hA : A ∈ 𝒮) (hB : B ∈ 𝒮) (hAB : A ⊆ B) : μ A ≤ μ B := by
  -- `B` 是 `A` 与 `B \ A` 的不相交并。
  have h := measure_union h𝒮 hμ hA (sigma_diff_mem h𝒮 hB hA) disjoint_sdiff_right
  rw [union_sdiff_cancel hAB] at h
  rw [h]
  exact le_self_add

end Measure

/-! ## 引理 10.1 -/

section Lemma101

variable {𝒮 : Set (Set ℝ)} {μ : Set ℝ → ℝ≥0∞}

/-- 引理 10.1 第 1 条：有限可加性。`A 0, …, A (k-1)` 属于 `𝒮` 并且两两不相交时，
并集的测度等于各自测度的和。 -/
theorem SolvesMeasureProblem.finite_additive (h : SolvesMeasureProblem 𝒮 μ) {k : ℕ}
    (A : Fin k → Set ℝ) (hA : ∀ i, A i ∈ 𝒮) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    μ (⋃ i, A i) = ∑ i, μ (A i) :=
  measure_iUnion_fin h.1 h.2.1 A hA hd

/-- 引理 10.1 第 2 条：单调性。 -/
theorem SolvesMeasureProblem.mono (h : SolvesMeasureProblem 𝒮 μ) {A B : Set ℝ} (hA : A ∈ 𝒮)
    (hB : B ∈ 𝒮) (hAB : A ⊆ B) : μ A ≤ μ B :=
  measure_mono_of_mem h.1 h.2.1 hA hB hAB

/-- 引理 10.1 第 3 条：对每个实数 `a`，`[a, a+1) ∈ 𝒮` 并且 `μ([a, a+1)) = 1`。 -/
theorem SolvesMeasureProblem.measure_Ico_add_one (h : SolvesMeasureProblem 𝒮 μ) (a : ℝ) :
    Ico a (a + 1) ∈ 𝒮 ∧ μ (Ico a (a + 1)) = 1 := by
  -- `[a, a+1) = [0,1) + a`。
  have he : (· + a) '' Ico (0 : ℝ) 1 = Ico a (a + 1) := by
    rw [image_add_const_Ico, zero_add, add_comm]
  obtain ⟨hmem, hμ⟩ := h.2.2.1 _ h.2.2.2.1 a
  rw [he] at hmem hμ
  exact ⟨hmem, hμ.trans h.2.2.2.2⟩

/-- 引理 10.1 第 3 条：`[-1, 2) ∈ 𝒮` 并且 `μ([-1, 2)) = 3`。 -/
theorem SolvesMeasureProblem.measure_Ico_neg_one_two (h : SolvesMeasureProblem 𝒮 μ) :
    Ico (-1 : ℝ) 2 ∈ 𝒮 ∧ μ (Ico (-1 : ℝ) 2) = 3 := by
  -- `[-1, 2)` 是 `[-1, 0)`、`[0, 1)`、`[1, 2)` 的不相交并。
  obtain ⟨h1, e1⟩ := h.measure_Ico_add_one (-1)
  obtain ⟨h2, e2⟩ := h.measure_Ico_add_one 0
  obtain ⟨h3, e3⟩ := h.measure_Ico_add_one 1
  norm_num at h1 e1 h2 e2 h3 e3
  have hu : Ico (-1 : ℝ) 2 = (Ico (-1) 0 ∪ Ico 0 1) ∪ Ico 1 2 := by
    rw [Ico_union_Ico_eq_Ico (by norm_num) (by norm_num),
      Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)]
  have hm12 : Ico (-1 : ℝ) 0 ∪ Ico 0 1 ∈ 𝒮 := sigma_union_mem h.1 h1 h2
  refine ⟨hu ▸ sigma_union_mem h.1 hm12 h3, ?_⟩
  rw [hu, measure_union h.1 h.2.1 hm12 h3, measure_union h.1 h.2.1 h1 h2, e1, e2, e3]
  · norm_num
  · exact Ico_disjoint_Ico_same
  · rw [Ico_union_Ico_eq_Ico (by norm_num) (by norm_num)]
    exact Ico_disjoint_Ico_same

end Lemma101

/-! ## Lebesgue 测度解决了测度问题（推论 10.1 的证明的第一句） -/

/-- 推论 10.1 的证明：设可数选择公理成立，第 0.6 节的 Lebesgue 测度 `m` 在 Lebesgue 可测集组成的
σ-代数上解决了测度问题。 -/
theorem lebesgue_solvesMeasureProblem (hCC : AC.CountableChoice.{0}) :
    SolvesMeasureProblem {E : Set ℝ | IsLebesgueMeasurable E} lebesgueOuter := by
  obtain ⟨hσ, hborel, hμ⟩ := lebesgue_sigmaAlgebra_measure hCC
  refine ⟨hσ, hμ, fun A hA x => isLebesgueMeasurable_translate hA x, hborel _ ?_, ?_⟩
  · exact measurableSet_Ico
  · rw [(lebesgueOuter_Ico_Icc zero_le_one).1]
    simp

/-! ## 命题 10.2 -/

section Prop102

variable {𝒮 : Set (Set ℝ)} {μ : Set ℝ → ℝ≥0∞}

/-- 命题 10.2 的证明所用：`d - c ≤ 1` 时 `[c, d) ∈ 𝒮`。`c < d` 时
`[c, d) = [c, c+1) ∩ [d-1, d)`，两者都是 `[0,1)` 的平移。 -/
theorem SolvesMeasureProblem.Ico_mem_of_le_one (h : SolvesMeasureProblem 𝒮 μ) {c d : ℝ}
    (hcd : d - c ≤ 1) : Ico c d ∈ 𝒮 := by
  rcases le_or_gt d c with hle | hlt
  · rw [Ico_eq_empty (not_lt.2 hle)]
    exact h.1.1
  · have he : Ico c d = Ico c (c + 1) ∩ Ico (d - 1 + 1 - 1) d := by
      ext x
      simp only [mem_Ico, mem_inter_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, by linarith⟩, by linarith, h2⟩
      · rintro ⟨⟨h1, _⟩, _, h2⟩
        exact ⟨h1, h2⟩
    rw [he]
    refine sigma_inter_mem h.1 (h.measure_Ico_add_one c).1 ?_
    have := (h.measure_Ico_add_one (d - 1)).1
    rwa [show d - 1 + 1 = d by ring, show d - 1 = d - 1 + 1 - 1 by ring] at this

/-- 命题 10.2 的证明所用：每个半开区间 `[a, b)` 属于 `𝒮`。它是可数多个长度不超过 `1` 的
半开区间 `[a + n, min b (a + n + 1))` 的并。 -/
theorem SolvesMeasureProblem.Ico_mem (h : SolvesMeasureProblem 𝒮 μ) (a b : ℝ) :
    Ico a b ∈ 𝒮 := by
  have he : Ico a b = ⋃ n : ℕ, Ico (a + n) (min b (a + n + 1)) := by
    ext x
    simp only [mem_Ico, mem_iUnion, lt_min_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⌊x - a⌋₊, ?_, h2, ?_⟩
      · have := Nat.floor_le (sub_nonneg.2 h1)
        linarith
      · have := Nat.lt_floor_add_one (x - a)
        linarith
    · rintro ⟨n, h1, h2, -⟩
      exact ⟨by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], h2⟩
  rw [he]
  refine h.1.2.2 _ fun n => h.Ico_mem_of_le_one ?_
  have := min_le_right b (a + n + 1)
  linarith

/-- 命题 10.2 的证明所用：每个开区间 `(a, b)` 属于 `𝒮`。`a < b` 时它是
`[a + (b-a)/(n+2), b)` 的并。 -/
theorem SolvesMeasureProblem.Ioo_mem (h : SolvesMeasureProblem 𝒮 μ) (a b : ℝ) :
    Ioo a b ∈ 𝒮 := by
  rcases le_or_gt b a with hle | hlt
  · rw [Ioo_eq_empty (not_lt.2 hle)]
    exact h.1.1
  have he : Ioo a b = ⋃ n : ℕ, Ico (a + (b - a) / (n + 2)) b := by
    ext x
    simp only [mem_Ioo, mem_Ico, mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩
      -- 取 `n` 使 `(b - a)/(n + 2) < x - a`。
      obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (x - a))
      refine ⟨n, ?_, h2⟩
      have hxa : 0 < x - a := by linarith
      have hn2 : (0 : ℝ) < n + 2 := by positivity
      rw [div_lt_iff₀ hxa] at hn
      have : (b - a) / (n + 2) ≤ x - a := by
        rw [div_le_iff₀ hn2]
        nlinarith
      linarith
    · rintro ⟨n, h1, h2⟩
      have : 0 < (b - a) / (n + 2) := div_pos (by linarith) (by positivity)
      exact ⟨by linarith, h2⟩
  rw [he]
  exact h.1.2.2 _ fun n => h.Ico_mem _ _

/-- 命题 10.2 的证明所用：`m` 个两两不相交的平移 `[j/n, (j+1)/n)` 的并是 `[0, m/n)`，
所以 `μ([0, m/n)) = m · μ([0, 1/n))`。 -/
theorem SolvesMeasureProblem.measure_Ico_nat_div (h : SolvesMeasureProblem 𝒮 μ) (m n : ℕ)
    (hn : 0 < n) : μ (Ico 0 ((m : ℝ) / n)) = m * μ (Ico 0 (1 / (n : ℝ))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  -- 第 `j` 块是 `[0, 1/n)` 平移 `j/n`。
  let A : Fin m → Set ℝ := fun j => (· + (j : ℝ) / n) '' Ico 0 (1 / (n : ℝ))
  have hA : ∀ j : Fin m, A j = Ico ((j : ℝ) / n) (((j : ℝ) + 1) / n) := fun j => by
    simp only [A, image_add_const_Ico, zero_add]
    congr 1
    field_simp
    ring
  have hmem : ∀ j, A j ∈ 𝒮 := fun j => (h.2.2.1 _ (h.Ico_mem _ _) _).1
  have hμA : ∀ j, μ (A j) = μ (Ico 0 (1 / (n : ℝ))) := fun j => (h.2.2.1 _ (h.Ico_mem _ _) _).2
  have hd : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j hij
    rw [hA, hA, Set.disjoint_iff]
    rintro x ⟨⟨h1, h2⟩, h3, h4⟩
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hlt
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hlt
      have : ((i : ℝ) + 1) / n ≤ (j : ℝ) / n := div_le_div_of_nonneg_right this hn'.le
      linarith
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hlt
      have : ((j : ℝ) + 1) / n ≤ (i : ℝ) / n := div_le_div_of_nonneg_right this hn'.le
      linarith
  have hU : (⋃ j, A j) = Ico 0 ((m : ℝ) / n) := by
    ext x
    simp only [mem_iUnion, hA, mem_Ico]
    constructor
    · rintro ⟨j, h1, h2⟩
      refine ⟨le_trans (by positivity) h1, lt_of_lt_of_le h2 ?_⟩
      apply div_le_div_of_nonneg_right _ hn'.le
      exact_mod_cast j.2
    · rintro ⟨h1, h2⟩
      -- `j = ⌊n x⌋`。
      have hj : ⌊x * n⌋₊ < m := by
        rw [Nat.floor_lt (by positivity)]
        rwa [lt_div_iff₀ hn'] at h2
      refine ⟨⟨_, hj⟩, ?_, ?_⟩
      · rw [div_le_iff₀ hn']
        exact Nat.floor_le (by positivity)
      · rw [lt_div_iff₀ hn']
        exact Nat.lt_floor_add_one _
  rw [← hU, h.finite_additive A hmem hd]
  simp [hμA]

/-- 命题 10.2 的证明所用：`μ([0, m/n)) = m/n`。 -/
theorem SolvesMeasureProblem.measure_Ico_zero_nat_div (h : SolvesMeasureProblem 𝒮 μ) (m n : ℕ)
    (hn : 0 < n) : μ (Ico 0 ((m : ℝ) / n)) = ENNReal.ofReal ((m : ℝ) / n) := by
  -- 先取 `m = n`：`n · μ([0, 1/n)) = 1`。
  have h1 := h.measure_Ico_nat_div n n hn
  rw [div_self (Nat.cast_pos.2 hn).ne', h.2.2.2.2] at h1
  have hc : μ (Ico 0 (1 / (n : ℝ))) = (n : ℝ≥0∞)⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h1.symm)
  rw [h.measure_Ico_nat_div m n hn, hc, ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hn),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]

/-- 命题 10.2：设 `μ` 在 σ-代数 `𝒮` 上解决了测度问题，则 `𝒮` 包含全部 Borel 集，
并且对实数 `a < b`，`μ([a, b)) = b - a`。 -/
theorem SolvesMeasureProblem.borel_and_Ico (h : SolvesMeasureProblem 𝒮 μ) :
    (∀ E : Set ℝ, MeasurableSet[borel ℝ] E → E ∈ 𝒮) ∧
      ∀ a b : ℝ, a < b → μ (Ico a b) = ENNReal.ofReal (b - a) := by
  refine ⟨fun E hE => ?_, fun a b hab => ?_⟩
  · -- 把 `𝒮` 看作 Mathlib 的可测结构；Borel 集由以有理数为端点的开区间生成。
    let ms : MeasurableSpace ℝ :=
      { MeasurableSet' := (· ∈ 𝒮), measurableSet_empty := h.1.1,
        measurableSet_compl := h.1.2.1, measurableSet_iUnion := h.1.2.2 }
    have hle : borel ℝ ≤ ms := by
      rw [Real.borel_eq_generateFrom_Ioo_rat]
      refine MeasurableSpace.generateFrom_le ?_
      intro t ht
      simp only [mem_iUnion, mem_singleton_iff] at ht
      obtain ⟨p, q, -, rfl⟩ := ht
      exact h.Ioo_mem _ _
    exact hle E hE
  · -- 由平移不变性，`μ([a, b)) = μ([0, d))`，`d = b - a`。
    set d := b - a with hd
    have hdpos : 0 < d := by rw [hd]; linarith
    have htr : μ (Ico a b) = μ (Ico 0 d) := by
      have := (h.2.2.1 _ (h.Ico_mem 0 d) a).2
      rwa [image_add_const_Ico, zero_add, hd, sub_add_cancel] at this
    rw [htr]
    -- 对每个 `n ≥ 1`，取 `k = ⌊d n⌋`：`k/n ≤ d < (k+1)/n`，由单调性夹逼。
    have hbound : ∀ n : ℕ, 0 < n →
        ENNReal.ofReal ((⌊d * n⌋₊ : ℝ) / n) ≤ μ (Ico 0 d) ∧
          μ (Ico 0 d) ≤ ENNReal.ofReal (((⌊d * n⌋₊ + 1 : ℕ) : ℝ) / n) := by
      intro n hn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      refine ⟨?_, ?_⟩
      · rw [← h.measure_Ico_zero_nat_div _ _ hn]
        refine h.mono (h.Ico_mem _ _) (h.Ico_mem _ _) (Ico_subset_Ico le_rfl ?_)
        rw [div_le_iff₀ hn']
        exact Nat.floor_le (by positivity)
      · rw [← h.measure_Ico_zero_nat_div _ _ hn]
        refine h.mono (h.Ico_mem _ _) (h.Ico_mem _ _) (Ico_subset_Ico le_rfl ?_)
        rw [le_div_iff₀ hn']
        push_cast
        exact (Nat.lt_floor_add_one _).le
    have hfin : μ (Ico 0 d) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 1 one_pos).2
    rw [← ENNReal.ofReal_toReal hfin]
    congr 1
    set t := (μ (Ico 0 d)).toReal
    -- `|t - d| ≤ 1/n` 对每个 `n ≥ 1` 成立。
    have hclose : ∀ n : ℕ, 0 < n → d - 1 / n ≤ t ∧ t ≤ d + 1 / n := by
      intro n hn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      obtain ⟨h1, h2⟩ := hbound n hn
      have hk := Nat.floor_le (show 0 ≤ d * n by positivity)
      have hk' := Nat.lt_floor_add_one (d * n)
      have e1 : (⌊d * n⌋₊ : ℝ) / n ≤ t := by
        rw [← ENNReal.ofReal_le_iff_le_toReal hfin]
        exact h1
      have e2 : t ≤ ((⌊d * n⌋₊ + 1 : ℕ) : ℝ) / n := by
        rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_toReal hfin]
        exact h2
      push_cast at e2
      constructor
      · have e3 : d - 1 / n = (d * n - 1) / n := by field_simp
        have : d - 1 / n ≤ (⌊d * n⌋₊ : ℝ) / n := by
          rw [e3]
          exact div_le_div_of_nonneg_right (by linarith) hn'.le
        linarith
      · have e3 : d + 1 / n = (d * n + 1) / n := by field_simp
        have : ((⌊d * n⌋₊ : ℝ) + 1) / n ≤ d + 1 / n := by
          rw [e3]
          exact div_le_div_of_nonneg_right (by linarith) hn'.le
        linarith
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
      (le_of_forall_pos_lt_add fun ε hε => ?_)
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have := (hclose (n + 1) n.succ_pos).2
      push_cast at this
      linarith
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have := (hclose (n + 1) n.succ_pos).1
      push_cast at this
      linarith

end Prop102

end AC.Ch10
