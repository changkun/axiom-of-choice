import Mathlib.Data.Rat.Denumerable
import AC.Ch10.Vitali

/-!
# Kolmogorov 公理与转盘上的均匀概率（定义 41.1，定理 41.1，命题 41.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* σ-代数和测度是第 0.6 节的 `AC.Sec06.IsSigmaAlgebra` 和 `AC.Sec06.IsMeasureOn`，测度写成定义在全体
  子集上、取值在 `[0, ∞]`（`ℝ≥0∞`）中的函数，它在 σ-代数以外的值不起作用。定义 41.1 的概率空间是
  `IsProbabilitySpace Σ Pr`：`Pr` 是 `Σ` 上的测度并且 `Pr Ω = 1`，这正是正文说的"概率空间就是一个
  集合连同其上的一个概率测度"。
* `[0,1)` 的子集写成 `ℝ` 的子集 `A ⊆ Ico 0 1`。`x ⊕ t` 是 `Int.fract (x + t)`，`A ⊕ t` 是 `rotate t A`。
* 定理 41.1 的三个条件写成 `IsUniformOnAll Pr`；值在 `[0, 1]` 中写作 `Pr A ≤ 1`。定理 41.1 以选择公理
  `AxiomOfChoice.{0}` 为假设，只用于由第 10 章的定理 10.1（`AC.Ch10.exists_vitali`）取 Vitali 集；其余照
  正文证明，`D = ℚ ∩ [0,1)` 的排列来自 Mathlib 的 `nonempty_equiv_of_countable`。
* 41.1 节的旋转不变性（`lebesgueOuter_rotate`）照正文由平移不变性和可加性证明，以可数选择公理为假设，
  经第 0.6 节的定理 0.6.7 得到可加性。
* 命题 41.1 以可数选择公理和"`[0,1)` 的每个子集都是 Lebesgue 可测集"为假设，照正文证明。
-/

namespace AC.Ch41

open Set AC.Sec06
open scoped ENNReal

/-! ## 定义 41.1 -/

/-- 定义 41.1（Kolmogorov 公理）：`Σ` 是 `Ω` 上的 σ-代数，`Pr` 是 `Σ` 上的测度，`Pr(Ω) = 1`。 -/
def IsProbabilitySpace {Ω : Type*} (𝒮 : Set (Set Ω)) (Pr : Set Ω → ℝ≥0∞) : Prop :=
  IsSigmaAlgebra 𝒮 ∧ IsMeasureOn 𝒮 Pr ∧ Pr univ = 1

/-! ## 转盘的旋转 -/

/-- 例 41.1：`A ⊕ t = {a ⊕ t : a ∈ A}`，其中 `a ⊕ t` 是 `a + t` 的小数部分。 -/
noncomputable def rotate (t : ℝ) (A : Set ℝ) : Set ℝ := (fun x => Int.fract (x + t)) '' A

/-- 定理 41.1 的证明所用：`A ⊕ t ⊆ [0,1)`。 -/
theorem rotate_subset (t : ℝ) (A : Set ℝ) : rotate t A ⊆ Ico 0 1 := by
  rintro _ ⟨a, -, rfl⟩
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- 定理 41.1 的三个条件：`Pr` 对 `[0,1)` 的每个子集给出 `[0,1]` 中的值，`Pr([0,1)) = 1`，对每一列两两
不相交的 `A n ⊆ [0,1)` 可数可加，对每个 `A ⊆ [0,1)` 和实数 `t` 满足 `Pr(A ⊕ t) = Pr(A)`。 -/
def IsUniformOnAll (Pr : Set ℝ → ℝ≥0∞) : Prop :=
  (∀ A ⊆ Ico (0 : ℝ) 1, Pr A ≤ 1) ∧ Pr (Ico 0 1) = 1 ∧
    (∀ A : ℕ → Set ℝ, (∀ n, A n ⊆ Ico 0 1) → Pairwise (fun i j => Disjoint (A i) (A j)) →
      Pr (⋃ n, A n) = ∑' n, Pr (A n)) ∧
    ∀ A ⊆ Ico (0 : ℝ) 1, ∀ t : ℝ, Pr (rotate t A) = Pr A

/-! ## 定理 41.1 -/

/-- 定理 41.1 的证明所用：`D = ℚ ∩ [0,1)`。 -/
def Dq : Set ℚ := {q | 0 ≤ q ∧ q < 1}

/-- 定理 41.1 的证明所用：有从 `ℕ` 到 `D` 的双射（例 0.5.2、定理 0.5.5）。 -/
theorem nonempty_equiv_Dq : Nonempty (ℕ ≃ Dq) := by
  have hinf : Dq.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (1 : ℚ) / (n + 2)) ?_ ?_
    · intro m n h
      have h' : (1 : ℚ) / (m + 2) = 1 / (n + 2) := h
      rw [one_div, one_div, inv_inj] at h'
      exact_mod_cast add_right_cancel h'
    · intro n
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)]
  have := hinf.to_subtype
  exact nonempty_equiv_of_countable

/-- 定理 41.1 的证明：Vitali 集 `V` 的各个旋转 `V ⊕ q`（`q ∈ D`）两两不相交。 -/
theorem vitali_rotate_disjoint {V : Set ℝ} (hV : Ch10.IsVitali V) {q r : ℚ} (hq : q ∈ Dq)
    (hr : r ∈ Dq) (hqr : q ≠ r) : Disjoint (rotate q V) (rotate r V) := by
  rw [Set.disjoint_left]
  rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hvw⟩
  -- `(v + q) - (w + r)` 是整数 `z`，所以 `v - w` 是有理数。
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 hvw
  have hcl : v ∈ Ch10.ratClass w := Ch10.mem_ratClass.2 ⟨r - q - z, by push_cast; linarith⟩
  -- `V` 与 `w` 所在的类只有一个公共元素，所以 `v = w`。
  have hvw' : v = w := (hV.2 w).unique ⟨hv, hcl⟩ ⟨hw, Ch10.self_mem_ratClass w⟩
  subst hvw'
  -- 于是 `r - q` 是整数；`q, r ∈ [0,1)`，所以 `q = r`。
  have hz' : ((r - q : ℚ) : ℝ) = (z : ℝ) := by push_cast; linarith
  have hzq : (r - q : ℚ) = z := by exact_mod_cast hz'
  have h1 : (z : ℚ) < 1 := by rw [← hzq]; linarith [hq.1, hr.2]
  have h2 : (-1 : ℚ) < z := by rw [← hzq]; linarith [hq.2, hr.1]
  have hz0 : z = 0 := by
    have : z < 1 := by exact_mod_cast h1
    have : -1 < z := by exact_mod_cast h2
    omega
  rw [hz0, Int.cast_zero, sub_eq_zero] at hzq
  exact hqr hzq.symm

/-- 定理 41.1 的证明：各个 `V ⊕ q`（`q ∈ D`）的并是 `[0,1)`。 -/
theorem vitali_rotate_cover {V : Set ℝ} (hV : Ch10.IsVitali V) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ∃ q ∈ Dq, x ∈ rotate q V := by
  -- `v` 是 `V` 与 `x` 所在的类的公共元素，`v - x = q'` 是有理数。
  obtain ⟨v, ⟨hvV, hvx⟩, -⟩ := hV.2 x
  obtain ⟨q', hq'⟩ := Ch10.mem_ratClass.1 hvx
  -- `q` 是 `x - v = -q'` 的小数部分。
  refine ⟨Int.fract (-q'), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, v, hvV, ?_⟩
  have hcast : ((Int.fract (-q') : ℚ) : ℝ) = x - v - (⌊-q'⌋ : ℝ) := by
    rw [← Int.self_sub_floor]
    push_cast
    linarith
  dsimp only
  rw [hcast, show v + (x - v - (⌊-q'⌋ : ℝ)) = x + ((-⌊-q'⌋ : ℤ) : ℝ) by push_cast; ring,
    Int.fract_add_intCast, Int.fract_eq_self.2 hx]

/-- 定理 41.1：设选择公理成立，则不存在函数 `Pr : 𝒫([0,1)) → [0,1]`，同时满足 `Pr([0,1)) = 1`、可数可加性
和旋转不变性。 -/
theorem not_exists_uniformOnAll (hAC : AxiomOfChoice.{0}) :
    ¬ ∃ Pr : Set ℝ → ℝ≥0∞, IsUniformOnAll Pr := by
  rintro ⟨Pr, -, h1, hadd, hrot⟩
  -- 由定理 10.1 取 Vitali 集 `V`，这是唯一用到选择公理的地方。
  obtain ⟨V, hV⟩ := Ch10.exists_vitali hAC
  obtain ⟨e⟩ := nonempty_equiv_Dq
  let Vn : ℕ → Set ℝ := fun n => rotate ((e n : ℚ) : ℝ) V
  have hd : Pairwise fun i j => Disjoint (Vn i) (Vn j) := fun i j hij =>
    vitali_rotate_disjoint hV (e i).2 (e j).2 fun h => hij (e.injective (Subtype.ext h))
  have hU : (⋃ n, Vn n) = Ico 0 1 := by
    refine Subset.antisymm (iUnion_subset fun n => rotate_subset _ _) fun x hx => ?_
    obtain ⟨q, hq, hxq⟩ := vitali_rotate_cover hV hx
    exact mem_iUnion.2 ⟨e.symm ⟨q, hq⟩, by simpa [Vn] using hxq⟩
  -- 令 `a = Pr(V)`，由旋转不变性和可数可加性，`1 = ∑ a`。
  set a := Pr V with ha
  have hsum : (1 : ℝ≥0∞) = ∑' _n : ℕ, a := by
    rw [← h1, ← hU, hadd Vn (fun n => rotate_subset _ _) hd]
    exact tsum_congr fun n => hrot V hV.1 _
  -- `a = 0` 时右边是 `0`，`a > 0` 时右边是 `∞`，都不等于 `1`。
  rcases eq_or_ne a 0 with h0 | h0
  · rw [h0, tsum_zero] at hsum
    exact one_ne_zero hsum
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero h0] at hsum
    exact ENNReal.one_ne_top hsum

/-! ## Lebesgue 测度的旋转不变性（41.1 节） -/

/-- 41.1 节：设 `A ⊆ [0,1)`，`t'` 是 `t` 的小数部分，`A₁ = A ∩ [0, 1 - t')`，`A₂ = A ∩ [1 - t', 1)`。则
`A ⊕ t` 是 `A₁ + t'` 与 `A₂ + (t' - 1)` 之并，这两个集合不相交，`A₁`、`A₂` 也不相交，并集是 `A`。 -/
theorem rotate_eq_union {A : Set ℝ} (hA0 : A ⊆ Ico 0 1) (t : ℝ) :
    rotate t A = (· + Int.fract t) '' (A ∩ Ico 0 (1 - Int.fract t)) ∪
        (· + (Int.fract t - 1)) '' (A ∩ Ico (1 - Int.fract t) 1) ∧
      Disjoint ((· + Int.fract t) '' (A ∩ Ico 0 (1 - Int.fract t)))
        ((· + (Int.fract t - 1)) '' (A ∩ Ico (1 - Int.fract t) 1)) ∧
      A = (A ∩ Ico 0 (1 - Int.fract t)) ∪ (A ∩ Ico (1 - Int.fract t) 1) ∧
      Disjoint (A ∩ Ico 0 (1 - Int.fract t)) (A ∩ Ico (1 - Int.fract t) 1) := by
  set t' := Int.fract t with ht'
  have ht0 : 0 ≤ t' := Int.fract_nonneg t
  have ht1 : t' < 1 := Int.fract_lt_one t
  -- `x ⊕ t = x ⊕ t'`。
  have hfr : ∀ x, Int.fract (x + t) = Int.fract (x + t') := fun x =>
    Int.fract_eq_fract.2 ⟨⌊t⌋, by rw [ht', ← Int.self_sub_floor]; ring⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' := hA0 ha
      change Int.fract (a + t) ∈ _
      rw [hfr]
      by_cases hat : a < 1 - t'
      · left
        refine ⟨a, ⟨ha, ha'.1, hat⟩, ?_⟩
        exact (Int.fract_eq_self.2 ⟨by linarith [ha'.1], by linarith⟩).symm
      · right
        refine ⟨a, ⟨ha, not_lt.1 hat, ha'.2⟩, ?_⟩
        have : Int.fract (a + t') = a + t' - 1 := by
          rw [show a + t' = (a + t' - 1) + ((1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast,
            Int.fract_eq_self.2 ⟨by linarith [not_lt.1 hat], by linarith [ha'.2]⟩]
          push_cast
          ring
        show a + (t' - 1) = Int.fract (a + t')
        rw [this]
        ring
    · rintro (⟨a, ⟨ha, ha1, ha2⟩, rfl⟩ | ⟨a, ⟨ha, ha1, ha2⟩, rfl⟩)
      · refine ⟨a, ha, ?_⟩
        change Int.fract (a + t) = a + t'
        rw [hfr, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
      · refine ⟨a, ha, ?_⟩
        change Int.fract (a + t) = a + (t' - 1)
        rw [hfr, show a + t' = (a + (t' - 1)) + ((1 : ℤ) : ℝ) by push_cast; ring,
          Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
  · rw [Set.disjoint_left]
    rintro _ ⟨a, ⟨-, ha, -⟩, rfl⟩ ⟨b, ⟨-, -, hb⟩, hab⟩
    simp only at hab
    linarith
  · ext x
    constructor
    · intro hx
      by_cases h : x < 1 - t'
      · exact Or.inl ⟨hx, (hA0 hx).1, h⟩
      · exact Or.inr ⟨hx, not_lt.1 h, (hA0 hx).2⟩
    · rintro (hx | hx)
      · exact hx.1
      · exact hx.1
  · rw [Set.disjoint_left]
    rintro x ⟨-, -, h1⟩ ⟨-, h2, -⟩
    linarith

/-- 41.1 节：`[0,1)` 的 Lebesgue 可测子集 `A` 转过 `t` 仍可测，测度不变：由 `rotate_eq_union`、平移不变性
（定理 0.6.7 第 3 条）和可加性。可数选择公理经定理 0.6.7 给出可加性。 -/
theorem lebesgueOuter_rotate (hCC : CountableChoice.{0}) {A : Set ℝ} (hA0 : A ⊆ Ico 0 1)
    (hA : IsLebesgueMeasurable A) (t : ℝ) :
    IsLebesgueMeasurable (rotate t A) ∧ lebesgueOuter (rotate t A) = lebesgueOuter A := by
  have hL := Ch10.lebesgue_solvesMeasureProblem hCC
  obtain ⟨hrot, hd, hA12, hd'⟩ := rotate_eq_union hA0 t
  have hIco : ∀ c d : ℝ, IsLebesgueMeasurable (Ico c d) := fun c d =>
    (lebesgue_sigmaAlgebra_measure hCC).2.1 _ measurableSet_Ico
  have hA₁ := Ch10.sigma_inter_mem hL.1 hA (hIco 0 (1 - Int.fract t))
  have hA₂ := Ch10.sigma_inter_mem hL.1 hA (hIco (1 - Int.fract t) 1)
  obtain ⟨hB₁, hm₁⟩ := isLebesgueMeasurable_translate hA₁ (Int.fract t)
  obtain ⟨hB₂, hm₂⟩ := isLebesgueMeasurable_translate hA₂ (Int.fract t - 1)
  refine ⟨hrot ▸ Ch10.sigma_union_mem hL.1 hB₁ hB₂, ?_⟩
  rw [hrot, Ch10.measure_union hL.1 hL.2.1 hB₁ hB₂ hd, hm₁, hm₂]
  conv_rhs => rw [hA12]
  rw [Ch10.measure_union hL.1 hL.2.1 hA₁ hA₂ hd']

/-! ## 命题 41.1 -/

/-- 命题 41.1：设可数选择公理成立，`[0,1)` 的每个子集都是 Lebesgue 可测集。则 `Pr(A) = m(A)` 满足定理 41.1
中的三个条件。 -/
theorem lebesgue_isUniformOnAll (hCC : CountableChoice.{0})
    (hall : ∀ A ⊆ Ico (0 : ℝ) 1, IsLebesgueMeasurable A) : IsUniformOnAll lebesgueOuter := by
  have h01 : lebesgueOuter (Ico (0 : ℝ) 1) = 1 := by
    rw [(lebesgueOuter_Ico_Icc zero_le_one).1]
    simp
  refine ⟨fun A hA => h01 ▸ lebesgueOuter_mono hA, h01, fun A hA hd => ?_, fun A hA t => ?_⟩
  · -- 由定理 0.6.7，`m` 在 Lebesgue 可测集上可数可加；由假设，`[0,1)` 的子集都在其中。
    exact (lebesgue_sigmaAlgebra_measure hCC).2.2.2 A (fun n => hall _ (hA n)) hd
  · -- 旋转不变性在 41.1 节已经对每个可测集证明。
    exact (lebesgueOuter_rotate hCC hA (hall A hA) t).2

end AC.Ch41
