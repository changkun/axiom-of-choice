import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.Caratheodory
import Mathlib.Analysis.SpecificLimits.Basic
import AC.Defs

/-!
# 第 0.6 节 测度论（定理 0.6.6、0.6.7）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

Lebesgue 外测度按正文定义：`lebesgueOuter A` 是覆盖 `A` 的半开区间序列 `[a n, b n)`
（`a n ≤ b n`）的总长的下确界，值在 `[0, ∞]`（Mathlib 的 `ℝ≥0∞`）中。Lebesgue 可测、外测度、
σ-代数和测度也按正文的定义写出；Borel 集用 Mathlib 的 `borel ℝ`，即包含全部开集的最小 σ-代数。
`A + x` 写成 `(· + x) '' A`。

* 定理 0.6.6：第 1、2、3、5 条和第 4 条的 `≤` 按正文的证明。第 4 条的 `≥` 正文从略，这里用
  Mathlib 的 Lebesgue 测度 `volume`：`Real.volume_Icc`、`Real.volume_Ico` 和可数次可加性
  `MeasureTheory.measure_iUnion_le`。
* 定理 0.6.7：可数选择公理是假设 `CountableChoice.{0}`。第 1 条按正文的证明，用假设为每个
  `A n` 取一列覆盖区间，再用 `Nat.pairEquiv` 排成一列。第 2 条用 Mathlib 的 Carathéodory
  方法（`MeasureTheory.OuterMeasure.caratheodory`），按正文验证半直线 `{y | y < c}` 可测，
  再由 `borel_eq_generateFrom_Iio` 得到 Borel 集可测。第 3 条由定理 0.6.6 第 2 条得到，
  不用假设。
-/

namespace AC.Sec06

universe u

open MeasureTheory Set
open scoped ENNReal

/-- 第 0.6 节测度论：半开区间 `[a n, b n)`（`a n ≤ b n`）组成的序列，它的并集包含 `A`。 -/
def IsIcoCover (A : Set ℝ) (a b : ℕ → ℝ) : Prop :=
  (∀ n, a n ≤ b n) ∧ A ⊆ ⋃ n, Ico (a n) (b n)

/-- 第 0.6 节测度论：Lebesgue 外测度 `m*(A)`，覆盖 `A` 的半开区间序列的总长的下确界。 -/
noncomputable def lebesgueOuter (A : Set ℝ) : ℝ≥0∞ :=
  ⨅ (a : ℕ → ℝ) (b : ℕ → ℝ) (_ : IsIcoCover A a b), ∑' n, ENNReal.ofReal (b n - a n)

/-- 第 0.6 节测度论：Lebesgue 可测集，即每个 `Y` 满足 `m*(Y) = m*(Y ∩ A) + m*(Y \ A)` 的 `A`。 -/
def IsLebesgueMeasurable (A : Set ℝ) : Prop :=
  ∀ Y : Set ℝ, lebesgueOuter Y = lebesgueOuter (Y ∩ A) + lebesgueOuter (Y \ A)

/-- 第 0.6 节测度论：外测度，即 `θ ∅ = 0`、单调、对每一列子集可数次可加的 `θ`。 -/
def IsOuterMeasure {X : Type u} (θ : Set X → ℝ≥0∞) : Prop :=
  θ ∅ = 0 ∧ (∀ A B, A ⊆ B → θ A ≤ θ B) ∧ ∀ A : ℕ → Set X, θ (⋃ n, A n) ≤ ∑' n, θ (A n)

/-- 定义 0.6.7：`X` 的子集族 `𝒮` 是 σ-代数。 -/
def IsSigmaAlgebra {X : Type u} (𝒮 : Set (Set X)) : Prop :=
  ∅ ∈ 𝒮 ∧ (∀ E ∈ 𝒮, Eᶜ ∈ 𝒮) ∧ ∀ E : ℕ → Set X, (∀ n, E n ∈ 𝒮) → ⋃ n, E n ∈ 𝒮

/-- 定义 0.6.7：`μ` 是 σ-代数 `𝒮` 上的测度（`μ` 在 `𝒮` 以外的值不起作用）。 -/
def IsMeasureOn {X : Type u} (𝒮 : Set (Set X)) (μ : Set X → ℝ≥0∞) : Prop :=
  μ ∅ = 0 ∧ ∀ E : ℕ → Set X, (∀ n, E n ∈ 𝒮) → Pairwise (fun i j => Disjoint (E i) (E j)) →
    μ (⋃ n, E n) = ∑' n, μ (E n)

/-- 定理 0.6.6 的证明所用：一列覆盖 `A` 的半开区间的总长不小于 `m*(A)`。 -/
theorem lebesgueOuter_le_of_cover {A : Set ℝ} {a b : ℕ → ℝ} (h : IsIcoCover A a b) :
    lebesgueOuter A ≤ ∑' n, ENNReal.ofReal (b n - a n) :=
  iInf_le_of_le a (iInf_le_of_le b (iInf_le _ h))

/-- 定理 0.6.6 的证明所用：不超过每列覆盖 `A` 的区间的总长的数不超过 `m*(A)`。 -/
theorem le_lebesgueOuter {A : Set ℝ} {c : ℝ≥0∞}
    (h : ∀ a b, IsIcoCover A a b → c ≤ ∑' n, ENNReal.ofReal (b n - a n)) : c ≤ lebesgueOuter A :=
  le_iInf fun a => le_iInf fun b => le_iInf fun hab => h a b hab

/-- 定理 0.6.6 的证明所用：`m*(A) < c` 时有一列覆盖 `A` 的半开区间，总长小于 `c`。 -/
theorem exists_cover_lt {A : Set ℝ} {c : ℝ≥0∞} (h : lebesgueOuter A < c) :
    ∃ a b, IsIcoCover A a b ∧ ∑' n, ENNReal.ofReal (b n - a n) < c := by
  simp only [lebesgueOuter, iInf_lt_iff] at h
  obtain ⟨a, b, hab, h⟩ := h
  exact ⟨a, b, hab, h⟩

/-- 定理 0.6.6 第 1 条：`m*(∅) = 0`。 -/
theorem lebesgueOuter_empty : lebesgueOuter ∅ = 0 := by
  refine le_antisymm ?_ zero_le
  calc lebesgueOuter ∅ ≤ ∑' _n : ℕ, ENNReal.ofReal ((0 : ℝ) - 0) :=
        lebesgueOuter_le_of_cover (a := fun _ => 0) (b := fun _ => 0)
          ⟨fun _ => le_rfl, empty_subset _⟩
    _ = 0 := by simp

/-- 定理 0.6.6 第 1 条：`A ⊆ B` 推出 `m*(A) ≤ m*(B)`。 -/
theorem lebesgueOuter_mono {A B : Set ℝ} (h : A ⊆ B) : lebesgueOuter A ≤ lebesgueOuter B :=
  le_lebesgueOuter fun _ _ hab => lebesgueOuter_le_of_cover ⟨hab.1, h.trans hab.2⟩

/-- 定理 0.6.6 第 1 条：`m*(A ∪ B) ≤ m*(A) + m*(B)`。 -/
theorem lebesgueOuter_union_le (A B : Set ℝ) :
    lebesgueOuter (A ∪ B) ≤ lebesgueOuter A + lebesgueOuter B := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt => ?_
  have hε2 : ((ε / 2 : NNReal) : ℝ≥0∞) ≠ 0 := by simpa using hε.ne'
  -- 各取一列覆盖 `A` 和 `B` 的区间，总长分别小于 `m*(A) + ε/2` 和 `m*(B) + ε/2`。
  obtain ⟨a, b, hab, hA⟩ := exists_cover_lt
    (ENNReal.lt_add_right (ENNReal.add_lt_top.1 hlt).1.ne hε2)
  obtain ⟨c, d, hcd, hB⟩ := exists_cover_lt
    (ENNReal.lt_add_right (ENNReal.add_lt_top.1 hlt).2.ne hε2)
  -- 把两列交错排成一列：偶数项来自 `A` 的覆盖，奇数项来自 `B` 的覆盖。
  let e : ℕ → ℝ := fun k => if k % 2 = 0 then a (k / 2) else c (k / 2)
  let f : ℕ → ℝ := fun k => if k % 2 = 0 then b (k / 2) else d (k / 2)
  have he0 : ∀ n, e (2 * n) = a n ∧ f (2 * n) = b n := fun n => by
    have h1 : 2 * n % 2 = 0 := by omega
    have h2 : 2 * n / 2 = n := by omega
    simp [e, f, h1, h2]
  have he1 : ∀ n, e (2 * n + 1) = c n ∧ f (2 * n + 1) = d n := fun n => by
    have h1 : (2 * n + 1) % 2 = 1 := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    simp [e, f, h1, h2]
  have hcov : IsIcoCover (A ∪ B) e f := by
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hk : k % 2 = 0
      · simp only [e, f, hk, ite_true]; exact hab.1 _
      · simp only [e, f, hk, ite_false]; exact hcd.1 _
    · rintro x (hx | hx)
      · obtain ⟨n, hn⟩ := mem_iUnion.1 (hab.2 hx)
        exact mem_iUnion.2 ⟨2 * n, by rw [(he0 n).1, (he0 n).2]; exact hn⟩
      · obtain ⟨n, hn⟩ := mem_iUnion.1 (hcd.2 hx)
        exact mem_iUnion.2 ⟨2 * n + 1, by rw [(he1 n).1, (he1 n).2]; exact hn⟩
  calc lebesgueOuter (A ∪ B) ≤ ∑' k, ENNReal.ofReal (f k - e k) := lebesgueOuter_le_of_cover hcov
    _ = ∑' n, ENNReal.ofReal (b n - a n) + ∑' n, ENNReal.ofReal (d n - c n) := by
        rw [← tsum_even_add_odd ENNReal.summable ENNReal.summable]
        congr 1
        · exact tsum_congr fun n => by rw [(he0 n).1, (he0 n).2]
        · exact tsum_congr fun n => by rw [(he1 n).1, (he1 n).2]
    _ ≤ (lebesgueOuter A + (ε / 2 : NNReal)) + (lebesgueOuter B + (ε / 2 : NNReal)) :=
        add_le_add hA.le hB.le
    _ = lebesgueOuter A + lebesgueOuter B + ε := by
        rw [add_add_add_comm, ← ENNReal.coe_add, add_halves]

/-- 定理 0.6.6 第 2 条的证明所用：`m*(A + x) ≤ m*(A)`。 -/
theorem lebesgueOuter_translate_le (A : Set ℝ) (x : ℝ) :
    lebesgueOuter ((· + x) '' A) ≤ lebesgueOuter A := by
  refine le_lebesgueOuter fun a b hab => ?_
  -- 区间序列平移 `x` 后覆盖 `A + x`，总长不变。
  have hcov : IsIcoCover ((· + x) '' A) (fun n => a n + x) (fun n => b n + x) := by
    refine ⟨fun n => by linarith [hab.1 n], ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hab.2 hy)
    exact mem_iUnion.2 ⟨n, by constructor <;> linarith [hn.1, hn.2]⟩
  calc lebesgueOuter ((· + x) '' A) ≤ ∑' n, ENNReal.ofReal ((b n + x) - (a n + x)) :=
        lebesgueOuter_le_of_cover hcov
    _ = ∑' n, ENNReal.ofReal (b n - a n) := by simp

/-- 定理 0.6.6 第 2 条：每个 `A ⊆ ℝ` 和实数 `x` 满足 `m*(A + x) = m*(A)`。 -/
theorem lebesgueOuter_translate (A : Set ℝ) (x : ℝ) :
    lebesgueOuter ((· + x) '' A) = lebesgueOuter A := by
  refine le_antisymm (lebesgueOuter_translate_le A x) ?_
  have hback : (· + -x) '' ((· + x) '' A) = A := by
    rw [image_image]
    simp
  calc lebesgueOuter A = lebesgueOuter ((· + -x) '' ((· + x) '' A)) := by rw [hback]
    _ ≤ lebesgueOuter ((· + x) '' A) := lebesgueOuter_translate_le _ _

/-- 定理 0.6.6 第 3 条：`ℝ` 的可数子集的外测度是 `0`。 -/
theorem lebesgueOuter_countable {A : Set ℝ} (hA : A.Countable) : lebesgueOuter A = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact lebesgueOuter_empty
  -- 取满射 `e : ℕ → A`。
  obtain ⟨e, rfl⟩ := hA.exists_eq_range hne
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  -- 取正数 `δ n`，总和小于 `ε`；区间 `[e n, e n + δ n)` 覆盖 `A`。
  obtain ⟨δ, hδpos, hδsum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  have hcov : IsIcoCover (range e) e (fun n => e n + δ n) := by
    refine ⟨fun n => ?_, ?_⟩
    · have := NNReal.coe_pos.2 (hδpos n)
      dsimp only
      linarith
    · rintro _ ⟨n, rfl⟩
      have := NNReal.coe_pos.2 (hδpos n)
      exact mem_iUnion.2 ⟨n, le_rfl, by linarith⟩
  calc lebesgueOuter (range e) ≤ ∑' n, ENNReal.ofReal ((e n + δ n) - e n) :=
        lebesgueOuter_le_of_cover hcov
    _ = ∑' n, (δ n : ℝ≥0∞) := by simp
    _ ≤ 0 + ε := by rw [zero_add]; exact hδsum.le

/-- 定理 0.6.6 第 4 条的证明所用：`m*` 不小于 Mathlib 的 Lebesgue 测度 `volume`。 -/
theorem volume_le_lebesgueOuter (A : Set ℝ) : volume A ≤ lebesgueOuter A := by
  refine le_lebesgueOuter fun a b hab => ?_
  calc volume A ≤ volume (⋃ n, Ico (a n) (b n)) := measure_mono hab.2
    _ ≤ ∑' n, volume (Ico (a n) (b n)) := measure_iUnion_le _
    _ = ∑' n, ENNReal.ofReal (b n - a n) := by simp [Real.volume_Ico]

/-- 定理 0.6.6 第 4 条的证明所用：`a ≤ b` 时 `m*([a, b)) ≤ b - a`。 -/
theorem lebesgueOuter_Ico_le {a b : ℝ} (hab : a ≤ b) :
    lebesgueOuter (Ico a b) ≤ ENNReal.ofReal (b - a) := by
  -- 由 `[a, b)` 和一列 `[0, 0)` 组成的覆盖。
  let a' : ℕ → ℝ := fun n => if n = 0 then a else 0
  let b' : ℕ → ℝ := fun n => if n = 0 then b else 0
  have hcov : IsIcoCover (Ico a b) a' b' := by
    refine ⟨fun n => ?_, fun x hx => mem_iUnion.2 ⟨0, by simpa [a', b'] using hx⟩⟩
    by_cases hn : n = 0 <;> simp [a', b', hn, hab]
  calc lebesgueOuter (Ico a b) ≤ ∑' n, ENNReal.ofReal (b' n - a' n) := lebesgueOuter_le_of_cover hcov
    _ = ENNReal.ofReal (b' 0 - a' 0) := tsum_eq_single 0 fun n hn => by simp [a', b', hn]
    _ = ENNReal.ofReal (b - a) := by simp [a', b']

/-- 定理 0.6.6 第 4 条：`a ≤ b` 时 `m*([a, b)) = m*([a, b]) = b - a`。 -/
theorem lebesgueOuter_Ico_Icc {a b : ℝ} (hab : a ≤ b) :
    lebesgueOuter (Ico a b) = ENNReal.ofReal (b - a) ∧
      lebesgueOuter (Icc a b) = ENNReal.ofReal (b - a) := by
  refine ⟨le_antisymm (lebesgueOuter_Ico_le hab) ?_, le_antisymm ?_ ?_⟩
  · rw [← Real.volume_Ico]
    exact volume_le_lebesgueOuter _
  · -- `[a, b] ⊆ [a, b + ε)`。
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    calc lebesgueOuter (Icc a b) ≤ lebesgueOuter (Ico a (b + ε)) :=
          lebesgueOuter_mono fun x hx => ⟨hx.1, by linarith [hx.2, (NNReal.coe_pos.2 hε)]⟩
      _ ≤ ENNReal.ofReal (b + ε - a) := lebesgueOuter_Ico_le (by linarith [NNReal.coe_nonneg ε])
      _ = ENNReal.ofReal (b - a) + ε := by
          rw [show b + (ε : ℝ) - a = (b - a) + ε by ring,
            ENNReal.ofReal_add (by linarith) (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
  · rw [← Real.volume_Icc]
    exact volume_le_lebesgueOuter _

/-- 定理 0.6.6 第 5 条：`m*(A) = 0` 的集合 `A` 是 Lebesgue 可测集。 -/
theorem isLebesgueMeasurable_of_null {A : Set ℝ} (hA : lebesgueOuter A = 0) :
    IsLebesgueMeasurable A := by
  intro Y
  refine le_antisymm ?_ ?_
  · calc lebesgueOuter Y = lebesgueOuter ((Y ∩ A) ∪ (Y \ A)) := by rw [inter_union_sdiff]
      _ ≤ _ := lebesgueOuter_union_le _ _
  · calc lebesgueOuter (Y ∩ A) + lebesgueOuter (Y \ A) ≤ 0 + lebesgueOuter Y :=
          add_le_add (hA ▸ lebesgueOuter_mono inter_subset_right) (lebesgueOuter_mono sdiff_subset)
      _ = lebesgueOuter Y := zero_add _

/-- 定理 0.6.7 第 1 条的证明所用：设可数选择公理成立，则 `m*(⋃ A n) ≤ ∑ m*(A n)`。 -/
theorem lebesgueOuter_iUnion_le (hCC : CountableChoice.{0}) (A : ℕ → Set ℝ) :
    lebesgueOuter (⋃ n, A n) ≤ ∑' n, lebesgueOuter (A n) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt => ?_
  obtain ⟨δ, hδpos, hδsum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  have hfin : ∀ n, lebesgueOuter (A n) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top hlt.ne (ENNReal.le_tsum (f := fun n => lebesgueOuter (A n)) n)
  -- 对每个 `n`，覆盖 `A n`、总长小于 `m*(A n) + δ n` 的区间序列组成的集合 `S n` 非空。
  let S : ℕ → Set ((ℕ → ℝ) × (ℕ → ℝ)) := fun n =>
    {p | IsIcoCover (A n) p.1 p.2 ∧
      ∑' k, ENNReal.ofReal (p.2 k - p.1 k) < lebesgueOuter (A n) + δ n}
  have hS : ∀ n, (S n).Nonempty := fun n => by
    obtain ⟨a, b, h, hlt'⟩ :=
      exists_cover_lt (ENNReal.lt_add_right (hfin n) (ENNReal.coe_ne_zero.2 (hδpos n).ne'))
    exact ⟨(a, b), h, hlt'⟩
  -- 可数选择：为每个 `n` 取一列。
  obtain ⟨f, hf⟩ := hCC S hS
  -- 用 `ℕ × ℕ` 到 `ℕ` 的双射把可数多列排成一列。
  let a : ℕ → ℝ := fun k => (f (Nat.unpair k).1).1 (Nat.unpair k).2
  let b : ℕ → ℝ := fun k => (f (Nat.unpair k).1).2 (Nat.unpair k).2
  have hcov : IsIcoCover (⋃ n, A n) a b := by
    refine ⟨fun k => (hf _).1.1 _, fun x hx => ?_⟩
    obtain ⟨n, hxn⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 ((hf n).1.2 hxn)
    exact mem_iUnion.2 ⟨Nat.pair n j, by simpa [a, b, Nat.unpair_pair] using hj⟩
  calc lebesgueOuter (⋃ n, A n) ≤ ∑' k, ENNReal.ofReal (b k - a k) := lebesgueOuter_le_of_cover hcov
    _ = ∑' p : ℕ × ℕ, ENNReal.ofReal ((f p.1).2 p.2 - (f p.1).1 p.2) := by
        rw [← Nat.pairEquiv.tsum_eq]
        refine tsum_congr fun p => ?_
        show ENNReal.ofReal ((f (Nat.unpair (Nat.pair p.1 p.2)).1).2 (Nat.unpair (Nat.pair p.1 p.2)).2 -
          (f (Nat.unpair (Nat.pair p.1 p.2)).1).1 (Nat.unpair (Nat.pair p.1 p.2)).2) = _
        rw [Nat.unpair_pair]
    _ = ∑' n, ∑' j, ENNReal.ofReal ((f n).2 j - (f n).1 j) :=
        ENNReal.tsum_prod (f := fun n j => ENNReal.ofReal ((f n).2 j - (f n).1 j))
    _ ≤ ∑' n, (lebesgueOuter (A n) + δ n) := ENNReal.tsum_le_tsum fun n => (hf n).2.le
    _ = ∑' n, lebesgueOuter (A n) + ∑' n, (δ n : ℝ≥0∞) := ENNReal.tsum_add
    _ ≤ ∑' n, lebesgueOuter (A n) + ε := add_le_add le_rfl hδsum.le

/-- 定理 0.6.7 第 1 条：设可数选择公理成立，则 `m*` 是 `ℝ` 上的外测度。 -/
theorem isOuterMeasure_lebesgueOuter (hCC : CountableChoice.{0}) :
    IsOuterMeasure lebesgueOuter :=
  ⟨lebesgueOuter_empty, fun _ _ h => lebesgueOuter_mono h, lebesgueOuter_iUnion_le hCC⟩

/-- 定理 0.6.7 第 2 条的证明所用：每个半直线 `{y | y < c}` 是 Lebesgue 可测集。 -/
theorem isLebesgueMeasurable_Iio (c : ℝ) : IsLebesgueMeasurable (Iio c) := by
  intro Y
  refine le_antisymm ?_ ?_
  · calc lebesgueOuter Y = lebesgueOuter ((Y ∩ Iio c) ∪ (Y \ Iio c)) := by
          rw [inter_union_sdiff]
      _ ≤ _ := lebesgueOuter_union_le _ _
  · -- 覆盖 `Y` 的每个区间 `[a, b)` 在 `c` 处分成两段，总长不变。
    refine le_lebesgueOuter fun a b hab => ?_
    have h1 : lebesgueOuter (Y ∩ Iio c) ≤
        ∑' n, ENNReal.ofReal (min (b n) c - min (a n) c) := by
      refine lebesgueOuter_le_of_cover ⟨fun n => min_le_min (hab.1 n) le_rfl, fun x hx => ?_⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hab.2 hx.1)
      exact mem_iUnion.2 ⟨n, (min_le_left _ _).trans hn.1, lt_min hn.2 hx.2⟩
    have h2 : lebesgueOuter (Y \ Iio c) ≤
        ∑' n, ENNReal.ofReal (max (b n) c - max (a n) c) := by
      refine lebesgueOuter_le_of_cover ⟨fun n => max_le_max (hab.1 n) le_rfl, fun x hx => ?_⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hab.2 hx.1)
      exact mem_iUnion.2 ⟨n, max_le hn.1 (not_lt.1 hx.2), lt_of_lt_of_le hn.2 (le_max_left _ _)⟩
    calc lebesgueOuter (Y ∩ Iio c) + lebesgueOuter (Y \ Iio c)
        ≤ ∑' n, ENNReal.ofReal (min (b n) c - min (a n) c) +
            ∑' n, ENNReal.ofReal (max (b n) c - max (a n) c) := add_le_add h1 h2
      _ = ∑' n, (ENNReal.ofReal (min (b n) c - min (a n) c) +
            ENNReal.ofReal (max (b n) c - max (a n) c)) := ENNReal.tsum_add.symm
      _ = ∑' n, ENNReal.ofReal (b n - a n) := tsum_congr fun n => by
          rw [← ENNReal.ofReal_add (sub_nonneg.2 (min_le_min (hab.1 n) le_rfl))
            (sub_nonneg.2 (max_le_max (hab.1 n) le_rfl))]
          congr 1
          linarith [min_add_max (b n) c, min_add_max (a n) c]

/-- 定理 0.6.7 第 2 条的证明所用：设可数选择公理成立，由 `m*` 得到 Mathlib 的外测度结构。 -/
noncomputable def lebesgueOuterMeasure (hCC : CountableChoice.{0}) : OuterMeasure ℝ where
  measureOf := lebesgueOuter
  empty := lebesgueOuter_empty
  mono := lebesgueOuter_mono
  iUnion_nat s _ := lebesgueOuter_iUnion_le hCC s

/-- 定理 0.6.7 第 2 条：设可数选择公理成立，则 Lebesgue 可测集组成 `ℝ` 上的 σ-代数，它包含全部 Borel 集，`m` 是其上的测度。 -/
theorem lebesgue_sigmaAlgebra_measure (hCC : CountableChoice.{0}) :
    IsSigmaAlgebra {E : Set ℝ | IsLebesgueMeasurable E} ∧
      (∀ E : Set ℝ, MeasurableSet[borel ℝ] E → IsLebesgueMeasurable E) ∧
      IsMeasureOn {E : Set ℝ | IsLebesgueMeasurable E} lebesgueOuter := by
  let μ := lebesgueOuterMeasure hCC
  -- Lebesgue 可测就是对 `μ` 是 Carathéodory 可测。
  have key : ∀ E, IsLebesgueMeasurable E ↔ μ.IsCaratheodory E := fun _ => Iff.rfl
  have hle : borel ℝ ≤ μ.caratheodory := by
    rw [borel_eq_generateFrom_Iio]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨c, rfl⟩
    exact (key _).1 (isLebesgueMeasurable_Iio c)
  refine ⟨⟨(key _).2 μ.isCaratheodory_empty, fun E hE => (key _).2 (μ.isCaratheodory_compl hE),
    fun E hE => (key _).2 (μ.isCaratheodory_iUnion fun n => (key _).1 (hE n))⟩,
    fun E hE => (key _).2 (hle E hE), lebesgueOuter_empty,
    fun E hE hd => μ.f_iUnion (fun n => (key _).1 (hE n)) hd⟩

/-- 定理 0.6.7 第 3 条：`E` 是 Lebesgue 可测集时，`E + x` 也是，并且 `m(E + x) = m(E)`。 -/
theorem isLebesgueMeasurable_translate {E : Set ℝ} (hE : IsLebesgueMeasurable E) (x : ℝ) :
    IsLebesgueMeasurable ((· + x) '' E) ∧ lebesgueOuter ((· + x) '' E) = lebesgueOuter E := by
  refine ⟨fun Y => ?_, lebesgueOuter_translate E x⟩
  -- 平移 `-x` 把 `Y ∩ (E + x)`、`Y \ (E + x)` 变成 `(Y - x) ∩ E`、`(Y - x) \ E`。
  have hinj : Function.Injective (· + -x : ℝ → ℝ) := add_left_injective _
  have hback : (· + -x) '' ((· + x) '' E) = E := by
    rw [image_image]
    simp
  have h1 : (· + -x) '' (Y ∩ (· + x) '' E) = (· + -x) '' Y ∩ E := by
    rw [image_inter hinj, hback]
  have h2 : (· + -x) '' (Y \ (· + x) '' E) = (· + -x) '' Y \ E := by
    rw [image_sdiff hinj, hback]
  calc lebesgueOuter Y = lebesgueOuter ((· + -x) '' Y) := (lebesgueOuter_translate Y (-x)).symm
    _ = lebesgueOuter ((· + -x) '' Y ∩ E) + lebesgueOuter ((· + -x) '' Y \ E) := hE _
    _ = lebesgueOuter (Y ∩ (· + x) '' E) + lebesgueOuter (Y \ (· + x) '' E) := by
        rw [← h1, ← h2, lebesgueOuter_translate, lebesgueOuter_translate]

end AC.Sec06
