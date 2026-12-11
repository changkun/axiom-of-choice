import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.SetTheory.Cardinal.Regular
import AC.Defs
import AC.Sec06.Measure

/-!
# 全体子集上的测度（第 23 章 23.1 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 条件 (M1)：`IsProbabilityOnAll μ`，用第 0.6 节的 `AC.Sec06.IsMeasureOn` 写出：`μ` 在全体子集组成的
  σ-代数 `Set.univ` 上可数可加，`μ ∅ = 0`，`μ X = 1`。`μ` 的值写在 `[0, ∞]`（Mathlib 的 `ℝ≥0∞`）中，
  由单调性，它们都在 `[0, 1]` 中（`IsProbabilityOnAll.le_one`）。条件 (M2) 写作 `∀ x, μ {x} = 0`。
* `IsProbabilityOnAll.toMeasure`：满足 (M1) 的 `μ` 是 Mathlib 意义下的测度，可测集取全体子集；
  测度的有限可加性、单调性等由此引用 Mathlib 的定理。
* 定理 23.1：选择公理是假设 `AxiomOfChoice.{u}`，用于为每个 `α` 取定一个从 `α` 之前的元素到自然数的
  单射。论证照正文的 Ulam 矩阵，对每个线序集写出：它不可数，每个元素之前只有可数多个元素。
  `ω₁` 写成 Mathlib 的 `ω₁.ToType`，即序型为 `ω₁` 的良序集。
* 定理 23.2：只有陈述 `UlamTheorem`。
-/

namespace AC.Ch23

universe u

open Set MeasureTheory Cardinal Ordinal Function
open scoped ENNReal

variable {X : Type u}

/-! ### 条件 (M1) 和 (M2) -/

/-- 23.1 节的条件 (M1)：`μ` 是 `X` 的全体子集上的概率测度：`μ ∅ = 0`，并且可数可加
（第 0.6 节的 `IsMeasureOn`，σ-代数取全体子集 `univ`），`μ X = 1`。 -/
def IsProbabilityOnAll (μ : Set X → ℝ≥0∞) : Prop :=
  AC.Sec06.IsMeasureOn (univ : Set (Set X)) μ ∧ μ univ = 1

namespace IsProbabilityOnAll

variable {μ : Set X → ℝ≥0∞} (hμ : IsProbabilityOnAll μ)
include hμ

/-- 23.1 节所用：满足 (M1) 的 `μ` 给出 Mathlib 的测度，可测集取全体子集（`⊤`）。 -/
noncomputable def toMeasure : @Measure X ⊤ :=
  @Measure.ofMeasurable X ⊤ (fun s _ => μ s) hμ.1.1
    (fun f _ hd => hμ.1.2 f (fun _ => trivial) hd)

/-- 23.1 节所用：`toMeasure` 在每个子集上的值就是 `μ` 的值。 -/
theorem toMeasure_apply (s : Set X) : hμ.toMeasure s = μ s :=
  @Measure.ofMeasurable_apply X ⊤ _ _ _ s (MeasurableSpace.measurableSet_top)

/-- 23.1 节所用：`toMeasure` 是概率测度。 -/
theorem isProbabilityMeasure : @IsProbabilityMeasure X ⊤ hμ.toMeasure :=
  @IsProbabilityMeasure.mk X ⊤ _ (by rw [toMeasure_apply]; exact hμ.2)

/-- 23.1 节：`μ` 单调。 -/
theorem mono {A B : Set X} (h : A ⊆ B) : μ A ≤ μ B := by
  rw [← hμ.toMeasure_apply, ← hμ.toMeasure_apply]
  exact @measure_mono X _ _ _ _ _ _ h

/-- 23.1 节：`μ` 的值都不超过 `1`，所以 `μ` 的值域在 `[0, 1]` 中。 -/
theorem le_one (A : Set X) : μ A ≤ 1 :=
  hμ.2 ▸ hμ.mono (subset_univ A)

/-- 23.1 节：设 `μ` 还满足 (M2)，则 `X` 的每个可数子集的测度都是 `0`。 -/
theorem countable_null (h2 : ∀ x, μ {x} = 0) {S : Set X} (hS : S.Countable) : μ S = 0 := by
  let _ : MeasurableSpace X := ⊤
  rw [← hμ.toMeasure_apply, ← biUnion_of_singleton S]
  exact (measure_biUnion_null_iff hS).2 fun x _ => (hμ.toMeasure_apply {x}).trans (h2 x)

end IsProbabilityOnAll

/-! ### 定理 23.1 -/

/-- 定理 23.1 的证明：设选择公理成立，`X` 是不可数的线序集，它的每个元素之前只有可数多个元素。
则 `X` 上没有满足 (M1) 和 (M2) 的 `μ`。第一步用选择公理取定单射 `f α`，排出 Ulam 矩阵
`A n ξ = {α | ξ < α ∧ f α ξ = n}`；第二步证明每个 `Ξ n k` 是有限集，`X` 是它们的并。 -/
theorem no_measure_of_countable_Iio (hAC : AxiomOfChoice.{u}) [LinearOrder X]
    (hX : ¬ Countable X) (hI : ∀ α : X, (Iio α).Countable) (μ : Set X → ℝ≥0∞)
    (hμ : IsProbabilityOnAll μ) (h2 : ∀ x, μ {x} = 0) : False := by
  let _ : MeasurableSpace X := ⊤
  let m := hμ.toMeasure
  have := hμ.isProbabilityMeasure
  have hm : ∀ s, m s = μ s := hμ.toMeasure_apply
  -- 第一步：由选择公理，对每个 `α` 取一个在 `α` 之前的元素上为单射的 `f α : X → ℕ`。
  obtain ⟨f, hf⟩ := hAC (fun α : X => {g : X → ℕ | InjOn g (Iio α)}) fun α => by
    obtain ⟨g, hg⟩ := (hI α).exists_injective_nat'
    classical
    refine ⟨fun x => if hx : x ∈ Iio α then g ⟨x, hx⟩ else 0, fun x hx y hy hxy => ?_⟩
    simp only [hx, hy, dite_true] at hxy
    exact congrArg Subtype.val (hg hxy)
  -- 第 `n` 行第 `ξ` 列的集合。
  let A : ℕ → X → Set X := fun n ξ => {α | ξ < α ∧ f α ξ = n}
  -- (a) 同一行的集合两两不相交。
  have hrow : ∀ n, Pairwise (Disjoint on A n) := by
    intro n ξ η hne
    rw [Function.onFun, Set.disjoint_left]
    rintro α ⟨hξ, hfξ⟩ ⟨hη, hfη⟩
    exact hne (hf α hξ hη (hfξ.trans hfη.symm))
  -- 同一列的集合也两两不相交。
  have hcol : ∀ ξ, Pairwise (Disjoint on fun n => A n ξ) := by
    intro ξ n n' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro α ⟨_, hn⟩ ⟨_, hn'⟩
    exact hne (hn.symm.trans hn')
  -- (b) 第 `ξ` 列的并集是 `{α | ξ < α}`。
  have hunion : ∀ ξ, (⋃ n, A n ξ) = Ioi ξ := by
    intro ξ
    ext α
    simp only [mem_iUnion, mem_ofPred_eq, mem_Ioi, A]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩
  -- 第二步：每一列中有测度为正的集合，测度大于某个 `1 / (k + 1)`。
  have hpos : ∀ ξ, ∃ n k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ < m (A n ξ) := by
    intro ξ
    -- 补集 `ξ + 1 = {α | α ≤ ξ}` 可数，测度为 `0`，所以第 `ξ` 列的并集测度为 `1`。
    have hc : μ (Iic ξ) = 0 := hμ.countable_null h2 (by
      rw [← Iio_union_right]
      exact (hI ξ).union (countable_singleton ξ))
    have h1 : m (⋃ n, A n ξ) = 1 := by
      rw [hunion, ← compl_Iic, prob_compl_eq_one_sub (MeasurableSpace.measurableSet_top), hm, hc,
        tsub_zero]
    rw [measure_iUnion (hcol ξ) fun _ => MeasurableSpace.measurableSet_top] at h1
    -- 可数多个测度之和为 `1`，其中有一项为正。
    obtain ⟨n, hn⟩ : ∃ n, m (A n ξ) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simp [hcon] at h1
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hn
    refine ⟨n, k, lt_of_le_of_lt ?_ hk⟩
    gcongr
    exact le_self_add
  -- `Ξ n k = {ξ | m (A n ξ) > 1 / (k + 1)}` 的元素不到 `k + 1` 个。
  let Ξ : ℕ → ℕ → Set X := fun n k => {ξ | ((k : ℝ≥0∞) + 1)⁻¹ < m (A n ξ)}
  have hfin : ∀ n k, (Ξ n k).Finite := by
    intro n k
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 1)
    -- `t` 中的 `k + 1` 个集合两两不相交，测度之和大于 `(k + 1) · 1 / (k + 1) = 1`。
    have hsum : m (⋃ ξ ∈ t, A n ξ) = ∑ ξ ∈ t, m (A n ξ) :=
      measure_biUnion_finset (fun ξ _ η _ hne => hrow n hne)
        fun _ _ => MeasurableSpace.measurableSet_top
    have hlt : ∑ _ξ ∈ t, ((k : ℝ≥0∞) + 1)⁻¹ < ∑ ξ ∈ t, m (A n ξ) := by
      refine ENNReal.sum_lt_sum_of_nonempty ?_ fun ξ hξ => ht hξ
      rw [← Finset.card_pos, hcard]
      exact Nat.succ_pos k
    rw [Finset.sum_const, hcard, _root_.nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      ENNReal.mul_inv_cancel (by simp) (by simp), ← hsum] at hlt
    exact absurd (prob_le_one (μ := m)) (not_le.2 hlt)
  -- `X` 是可数多个有限集 `Ξ n k` 的并，所以可数，矛盾。
  have hcover : (univ : Set X) ⊆ ⋃ n, ⋃ k, Ξ n k := by
    intro ξ _
    obtain ⟨n, k, h⟩ := hpos ξ
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨k, h⟩⟩
  have hcount : (univ : Set X).Countable :=
    (countable_iUnion fun n => countable_iUnion fun k => (hfin n k).countable).mono hcover
  exact hX (countable_univ_iff.1 hcount)

/-- 定理 23.1（Ulam）：设选择公理成立。不存在满足 (M1) 和 (M2) 的 `μ : 𝒫(ω₁) → [0, 1]`。
`ω₁` 不可数，每个小于 `ω₁` 的序数可数，再用 `no_measure_of_countable_Iio`。 -/
theorem no_measure_omega_one (hAC : AxiomOfChoice.{u}) :
    ¬ ∃ μ : Set (ω₁ : Ordinal.{u}).ToType → ℝ≥0∞, IsProbabilityOnAll μ ∧ ∀ x, μ {x} = 0 := by
  rintro ⟨μ, hμ, h2⟩
  have hω : (ω₁ : Ordinal.{u}) = (ℵ₁ : Cardinal.{u}).ord := (ord_aleph 1).symm
  refine no_measure_of_countable_Iio hAC ?_ ?_ μ hμ h2
  · -- `ω₁` 不可数。
    intro hc
    have h1 : #(ω₁ : Ordinal.{u}).ToType ≤ ℵ₀ := Cardinal.mk_le_aleph0
    rw [hω, mk_ord_toType] at h1
    exact absurd h1 (not_le.2 aleph0_lt_aleph_one)
  · -- 每个元素之前只有可数多个元素。
    intro α
    rw [← Cardinal.le_aleph0_iff_set_countable, ← Cardinal.lt_aleph_one_iff]
    have h1 : typein (α := (ω₁ : Ordinal.{u}).ToType) (· < ·) α < (ℵ₁ : Cardinal.{u}).ord :=
      hω ▸ typein_lt_self α
    exact Cardinal.lt_ord.1 h1

/-! ### 定理 23.2 -/

/-- 定理 23.2（Ulam 定理）的陈述：设集合 `X` 上有满足 (M1) 和 (M2) 的 `μ`，则有基数 `κ ≤ |X|`，
`κ` 不可数，是正则基数（Mathlib 的 `Cardinal.IsRegular`），并且对每个基数 `λ < κ`，大于 `λ` 的
最小基数 `Order.succ λ` 也小于 `κ`。只有陈述，没有证明。 -/
def UlamTheorem : Prop :=
  ∀ (X : Type u) (μ : Set X → ℝ≥0∞), IsProbabilityOnAll μ → (∀ x, μ {x} = 0) →
    ∃ κ : Cardinal.{u}, κ ≤ #X ∧ ℵ₀ < κ ∧ κ.IsRegular ∧ ∀ c < κ, Order.succ c < κ

end AC.Ch23
