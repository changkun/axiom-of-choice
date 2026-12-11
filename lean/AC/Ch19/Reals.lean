import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import AC.Ch19.OmegaOne
import AC.Ch20.Analysis

/-!
# 实数是可数多个可数集之并的推论（命题 19.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

假设"`ℝ` 是一列可数集 `(A_n)` 的并集"与第 20 章的定理 20.11、20.14 和第 41 章的定理 41.3 写法相同：
`∃ A : ℕ → Set ℝ, (∀ n, IsCountable (A n)) ∧ ⋃ n, A n = Set.univ`。`AC_ω(ℝ)` 是第 2 章的
`CountableChoiceReal`，"`ℝ` 可以良序化"是第 7 章的 `RealsWellOrderable`。Borel 集是 Mathlib 的
`borel ℝ` 的成员，σ-代数和测度是第 0.6 节的 `IsSigmaAlgebra` 和 `IsMeasureOn`，与第 20、41 章相同。

* 第 1 条：照正文，由习题 7.2 和命题 7.1 第 3 条。习题 7.2 的论证在这里写出
  （`not_real_countableUnion_of_countableChoiceReal`）：照它的提示，`φ` 是双射 `ℝ^ℕ ≈ ℝ`，
  `S_n` 由值域包含 `A_n` 的序列的像组成，这样空的 `A_n` 不必另行处理。
* 第 2 条是推论 19.1，第 3 条的前一半是定理 20.11，第 5 条是定理 20.14。
* 第 4 条：照正文，对每个 `n` 分别说明 `B ∩ A_n` 是 Borel 集：取单射 `g : B ∩ A_n → ℕ`，
  `B ∩ A_n` 是各个 `g⁻¹[{k}]` 的并，每个至多含一个点。
* 第 5 条的"给每个区间以它的长度"写成每个闭区间 `[a, b]`（`a < b`）的测度是 `b - a`；单元素集的测度为 `0`
  由 `{x} ⊆ [x, x + ε]` 得到。
-/

namespace AC.Ch19

open Set MeasureTheory AC.Sec06
open scoped ENNReal

/-! ## 命题 19.1 第 1 条 -/

/-- 命题 19.1 第 1 条的证明（习题 7.2）：`AC_ω(ℝ)` 推出 `ℝ` 不是可数多个可数集的并集。`φ` 是双射
`ℝ^ℕ ≈ ℝ`；对每个 `n`，值域包含 `A_n` 的序列组成 `ℝ^ℕ` 的非空子集，由 `AC_ω(ℝ)` 沿 `φ` 取出一列这样的
序列 `s_n`，`(n, k) ↦ s_n(k)` 是从 `ℕ × ℕ` 映满 `ℝ` 的函数，与定理 0.5.9 矛盾。 -/
theorem not_real_countableUnion_of_countableChoiceReal (h : Ch02.CountableChoiceReal) :
    ¬ ∃ A : ℕ → Set ℝ, (∀ n, Sec05.IsCountable (A n)) ∧ ⋃ n, A n = Set.univ := by
  rintro ⟨A, hAc, hAU⟩
  obtain ⟨e₁⟩ := Ch20.seq_equiv_set_prod
  obtain ⟨e₂⟩ := Ch20.set_prod_equiv_real
  let φ : (ℕ → ℝ) ≃ ℝ := e₁.trans e₂
  let S : ℕ → Set ℝ := fun n => {x | A n ⊆ range (φ.symm x)}
  have hS : ∀ n, (S n).Nonempty := by
    intro n
    rcases (Sec05.embedding_iff_surjective _).1 ((Sec05.isCountable_iff_embedding _).1 (hAc n)) with
      hE | ⟨s, hs⟩
    · exact ⟨φ fun _ => 0, fun y hy => (hE.false ⟨y, hy⟩).elim⟩
    · refine ⟨φ fun m => (s m).1, fun y hy => ?_⟩
      obtain ⟨m, hm⟩ := hs ⟨y, hy⟩
      exact ⟨m, by simp [hm]⟩
  -- `AC_ω(ℝ)` 只用在这一步。
  obtain ⟨x, hx⟩ := h S hS
  have hsurj : Function.Surjective fun p : ℕ => φ.symm (x (Nat.unpair p).1) (Nat.unpair p).2 := by
    intro y
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hAU.symm ▸ mem_univ y)
    obtain ⟨k, hk⟩ := hx n hn
    exact ⟨Nat.pair n k, by simp [hk]⟩
  exact Sec05.real_not_isCountable ((Sec05.isCountable_iff_embedding _).2
    ((Sec05.embedding_iff_surjective _).2 (Or.inr ⟨_, hsurj⟩)))

/-- 命题 19.1 第 1 条：设 `ℝ` 是一列可数集的并集。则 `AC_ω(ℝ)` 不成立，`ℝ` 不能良序化。 -/
theorem not_countableChoiceReal_of_real_countableUnion
    (hA : ∃ A : ℕ → Set ℝ, (∀ n, Sec05.IsCountable (A n)) ∧ ⋃ n, A n = Set.univ) :
    ¬ Ch02.CountableChoiceReal ∧ ¬ Ch07.RealsWellOrderable := by
  have hn : ¬ Ch02.CountableChoiceReal := fun hc =>
    not_real_countableUnion_of_countableChoiceReal hc hA
  exact ⟨hn, fun hw => hn (Ch07.countableChoiceReal_of_wellOrderable hw)⟩

/-! ## 命题 19.1 第 2、3 条 -/

/-- 命题 19.1 第 2 条：设 `ℝ` 是一列可数集的并集。则 `cf(ω₁) = ω`（推论 19.1）。 -/
theorem isCof_omega1_of_real_countableUnion
    (hA : ∃ A : ℕ → Set ℝ, (∀ n, Sec05.IsCountable (A n)) ∧ ⋃ n, A n = Set.univ) :
    IsCof Ch20.omega1 Ordinal.omega0 :=
  (omega1_countableUnion_of_real hA).2.2

/-- 命题 19.1 第 3 条：设 `ℝ` 是一列可数集的并集。则不存在从 `ω₁` 到 `ℝ` 的单射（定理 20.11），也不存在从
`ℝ` 到 `ω₁` 的单射：它会把 `ω₁` 的良序搬到 `ℝ` 上（命题 3.1），与第 1 条矛盾。 -/
theorem no_embedding_of_real_countableUnion
    (hA : ∃ A : ℕ → Set ℝ, (∀ n, Sec05.IsCountable (A n)) ∧ ⋃ n, A n = Set.univ) :
    IsEmpty (Set.Iio Ch20.omega1 ↪ ℝ) ∧ IsEmpty (ℝ ↪ Set.Iio Ch20.omega1) := by
  refine ⟨Ch20.not_omega1_embedding_real hA, ⟨fun f => ?_⟩⟩
  have : IsWellOrder (Set.Iio Ch20.omega1) (· < ·) := isWellOrder_lt
  exact (not_countableChoiceReal_of_real_countableUnion hA).2
    ⟨_, Ch03.isWellOrder_of_injective (· < ·) f f.injective⟩

/-! ## 命题 19.1 第 4 条 -/

/-- 命题 19.1 第 4 条：设 `ℝ` 是一列可数集 `A_n` 的并集。则 `ℝ` 的每个子集 `B` 都是 Borel 集。对每个 `n`，
`B ∩ A_n` 可数，是至多含一个点的集合 `g⁻¹[{k}]` 的可数并，单元素集是闭集；Borel 集组成 σ-代数，
`B = ⋃_n (B ∩ A_n)`。 -/
theorem measurableSet_of_real_countableUnion
    (hA : ∃ A : ℕ → Set ℝ, (∀ n, Sec05.IsCountable (A n)) ∧ ⋃ n, A n = Set.univ) (B : Set ℝ) :
    MeasurableSet[borel ℝ] B := by
  obtain ⟨A, hAc, hAU⟩ := hA
  let _ : MeasurableSpace ℝ := borel ℝ
  have _ : BorelSpace ℝ := ⟨rfl⟩
  have _ : OpensMeasurableSpace ℝ := BorelSpace.opensMeasurable
  -- 对每个 `n` 分别取单射 `g`，`B ∩ A_n` 是 Borel 集。
  have hBn : ∀ n, MeasurableSet (B ∩ A n) := by
    intro n
    obtain ⟨g⟩ := (Sec05.isCountable_iff_embedding _).1 (Sec05.isCountable_of_embedding
      ⟨Set.embeddingOfSubset _ _ inter_subset_right⟩ (hAc n))
    let P : ℕ → Set ℝ := fun k => {x | ∃ hx : x ∈ B ∩ A n, g ⟨x, hx⟩ = k}
    -- 每个 `P k` 是空集或单元素集；单元素集是闭集。
    have hP : ∀ k, MeasurableSet (P k) := by
      intro k
      rcases (P k).eq_empty_or_nonempty with he | ⟨x, hx, hxk⟩
      · rw [he]
        exact MeasurableSet.empty
      · have hPx : P k = {x} := by
          ext y
          constructor
          · rintro ⟨hy, hyk⟩
            exact Subtype.mk.inj (g.injective (hyk.trans hxk.symm))
          · rintro rfl
            exact ⟨hx, hxk⟩
        rw [hPx]
        rw [← Icc_self x]
        exact isClosed_Icc.measurableSet
    have hU : ⋃ k, P k = B ∩ A n := by
      ext x
      simp only [mem_iUnion]
      exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨_, hx, rfl⟩⟩
    rw [← hU]
    exact MeasurableSet.iUnion hP
  have hB : B = ⋃ n, B ∩ A n := by
    rw [← inter_iUnion, hAU, inter_univ]
  show MeasurableSet B
  rw [hB]
  exact MeasurableSet.iUnion hBn

/-! ## 命题 19.1 第 5 条 -/

/-- 命题 19.1 第 5 条：设 `ℝ` 是一列可数集的并集。则没有定义在全体 Borel 集上、可数可加、给每个区间以它的
长度的测度（定理 20.14）。区间写成闭区间 `[a, b]`（`a < b`）。 -/
theorem no_lengthMeasure_of_real_countableUnion
    (hA : ∃ A : ℕ → Set ℝ, (∀ n, Sec05.IsCountable (A n)) ∧ ⋃ n, A n = Set.univ) :
    ¬ ∃ μ : Set ℝ → ℝ≥0∞, IsMeasureOn {E | MeasurableSet[borel ℝ] E} μ ∧
      ∀ a b : ℝ, a < b → μ (Icc a b) = ENNReal.ofReal (b - a) := by
  rintro ⟨μ, hμ, hlen⟩
  let _ : MeasurableSpace ℝ := borel ℝ
  have _ : BorelSpace ℝ := ⟨rfl⟩
  have hσ : IsSigmaAlgebra {E : Set ℝ | MeasurableSet E} := by
    refine ⟨?_, fun E hE => ?_, fun E hE => ?_⟩
    · show MeasurableSet (∅ : Set ℝ)
      exact MeasurableSet.empty
    · have hE' : MeasurableSet E := hE
      exact hE'.compl
    · have hE' : ∀ n, MeasurableSet (E n) := hE
      exact MeasurableSet.iUnion hE'
  have _ : OpensMeasurableSpace ℝ := BorelSpace.opensMeasurable
  -- 单元素集和闭区间都是闭集，因而是 Borel 集。
  have hsing : ∀ x : ℝ, ({x} : Set ℝ) ∈ {E : Set ℝ | MeasurableSet E} := fun x =>
    show MeasurableSet ({x} : Set ℝ) from Icc_self x ▸ isClosed_Icc.measurableSet
  have hIcc : ∀ a b : ℝ, Icc a b ∈ {E : Set ℝ | MeasurableSet E} := fun a b =>
    show MeasurableSet (Icc a b) from isClosed_Icc.measurableSet
  -- 单元素集的测度为 `0`：`{x} ⊆ [x, x + ε]`。
  have h0 : ∀ x, μ {x} = 0 := by
    intro x
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    have hle := Ch20.measure_mono_of_isMeasureOn hσ hμ (hsing x) (hIcc x (x + ε))
      (singleton_subset_iff.2 ⟨le_rfl, by simp⟩)
    rw [hlen x (x + ε) (by simpa using hε)] at hle
    simpa using hle
  -- 由定理 20.14，`μ(ℝ) = 0`，而 `μ([0, 1]) = 1`。
  have hU := Ch20.measure_real_eq_zero hA hσ hsing hμ h0
  have h1 := Ch20.measure_mono_of_isMeasureOn hσ hμ (hIcc 0 1)
    (show MeasurableSet (univ : Set ℝ) from MeasurableSet.univ) (subset_univ _)
  rw [hlen 0 1 one_pos, hU] at h1
  simp at h1

end AC.Ch19
