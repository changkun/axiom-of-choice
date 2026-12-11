import Mathlib.Analysis.Real.Cardinality
import AC.Sec05
import AC.Sec06.Measure
import AC.Ch44.Defs

/-!
# VC 维为 1 而没有一致收敛性的类（命题 44.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* `[0, 1]` 上的良序是子类型 `Icc 0 1` 上的关系 `r` 连同 `IsWellOrder`，`r y x` 读作 `y ≺ x`；`I_x` 是
  `seg r x`；"每个元素前面只有可数多个元素"是假设 `∀ x, IsCountable (seg r x)`，可数是第 0.5 节的
  `IsCountable`。这样的良序存在当且仅当 `ℝ ≈ ω₁`（正文的说明），Lean 的库不给出它，证明只用假设。
* 外测度是第 0.6 节的 `lebesgueOuter`，`[0, 1]` 的子集经 `Subtype.val` 看作实数集。
* 各条照正文证明。第 3 条中有限多个可数集之并可数引用 Mathlib 的 `Set.Countable.biUnion`，
  `[0, 1]` 不可数引用 `Cardinal.Real.Icc_countable_iff`；第 4 条的规则用 `WellFounded.min` 取最小元。
-/

namespace AC.Ch44

open MeasureTheory Set AC.Sec05
open AC.Sec06 (lebesgueOuter lebesgueOuter_mono lebesgueOuter_union_le lebesgueOuter_countable
  lebesgueOuter_Ico_Icc)
open scoped ENNReal

/-! ## 命题 44.2 -/

/-- 第 0.5 节的可数（有限或与 `ℕ` 等势）推出 Mathlib 的 `Set.Countable`。 -/
theorem countable_of_isCountable {α : Type*} {s : Set α} (h : IsCountable s) : s.Countable := by
  obtain ⟨f⟩ := (isCountable_iff_embedding s).1 h
  exact countable_iff_nonempty_embedding.2 ⟨f⟩

/-- Mathlib 的 `Set.Countable` 推出第 0.5 节的可数。 -/
theorem isCountable_of_countable {α : Type*} {s : Set α} (h : s.Countable) : IsCountable s := by
  obtain ⟨f⟩ := countable_iff_nonempty_embedding.1 h
  exact (isCountable_iff_embedding s).2 ⟨f⟩

/-- 命题 44.2 第 3 条和命题 44.4 第 2 条的证明所用：`[0, 1]` 不可数。引用 Mathlib 的 `Real.Icc_countable_iff`
（`[x, y]` 可数当且仅当 `y ≤ x`）。 -/
theorem not_isCountable_Icc : ¬ IsCountable (Icc (0 : ℝ) 1) := by
  intro h
  have h' : (univ : Set (Icc (0 : ℝ) 1)).Countable :=
    countable_of_isCountable (isCountable_of_embedding ⟨Function.Embedding.subtype _⟩ h)
  have := h'.image Subtype.val
  rw [image_univ, Subtype.range_coe] at this
  exact absurd (Cardinal.Real.Icc_countable_iff.1 this) (not_le.2 zero_lt_one)

variable (r : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 → Prop)

/-- 命题 44.2：`I_x = {y ∈ [0, 1] | y ≺ x}`。 -/
def seg (x : Icc (0 : ℝ) 1) : Set (Icc (0 : ℝ) 1) := {y | r y x}

/-- 命题 44.2：类 `ℋ = {I_x | x ∈ [0, 1]} ∪ {[0, 1]}`。 -/
def segClass : Set (Set (Icc (0 : ℝ) 1)) := insert univ (range (seg r))

variable {r}

/-- 命题 44.2 第 1 条：设 `[0, 1]` 上的关系 `≺` 使每个元素前面只有可数多个元素。则每个 `I_x` 可数，
作为实数集是 Borel 集，并且 `m*(I_x) = 0`。证明只用到每个 `I_x` 可数，所以陈述不要求 `≺` 是良序。
可数多个单元素集之并是 Borel 集，引用 Mathlib 的 `Set.Countable.measurableSet`；外测度由定理 0.6.6 第 3 条。 -/
theorem seg_countable_borel_null (hr : ∀ x, IsCountable (seg r x)) (x : Icc (0 : ℝ) 1) :
    IsCountable (seg r x) ∧ MeasurableSet (Subtype.val '' seg r x : Set ℝ) ∧
      lebesgueOuter (Subtype.val '' seg r x) = 0 := by
  have hc := (countable_of_isCountable (hr x)).image Subtype.val
  exact ⟨hr x, hc.measurableSet, lebesgueOuter_countable hc⟩

/-- 命题 44.2 第 3 条：对 `[0, 1]` 的每个有限子集 `T`，在 `≺` 下有最小的 `z` 使 `T ⊆ I_z`。
`T ∪ ⋃_{t ∈ T} I_t` 可数（有限多个可数集之并，引用 Mathlib 的 `Set.Countable.biUnion`），`[0, 1]` 不可数，
所以有 `y` 不属于它，于是 `T ⊆ I_y`；再取最小元。 -/
theorem exists_least_above [IsWellOrder (Icc (0 : ℝ) 1) r] (hr : ∀ x, IsCountable (seg r x))
    (T : Set (Icc (0 : ℝ) 1)) (hT : T.Finite) :
    ∃ z, T ⊆ seg r z ∧ ∀ y, T ⊆ seg r y → z = y ∨ r z y := by
  have hU : (T ∪ ⋃ t ∈ T, seg r t).Countable :=
    hT.countable.union (hT.countable.biUnion fun t _ => countable_of_isCountable (hr t))
  obtain ⟨y, hy⟩ : ∃ y, y ∉ T ∪ ⋃ t ∈ T, seg r t := by
    by_contra h
    push Not at h
    exact not_isCountable_Icc (isCountable_of_embedding
      ⟨⟨fun y => ⟨y, h y⟩, fun a b hab => congrArg Subtype.val hab⟩⟩ (isCountable_of_countable hU))
  -- `y` 既不排在任何 `t ∈ T` 前面，也不等于它，所以 `t ≺ y`。
  have hyT : T ⊆ seg r y := fun t ht => by
    rcases trichotomous_of r t y with h | h | h
    · exact h
    · exact absurd (Or.inl (h ▸ ht)) hy
    · exact absurd (Or.inr (mem_biUnion ht h)) hy
  obtain ⟨z, hz, hmin⟩ := (IsWellOrder.wf : WellFounded r).has_min {y | T ⊆ seg r y} ⟨y, hyT⟩
  refine ⟨z, hz, fun y hy => ?_⟩
  rcases trichotomous_of r z y with h | h | h
  · exact Or.inr h
  · exact Or.inl h
  · exact absurd h (hmin y hy)

/-- 命题 44.2 第 2 条：`VC(ℋ) = 1`。单元素集 `{a}` 被 `I_a` 和第 3 条的 `I_z` 打散；若 `a ≺ b`，
没有成员与 `{a, b}` 的交是 `{b}`。 -/
theorem segClass_vcDim [IsWellOrder (Icc (0 : ℝ) 1) r] (hr : ∀ x, IsCountable (seg r x)) :
    HasVCDim (segClass r) 1 := by
  classical
  refine ⟨⟨{⟨0, le_rfl, zero_le_one⟩}, fun T hT => ?_, Finset.card_singleton _⟩, fun S hS => ?_⟩
  · set a : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    rcases Finset.subset_singleton_iff.1 hT with rfl | rfl
    · -- `{a} ∩ I_a = ∅`。
      refine ⟨seg r a, Or.inr ⟨a, rfl⟩, ?_⟩
      ext y
      simp only [Finset.coe_singleton, mem_inter_iff, mem_singleton_iff, Finset.coe_empty,
        mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      exact irrefl_of r _
    · -- 由第 3 条，有 `z` 使 `a ∈ I_z`。
      obtain ⟨z, hz, -⟩ := exists_least_above hr {a} (finite_singleton a)
      refine ⟨seg r z, Or.inr ⟨z, rfl⟩, ?_⟩
      rw [Finset.coe_singleton]
      exact inter_eq_left.2 hz
  · by_contra hlt
    push Not at hlt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hlt
    -- 不妨设 `a ≺ b`。
    have key : ∀ a b, a ∈ S → b ∈ S → a ≠ b → r a b → False := by
      intro a b ha hb hab hr'
      obtain ⟨h, hh, he⟩ := hS {b} (Finset.singleton_subset_iff.2 hb)
      have hbh : b ∈ h := by
        have : b ∈ (S : Set _) ∩ h := by rw [he]; simp
        exact this.2
      have hah : a ∈ h := by
        rcases hh with rfl | ⟨x, rfl⟩
        · trivial
        · exact _root_.trans hr' hbh
      have : a ∈ (S : Set _) ∩ h := ⟨ha, hah⟩
      rw [he] at this
      exact hab (by simpa using this)
    rcases trichotomous_of r a b with h | h | h
    · exact key a b ha hb hab h
    · exact hab h
    · exact key b a hb ha (Ne.symm hab) h

variable (r)

open Classical in
/-- 命题 44.2 第 4 条：学习规则 `A`。`T` 是标签为 `1` 的样本点组成的集合，`A` 的值是第 3 条的 `I_z`，
`z` 是使 `T ⊆ I_z` 的最小元（Mathlib 的 `WellFounded.min`）；`T` 总是有限的，`else` 一支不会出现。 -/
noncomputable def segRule [IsWellOrder (Icc (0 : ℝ) 1) r] : Rule (Icc (0 : ℝ) 1) := fun _ S =>
  if h : ∃ z, {x | ∃ i, S i = (x, true)} ⊆ seg r z then
    seg r ((IsWellOrder.wf : WellFounded r).min {z | {x | ∃ i, S i = (x, true)} ⊆ seg r z} h)
  else univ

variable {r}

/-- 命题 44.2 第 4 条的证明所用：`A` 的值是 `I_z`，`z` 是使 `T ⊆ I_z` 的最小元。 -/
theorem segRule_eq [IsWellOrder (Icc (0 : ℝ) 1) r] (hr : ∀ x, IsCountable (seg r x)) (n : ℕ)
    (S : Fin n → Icc (0 : ℝ) 1 × Bool) :
    ∃ z, segRule r n S = seg r z ∧ {x | ∃ i, S i = (x, true)} ⊆ seg r z ∧
      ∀ y, {x | ∃ i, S i = (x, true)} ⊆ seg r y → z = y ∨ r z y := by
  have hfin : {x | ∃ i, S i = (x, true)}.Finite :=
    (finite_range fun i => (S i).1).subset fun x ⟨i, hi⟩ => ⟨i, by simp [hi]⟩
  obtain ⟨z₀, hz₀, -⟩ := exists_least_above hr _ hfin
  have h : ∃ z, {x | ∃ i, S i = (x, true)} ⊆ seg r z := ⟨z₀, hz₀⟩
  have hwf : WellFounded r := IsWellOrder.wf
  refine ⟨hwf.min {z | {x | ∃ i, S i = (x, true)} ⊆ seg r z} h, by simp only [segRule, h, ↓reduceDIte],
    hwf.min_mem _ h, fun y hy => ?_⟩
  rcases trichotomous_of r (hwf.min _ h) y with h' | h' | h'
  · exact Or.inr h'
  · exact Or.inl h'
  · exact absurd h' (hwf.not_lt_min _ hy)

/-- 命题 44.2 第 4 条：`A` 是 `ℋ` 的相符的学习规则；以 `[0, 1]` 为目标时，对每个 `n` 和每个样本，
`m*([0, 1] \ A(x̄, [0, 1])) = 1`。外测度的计算只用定理 0.6.6 第 1、3、4 条。 -/
theorem segRule_spec [IsWellOrder (Icc (0 : ℝ) 1) r] (hr : ∀ x, IsCountable (seg r x)) :
    IsLearningRule (segClass r) (segRule r) ∧ IsConsistent (segClass r) (segRule r) ∧
      ∀ (n : ℕ) (x : Fin n → Icc (0 : ℝ) 1),
        lebesgueOuter (Icc 0 1 \ Subtype.val '' segRule r n (labeled univ x)) = 1 := by
  -- 标签为 `1` 的点是 `c ∩ {x₁, …, xₙ}`。
  have hT : ∀ (c : Set (Icc (0 : ℝ) 1)) (n : ℕ) (x : Fin n → Icc (0 : ℝ) 1),
      {w | ∃ i, labeled c x i = (w, true)} = c ∩ range x := by
    intro c n x
    ext w
    simp only [mem_ofPred_eq, mem_inter_iff, mem_range, labeled, Prod.mk.injEq,
      decide_eq_true_eq]
    constructor
    · rintro ⟨i, rfl, hi⟩
      exact ⟨hi, i, rfl⟩
    · rintro ⟨hw, i, rfl⟩
      exact ⟨i, rfl, hw⟩
  refine ⟨fun c _ n x => ?_, fun c hc n x => ?_, fun n x => ?_⟩
  · obtain ⟨z, hz, -⟩ := segRule_eq hr n (labeled c x)
    exact hz ▸ Or.inr ⟨z, rfl⟩
  · obtain ⟨z, hz, hTz, hmin⟩ := segRule_eq hr n (labeled c x)
    rw [hT] at hTz hmin
    rw [hz]
    rcases hc with rfl | ⟨y, rfl⟩
    · -- 目标是 `[0, 1]`：`T` 是全部样本点，`T ⊆ I_z`。
      rw [univ_inter] at hTz ⊢
      exact inter_eq_right.2 hTz
    · -- 目标是 `I_y`：由 `z` 的最小性 `z ≼ y`，所以 `I_z ⊆ I_y`。
      have hzy : seg r z ⊆ seg r y := by
        rcases hmin y inter_subset_left with rfl | h
        · exact le_rfl
        · exact fun w hw => _root_.trans hw h
      exact Subset.antisymm (fun w hw => ⟨hzy hw.1, hw.2⟩) (fun w hw => ⟨hTz hw, hw.2⟩)
  · -- `1 = m*([0, 1]) ≤ m*(I_z) + m*([0, 1] \ I_z) = m*([0, 1] \ I_z) ≤ 1`。
    obtain ⟨z, hz, -⟩ := segRule_eq hr n (labeled univ x)
    rw [hz]
    have h0 := (seg_countable_borel_null hr z).2.2
    have h1 : lebesgueOuter (Icc (0 : ℝ) 1) = 1 := by
      rw [(lebesgueOuter_Ico_Icc zero_le_one).2]; simp
    refine le_antisymm (h1 ▸ lebesgueOuter_mono sdiff_subset) ?_
    calc (1 : ℝ≥0∞) = lebesgueOuter (Icc (0 : ℝ) 1) := h1.symm
      _ ≤ lebesgueOuter ((Icc 0 1 \ Subtype.val '' seg r z) ∪ Subtype.val '' seg r z) :=
          lebesgueOuter_mono fun w hw => by
            by_cases h : w ∈ Subtype.val '' seg r z
            · exact Or.inr h
            · exact Or.inl ⟨hw, h⟩
      _ ≤ lebesgueOuter (Icc 0 1 \ Subtype.val '' seg r z) + lebesgueOuter (Subtype.val '' seg r z) :=
          lebesgueOuter_union_le _ _
      _ = lebesgueOuter (Icc 0 1 \ Subtype.val '' seg r z) := by rw [h0, add_zero]

end AC.Ch44
