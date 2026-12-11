import AC.Sec05
import AC.Sec06.Measure
import AC.Sec06.Topology
import AC.Ch03
import AC.Ch24.Regularity

/-!
# 可数集合上的选择与正则性质（命题 38.1、38.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 可数集是第 0.5 节的 `AC.Sec05.IsCountable`：有限（与某个 `Fin n` 等势），或者与 `ℕ` 等势。
  良序化是第 3 章的 `AC.Ch03.WellOrderable`。
* 命题 38.1：按正文的证明。正文由定理 0.5.5 取单射 `e : X → ℕ`，令 `f(i)` 为 `A_i` 中 `e` 值等于
  `e[A_i]` 的最小元的唯一元素。在 Lean 中由"恰有一个"取出这个元素要经过 `Classical.choice`（第 1 章），
  所以这里直接用定义 0.5.3 给出的双射 `e`：它的逆是一个函数，`f(i)` 就是 `e` 的逆在最小元处的值，
  最小元由 `Nat.find` 给出。`Nat.find` 要判定"第 `k` 个元素属于 `A_i`"，这一步用 Lean 的经典逻辑，即排中律。
* 命题 38.2 第 1 条：`m*(A) = 0` 与可测性引用第 0.6 节的定理 0.6.6 第 3、5 条
  （`AC.Sec06.lebesgueOuter_countable`、`AC.Sec06.isLebesgueMeasurable_of_null`）；贫集、Baire 性质按正文，
  满射 `ℕ → A` 由定义 0.5.3 的双射给出（`exists_enumeration`）；完全集性质是第 24 章的
  `AC.Ch24.HasPerfectSetProperty`；子集的情形由定理 0.5.5（`AC.Sec05.isCountable_of_embedding`）得到。
* 命题 38.2 第 2 条：σ-代数和测度是第 0.6 节的 `AC.Sec06.IsSigmaAlgebra`、`AC.Sec06.IsMeasureOn`，测度写成
  定义在全体子集上的函数，它在 σ-代数以外的值不起作用。按正文的证明，`B_n = {e(n)} \ {e(k) | k < n}`。
-/

namespace AC.Ch38

universe u v

open Set AC.Sec05
open AC.Sec06 (IsMeagerSet HasBaireProperty IsLebesgueMeasurable lebesgueOuter IsSigmaAlgebra
  IsMeasureOn)
open scoped ENNReal

/-! ## 命题 38.1 -/

/-- 命题 38.2 的证明所用：非空的可数集 `X` 有满射 `g : ℕ → X`，它由定义 0.5.3 的双射 `e` 给出：`X ≈ ℕ` 时
`g` 是 `e` 的逆；`X ≈ n` 时 `n > 0`，`g(k)` 是 `e` 的逆在 `k` 除以 `n` 的余数处的值。 -/
theorem exists_enumeration {X : Type u} (hX : IsCountable X) (hne : Nonempty X) :
    ∃ g : ℕ → X, Function.Surjective g := by
  rcases hX with hfin | he
  · obtain ⟨n, ⟨e⟩⟩ := finite_iff_exists_equiv_fin.1 hfin
    obtain ⟨x₀⟩ := hne
    have hn : 0 < n := Fin.pos (e x₀)
    refine ⟨fun k => e.symm ⟨k % n, Nat.mod_lt k hn⟩, fun x => ⟨e x, ?_⟩⟩
    simp only [Nat.mod_eq_of_lt (e x).isLt, Fin.eta, Equiv.symm_apply_apply]
  · obtain ⟨e⟩ := he
    exact ⟨e.symm, e.symm.surjective⟩

/-- 命题 38.1 的证明所用：`g : ℕ → X` 是一个编号，`A_i` 的每个都与 `g` 的值相交，则 `f(i) = g(k_i)` 是选择
函数，`k_i` 是使 `g(k) ∈ A_i` 的最小的 `k`（`Nat.find`）。 -/
theorem choice_of_enumeration {X : Type u} {I : Type v} (g : ℕ → X) (A : I → Set X)
    (hA : ∀ i, ∃ k, g k ∈ A i) : ∃ f : I → X, ∀ i, f i ∈ A i := by
  classical
  exact ⟨fun i => g (Nat.find (hA i)), fun i => Nat.find_spec (hA i)⟩

/-- 命题 38.1（可数集合上的选择）：设 `X` 是可数集。则 `X` 可以良序化，并且由 `X` 的非空子集组成的每个集合族
`A_i` 都有选择函数。良序是把 `ℕ` 的良序沿定义 0.5.3 的单射搬到 `X` 上（命题 3.1，
`AC.Ch03.isWellOrder_of_injective`）；选择函数取 `A_i` 中编号最小的元素。 -/
theorem choice_of_isCountable {X : Type u} (hX : IsCountable X) :
    AC.Ch03.WellOrderable X ∧
      ∀ {I : Type v} (A : I → Set X), (∀ i, (A i).Nonempty) → ∃ f : I → X, ∀ i, f i ∈ A i := by
  rcases hX with hfin | he
  · -- `X ≈ n`，`e : X → n` 是双射。
    obtain ⟨n, ⟨e⟩⟩ := finite_iff_exists_equiv_fin.1 hfin
    refine ⟨⟨_, AC.Ch03.isWellOrder_of_injective (· < · : ℕ → ℕ → Prop) (fun x => (e x).val)
      (Fin.val_injective.comp e.injective)⟩, fun A hA => ?_⟩
    -- `f(i)` 是 `e` 的逆在 `min e[A_i]` 处的值。
    classical
    have h : ∀ i, ∃ k, ∃ hk : k < n, e.symm ⟨k, hk⟩ ∈ A i := fun i => by
      obtain ⟨x, hx⟩ := hA i
      exact ⟨e x, (e x).isLt, by simpa using hx⟩
    exact ⟨fun i => e.symm ⟨Nat.find (h i), (Nat.find_spec (h i)).1⟩,
      fun i => (Nat.find_spec (h i)).2⟩
  · -- `X ≈ ℕ`，`e : X → ℕ` 是双射。
    obtain ⟨e⟩ := he
    refine ⟨⟨_, AC.Ch03.isWellOrder_of_injective (· < · : ℕ → ℕ → Prop) e e.injective⟩,
      fun A hA => choice_of_enumeration e.symm A fun i => ?_⟩
    obtain ⟨x, hx⟩ := hA i
    exact ⟨e x, by simpa using hx⟩

/-! ## 命题 38.2 -/

/-- 命题 38.2 第 1 条的证明所用：第 0.5 节的可数集是 Mathlib 意义下的可数集 `Set.Countable`
（由定理 0.5.5，`|A| ≤ |ℕ|`）。 -/
theorem countable_of_isCountable {A : Set ℝ} (hA : IsCountable A) : A.Countable := by
  obtain ⟨e⟩ := (isCountable_iff_embedding A).1 hA
  exact ⟨⟨e, e.injective⟩⟩

/-- 命题 38.2 第 1 条的证明所用：单元素集是内部为空的闭集，无处稠密。 -/
theorem isNowhereDense_singleton (x : ℝ) : IsNowhereDense ({x} : Set ℝ) :=
  isClosed_singleton.isNowhereDense_iff.2 (interior_singleton x)

/-- 命题 38.2 第 1 条：`ℝ` 的每个可数子集 `A` 都满足 `m*(A) = 0`，从而是 Lebesgue 可测集；`A` 是贫集，从而有
Baire 性质；`A` 有完全集性质。 -/
theorem isCountable_regular {A : Set ℝ} (hA : IsCountable A) :
    lebesgueOuter A = 0 ∧ IsLebesgueMeasurable A ∧ IsMeagerSet A ∧ HasBaireProperty A ∧
      AC.Ch24.HasPerfectSetProperty A := by
  -- 定理 0.6.6 第 3、5 条。
  have h0 : lebesgueOuter A = 0 := AC.Sec06.lebesgueOuter_countable (countable_of_isCountable hA)
  -- `A` 是单元素集 `{e n}` 的并。
  have hM : IsMeagerSet A := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact AC.Sec06.isMeagerSet_of_subset (N := fun _ => ∅) (fun _ => isNowhereDense_empty)
        (empty_subset _)
    · obtain ⟨e, he⟩ := exists_enumeration hA ⟨⟨a, ha⟩⟩
      refine AC.Sec06.isMeagerSet_of_subset (N := fun n => {(e n : ℝ)})
        (fun n => isNowhereDense_singleton _) fun x hx => ?_
      obtain ⟨n, hn⟩ := he ⟨x, hx⟩
      exact mem_iUnion.2 ⟨n, by rw [hn]; rfl⟩
  -- 取开集 `U = ∅`，`A` 与 `U` 的对称差就是 `A`。
  refine ⟨h0, AC.Sec06.isLebesgueMeasurable_of_null h0, hM, ⟨∅, isOpen_empty, ?_⟩, Or.inl hA⟩
  simpa using hM

/-- 命题 38.2 第 1 条：可数集 `A ⊆ ℝ` 的每个子集 `B` 也有这些性质。可数集的子集可数（定理 0.5.5）。 -/
theorem subset_regular {A : Set ℝ} (hA : IsCountable A) {B : Set ℝ} (hB : B ⊆ A) :
    lebesgueOuter B = 0 ∧ IsLebesgueMeasurable B ∧ IsMeagerSet B ∧ HasBaireProperty B ∧
      AC.Ch24.HasPerfectSetProperty B :=
  isCountable_regular (isCountable_of_embedding ⟨⟨inclusion hB, inclusion_injective hB⟩⟩ hA)

/-- 命题 38.2 第 2 条：设 `X` 是可数集，`𝒮` 是 `X` 上包含全部单元素集的 σ-代数，`μ` 是 `𝒮` 上的测度，每个
单元素集的测度都是 `0`。则 `μ(X) = 0`。 -/
theorem measure_univ_eq_zero {X : Type u} (hX : IsCountable X) {𝒮 : Set (Set X)}
    (h𝒮 : IsSigmaAlgebra 𝒮) (hsing : ∀ x : X, ({x} : Set X) ∈ 𝒮) {μ : Set X → ℝ≥0∞}
    (hμ : IsMeasureOn 𝒮 μ) (h0 : ∀ x : X, μ {x} = 0) : μ univ = 0 := by
  classical
  rcases isEmpty_or_nonempty X with hX0 | hne
  · -- `X` 空时显然。
    rw [univ_eq_empty_iff.2 hX0]
    exact hμ.1
  -- 取满射 `e : ℕ → X`，`B n = {e n} \ {e k | k < n}`，它是单元素集或空集。
  obtain ⟨e, he⟩ := exists_enumeration hX hne
  let B : ℕ → Set X := fun n => {e n} \ e '' Iio n
  have hB : ∀ n, B n = ∅ ∨ B n = {e n} := fun n => by
    by_cases h : e n ∈ e '' Iio n
    · exact Or.inl (sdiff_eq_empty.2 (singleton_subset_iff.2 h))
    · refine Or.inr (ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, ?_⟩⟩)
      rw [mem_singleton_iff.1 hx]
      exact h
  have hB𝒮 : ∀ n, B n ∈ 𝒮 := fun n => by
    rcases hB n with h | h <;> rw [h]
    · exact h𝒮.1
    · exact hsing _
  have hBμ : ∀ n, μ (B n) = 0 := fun n => by
    rcases hB n with h | h <;> rw [h]
    · exact hμ.1
    · exact h0 _
  -- 各个 `B n` 两两不相交。
  have hdisj : Pairwise fun m n => Disjoint (B m) (B n) := by
    intro m n hmn
    refine Set.disjoint_left.2 fun x hxm hxn => ?_
    have hm : x = e m := hxm.1
    have hn : x = e n := hxn.1
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hxn.2 ⟨m, h, hm.symm⟩
    · exact hxm.2 ⟨n, h, hn.symm⟩
  -- 它们的并是 `X`：`x` 属于 `B n`，`n` 是使 `e n = x` 的最小的数。
  have hunion : (⋃ n, B n) = univ := by
    refine eq_univ_of_forall fun x =>
      mem_iUnion.2 ⟨Nat.find (he x), (Nat.find_spec (he x)).symm, ?_⟩
    rintro ⟨k, hk, hkx⟩
    exact Nat.find_min (he x) hk hkx
  -- 可数可加性。
  rw [← hunion, hμ.2 B hB𝒮 hdisj]
  simp [hBμ]

end AC.Ch38
