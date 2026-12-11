import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Disjoint
import AC.Defs
import ACStrict.Basic

/-!
# 第 1 章 选择公理的陈述

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。定理 1.1 和定理 1.3 的严格检查在库 `ACStrict` 中，
见 `ACStrict.finite_choice`、`ACStrict.productNonempty_of_ac` 和
`ACStrict.ac_of_productNonempty`。

* 定理 1.2：有规则可用时，无穷次选择不需要选择公理。规则是"取最小元"，
  两条都引用 Mathlib 的定理。
* 定理 1.4：选择公理与截面原理等价。两个方向都把所用的原理写成显式假设，
  证明按书中的论证写。
* `Exercises`：习题 1.8 的解答，用 `ACStrict` 的写法证明定理 1.2 第 1 条。
-/

namespace AC.Ch01

universe u v

/-- 定理 1.2 第 1 条：自然数的一族非空子集 `A i` 有选择函数，规则是取最小元。
`f i` 属于 `A i`，并且不超过 `A i` 的任何元素。引用 Mathlib 的 `Nat.sInf_mem` 和 `Nat.sInf_le`。 -/
theorem choice_of_nat_subsets {I : Type u} (A : I → Set ℕ) (h : ∀ i, (A i).Nonempty) :
    ∃ f : I → ℕ, ∀ i, f i ∈ A i ∧ ∀ n ∈ A i, f i ≤ n :=
  ⟨fun i => sInf (A i), fun i => ⟨Nat.sInf_mem (h i), fun _ hn => Nat.sInf_le hn⟩⟩

/-- 定理 1.2 第 2 条：线序集 `X` 的一族非空有限子集 `A i` 有选择函数，规则是取最小元。
`f i` 属于 `A i`，并且不超过 `A i` 的任何元素。引用 Mathlib 的 `Finset.min'_mem` 和 `Finset.min'_le`。 -/
theorem choice_of_finite_subsets {I : Type u} {X : Type v} [LinearOrder X] (A : I → Set X)
    (hfin : ∀ i, (A i).Finite) (h : ∀ i, (A i).Nonempty) :
    ∃ f : I → X, ∀ i, f i ∈ A i ∧ ∀ x ∈ A i, f i ≤ x :=
  ⟨fun i => (hfin i).toFinset.min' ((hfin i).toFinset_nonempty.2 (h i)), fun i =>
    ⟨(hfin i).mem_toFinset.1 (Finset.min'_mem _ _),
      fun x hx => Finset.min'_le _ x ((hfin i).mem_toFinset.2 hx)⟩⟩

/-- 定理 1.4（不相交的集合族有截面）：设选择公理成立，`𝒜` 是两两不交的非空集合组成的
集合族，则有一个集合 `T` 与 `𝒜` 的每个成员恰有一个公共元素。
从 `𝒜` 的每个成员中选一个元素，`T` 取选出的元素组成的集合。 -/
theorem transversal_of_ac : AxiomOfChoice.{u} → TransversalPrinciple.{u} := by
  intro hAC α 𝒜 hne hdisj
  -- 对以 `𝒜` 的成员为指标的集合族用选择公理。
  obtain ⟨f, hf⟩ := hAC (I := 𝒜) (fun A => (A : Set α)) (fun A => hne A.1 A.2)
  refine ⟨Set.range f, fun A hA => ⟨f ⟨A, hA⟩, ⟨⟨_, rfl⟩, hf ⟨A, hA⟩⟩, ?_⟩⟩
  -- 若 `f B ∈ A`，则 `f B ∈ B ∩ A`，由两两不交得 `B = A`。
  rintro y ⟨⟨B, rfl⟩, hyA⟩
  have hBA : B.1 = A := by
    by_contra hBA
    exact Set.disjoint_left.1 (hdisj B.1 B.2 A hA hBA) (hf B) hyA
  have hB : B = ⟨A, hA⟩ := Subtype.ext hBA
  rw [hB]

/-- 定理 1.4 反方向：设截面原理成立，则每一族非空集合 `S i` 都有选择函数。
把截面原理用于两两不交的集合 `{(i, x) | x ∈ S i}`，截面与第 `i` 个集合的公共元素
的第二个坐标就是选出的元素。 -/
theorem ac_of_transversal : TransversalPrinciple.{u} → AxiomOfChoice.{u} := by
  intro hT I α S hS
  -- 第 `i` 个集合是 `{(i, x) | x ∈ S i}`，不同指标的集合不交。
  let A : I → Set (I × α) := fun i => {p | p.1 = i ∧ p.2 ∈ S i}
  have hne : ∀ B ∈ Set.range A, B.Nonempty := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨x, hx⟩ := hS i
    exact ⟨(i, x), rfl, hx⟩
  have hdisj : ∀ B ∈ Set.range A, ∀ C ∈ Set.range A, B ≠ C → Disjoint B C := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    rw [Set.disjoint_left]
    rintro p ⟨hpi, _⟩ ⟨hpj, _⟩
    exact hij (congrArg A (hpi.symm.trans hpj))
  obtain ⟨T, hTA⟩ := hT (Set.range A) hne hdisj
  have hex : ∀ i, ∃ p, p ∈ T ∩ A i := fun i => (hTA (A i) ⟨i, rfl⟩).exists
  -- 由截面取出函数：Lean 中这一步用 `Exists.choose`（即 `Classical.choice`）。
  -- 在 ZF 中 `T ∩ A i` 恰有一个元素，函数由公式确定，不需要再做选择。
  exact ⟨fun i => (hex i).choose.2, fun i => (hex i).choose_spec.2.2⟩

namespace Exercises

/-- 习题 1.8（定理 1.2 第 1 条，`ACStrict` 的写法）：设排中律成立。规则"取最小元"给出的
图像是自然数的一族非空子集的选择函数。 -/
theorem least_is_choice (em : ∀ p : Prop, p ∨ ¬p) {I : Type} (A : I → Nat → Prop)
    (h : ∀ i, ∃ n, A i n) :
    ACStrict.IsChoice A (fun i n => A i n ∧ ∀ m, A i m → n ≤ m) := by
  refine ⟨fun i => ?_, fun i n hn => hn.1⟩
  -- 对 `n` 作强归纳：若 `A i n`，则 `A i` 有最小元。
  have least : ∀ n, A i n → ∃ k, A i k ∧ ∀ m, A i m → k ≤ m := by
    intro n
    refine Nat.strongRecOn n (fun n ih hn => ?_)
    -- 用排中律判断：有没有比 `n` 小的 `m` 属于 `A i`。
    cases em (∃ m, m < n ∧ A i m) with
    | inl hlt =>
      obtain ⟨m, hmn, hm⟩ := hlt
      exact ih m hmn hm
    | inr hnot =>
      refine ⟨n, hn, fun m hm => ?_⟩
      cases Nat.lt_or_ge m n with
      | inl hmn => exact absurd ⟨m, hmn, hm⟩ hnot
      | inr hge => exact hge
  -- 最小元存在；两个最小元互相不超过，所以相等。
  obtain ⟨n, hn⟩ := h i
  obtain ⟨k, hk, hkmin⟩ := least n hn
  exact ⟨k, ⟨hk, hkmin⟩, fun k' hk' => Nat.le_antisymm (hk'.2 k hk) (hkmin k' hk'.1)⟩

/-- info: 'AC.Ch01.Exercises.least_is_choice' does not depend on any axioms -/
#guard_msgs in #print axioms least_is_choice

/-- 习题 1.8 第 2 问：把假设 `em` 换成 Lean 的排中律 `Classical.em`，报告中多出三条公理，
都来自 `Classical.em`：它按 Diaconescu 的论证（定理 30.1）由 `Classical.choice`、`propext`
和函数外延性 `funext` 证明，`funext` 又由 `Quot.sound` 推出。 -/
theorem least_is_choice_classical {I : Type} (A : I → Nat → Prop) (h : ∀ i, ∃ n, A i n) :
    ACStrict.IsChoice A (fun i n => A i n ∧ ∀ m, A i m → n ≤ m) :=
  least_is_choice Classical.em A h

/-- info: 'AC.Ch01.Exercises.least_is_choice_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms least_is_choice_classical

end Exercises

end AC.Ch01
