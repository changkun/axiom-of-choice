import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import AC.Defs
import AC.Ch01
import AC.Ch02.Sequences
import AC.Ch06.WellOrdering
import AC.Ch07.Principles

/-!
# 更弱的原理（定理 7.18、7.19，命题 7.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。每个蕴含把所用的原理写成显式假设，
证明按正文的论证写。

* 定理 7.18：线序原理给出 `α` 上的线序，由定理 1.2 第 2 条，每个有限集取最小元。
* 定理 7.19：二元集的选择公理只用一次，给出 `𝒬` 的选择函数 `g`。对每个四元集 `A i`，
  `c a` 是 `g` 从 `A i` 的二元子集中取出 `a` 的次数，`M` 是使 `c a` 最小的元素组成的集合，
  `selectRule` 是正文的三条规定。`existsUnique_selectRule` 证明恰有一个元素符合规定，
  所以 `f i` 由 `g` 确定；Lean 中把它取成函数用 `Exists.choose`。有限集写成 `Finset`。
* 命题 7.1 的五条。
-/

namespace AC.Ch07

universe u v

/-! ## 定理 7.18 -/

/-- 定理 7.18：在 ZF 中，线序原理推出有限集的选择公理。 -/
theorem finiteChoice_of_ordering : OrderingPrinciple.{u} → FiniteChoice.{u} := by
  intro hO I α S hne hfin
  -- 线序原理只用在这一步：取 `α` 上的线序 `r`。
  obtain ⟨r, hr⟩ := hO α
  let _ : LinearOrder α :=
    { le := r
      lt := fun a b => r a b ∧ ¬ r b a
      le_refl := refl_of r
      le_trans := fun _ _ _ => trans_of r
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_antisymm := fun _ _ => antisymm_of r
      le_total := total_of r
      toDecidableLE := Classical.decRel r }
  -- 由定理 1.2 第 2 条，`f i = min (S i)` 是选择函数。
  obtain ⟨f, hf⟩ := Ch01.choice_of_finite_subsets S hfin hne
  exact ⟨f, fun i => (hf i).1⟩

/-! ## 定理 7.19 -/

open Classical in
/-- 定理 7.19 的证明中的规定。`s` 是四元集，`G` 从 `s` 的每个二元子集 `q` 中取一个元素。
`c a` 是 `G` 取出 `a` 的次数，`M` 是使 `c a` 最小的 `a` 组成的集合。`x` 符合规定：
`M` 有一个元素时 `x` 是它；有三个元素时 `x` 是 `s \ M` 的元素；有两个元素时 `x = G M`。 -/
def selectRule {α : Type u} (s : Finset α) (G : ∀ q : Finset α, q ⊆ s → q.card = 2 → α)
    (x : α) : Prop :=
  let c : α → ℕ := fun a => ((s.powersetCard 2).filter fun q => ∃ h₁ h₂, G q h₁ h₂ = a).card
  let M := s.filter fun a => ∀ b ∈ s, c a ≤ c b
  (M.card = 1 ∧ x ∈ M) ∨ (M.card = 3 ∧ x ∈ s ∧ x ∉ M) ∨ (M.card = 2 ∧ ∃ h₁ h₂, x = G M h₁ h₂)

/-- 定理 7.19 的证明：四元集 `s` 中恰有一个元素符合 `selectRule`。`c a` 之和是二元子集的
个数 `6`，`6` 不是 `4` 的倍数，所以 `c a` 不全相等，`M` 有 `1`、`2` 或 `3` 个元素。 -/
theorem existsUnique_selectRule {α : Type u} (s : Finset α) (hs : s.card = 4)
    (G : ∀ q : Finset α, q ⊆ s → q.card = 2 → α) (hG : ∀ q h₁ h₂, G q h₁ h₂ ∈ q) :
    ∃! x, x ∈ s ∧ selectRule s G x := by
  classical
  -- 把 `selectRule` 中的 `c` 和 `M` 取出来。
  set c : α → ℕ := fun a => ((s.powersetCard 2).filter fun q => ∃ h₁ h₂, G q h₁ h₂ = a).card
    with hc
  set M := s.filter fun a => ∀ b ∈ s, c a ≤ c b with hM
  have hrule : ∀ x, selectRule s G x ↔
      (M.card = 1 ∧ x ∈ M) ∨ (M.card = 3 ∧ x ∈ s ∧ x ∉ M) ∨
        (M.card = 2 ∧ ∃ h₁ h₂, x = G M h₁ h₂) := by
    intro x
    exact Iff.rfl
  simp only [hrule]
  obtain ⟨a₀, ha₀⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
  -- `F q` 是 `G` 在 `q` 上的值（`q` 不是 `s` 的二元子集时取 `a₀`，这时不用到它）。
  let F : Finset α → α := fun q => if h : q ⊆ s ∧ q.card = 2 then G q h.1 h.2 else a₀
  have hpairs : ∀ q ∈ s.powersetCard 2, q ⊆ s ∧ q.card = 2 := fun q hq =>
    Finset.mem_powersetCard.1 hq
  have hFs : ∀ q ∈ s.powersetCard 2, F q ∈ s := fun q hq => by
    have h := hpairs q hq
    simp only [F, h, and_self, dite_true]
    exact h.1 (hG q h.1 h.2)
  have hcF : ∀ a, c a = ((s.powersetCard 2).filter fun q => F q = a).card := by
    intro a
    simp only [hc]
    congr 1
    refine Finset.filter_congr fun q hq => ?_
    have h := hpairs q hq
    have hF : F q = G q h.1 h.2 := by simp only [F, h, and_self, dite_true]
    rw [hF]
    exact ⟨fun ⟨_, _, he⟩ => he, fun he => ⟨h.1, h.2, he⟩⟩
  -- `s` 的每个二元子集恰好贡献给一个元素，所以 `c a` 之和是 `C(4, 2) = 6`。
  have hsum : ∑ a ∈ s, c a = 6 := by
    simp only [hcF]
    rw [← Finset.card_eq_sum_card_fiberwise hFs, Finset.card_powersetCard, hs]
    rfl
  -- `M` 非空：`c` 在 `s` 上取到最小值。
  have hMne : M.Nonempty := by
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s c ⟨a₀, ha₀⟩
    exact ⟨a, Finset.mem_filter.2 ⟨ha, hmin⟩⟩
  have hMs : M ⊆ s := Finset.filter_subset _ _
  -- `M ≠ s`：否则四个数 `c a` 全相等，和是 `4` 的倍数。
  have hM4 : M.card ≠ 4 := by
    intro h4
    have hMeq : M = s := Finset.eq_of_subset_of_card_le hMs (by omega)
    have hall : ∀ a ∈ s, c a = c a₀ := by
      intro a ha
      have ha' : a ∈ M := hMeq ▸ ha
      have ha₀' : a₀ ∈ M := hMeq ▸ ha₀
      exact le_antisymm ((Finset.mem_filter.1 ha').2 a₀ ha₀) ((Finset.mem_filter.1 ha₀').2 a ha)
    rw [Finset.sum_congr rfl hall, Finset.sum_const, hs, smul_eq_mul] at hsum
    omega
  have hMle : M.card ≤ 4 := hs ▸ Finset.card_le_card hMs
  have hMpos : 0 < M.card := Finset.card_pos.2 hMne
  -- 三种情形。
  have hcases : M.card = 1 ∨ M.card = 2 ∨ M.card = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · -- `M` 有一个元素：取这个元素。
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
    refine ⟨x, ⟨hMs (by simp [hx]), Or.inl ⟨h1, by simp [hx]⟩⟩, ?_⟩
    rintro y ⟨-, hy | hy | hy⟩
    · simpa [hx] using hy.2
    · omega
    · omega
  · -- `M` 有两个元素：`M` 是 `s` 的二元子集，取 `G M`。
    refine ⟨G M hMs h2, ⟨hMs (hG M hMs h2), Or.inr (Or.inr ⟨h2, hMs, h2, rfl⟩)⟩, ?_⟩
    rintro y ⟨-, hy | hy | hy⟩
    · omega
    · omega
    · obtain ⟨-, h₁, h₂, rfl⟩ := hy
      rfl
  · -- `M` 有三个元素：取 `s \ M` 中唯一的元素。
    have hcard : (s \ M).card = 1 := by rw [Finset.card_sdiff_of_subset hMs, hs, h3]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard
    have hxs : x ∈ s \ M := by simp [hx]
    refine ⟨x, ⟨(Finset.mem_sdiff.1 hxs).1, Or.inr (Or.inl ⟨h3, Finset.mem_sdiff.1 hxs⟩)⟩, ?_⟩
    rintro y ⟨-, hy | hy | hy⟩
    · omega
    · have : y ∈ s \ M := Finset.mem_sdiff.2 hy.2
      simpa [hx] using this
    · omega

/-- 定理 7.19：在 ZF 中，二元集的选择公理推出四元集的选择公理。 -/
theorem choiceFour_of_choiceTwo : ChoiceN.{u} 2 → ChoiceN.{u} 4 := by
  intro h2 I α A hA
  classical
  -- `𝒬`：包含于某个 `A i` 的全体二元集。
  let Q := {q : Set α // (∃ i, q ⊆ A i) ∧ Nonempty (q ≃ Fin 2)}
  -- 二元集的选择公理只用在这一步：`𝒬` 有选择函数 `g`。
  obtain ⟨g, hg⟩ := h2 (fun q : Q => q.1) (fun q => q.2.2)
  -- `A i` 是有限集，写成 `Finset` `s i`，它有 `4` 个元素。
  have hfin : ∀ i, (A i).Finite := fun i => by
    obtain ⟨e⟩ := hA i
    exact Set.finite_coe_iff.1 (Finite.of_equiv _ e.symm)
  let s : I → Finset α := fun i => (hfin i).toFinset
  have hs : ∀ i, (s i).card = 4 := fun i => by
    obtain ⟨e⟩ := hA i
    rw [← Set.ncard_eq_toFinset_card _ (hfin i), ← Nat.card_coe_set_eq, Nat.card_congr e,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  -- `G i q`：`g` 在 `s i` 的二元子集 `q` 上的值。
  let G : ∀ i (q : Finset α), q ⊆ s i → q.card = 2 → α := fun i q h₁ h₂ =>
    g ⟨↑q, ⟨i, fun x hx => (hfin i).mem_toFinset.1 (h₁ hx)⟩, ⟨Finset.equivFinOfCardEq h₂⟩⟩
  have hG : ∀ i q h₁ h₂, G i q h₁ h₂ ∈ q := fun i q h₁ h₂ =>
    hg ⟨↑q, ⟨i, fun x hx => (hfin i).mem_toFinset.1 (h₁ hx)⟩, ⟨Finset.equivFinOfCardEq h₂⟩⟩
  -- 对每个 `i`，恰有一个元素符合规定，`f i` 是这个元素，它由 `g` 用公式确定。
  have key := fun i => existsUnique_selectRule (s i) (hs i) (G i) (hG i)
  exact ⟨fun i => (key i).exists.choose,
    fun i => (hfin i).mem_toFinset.1 (key i).exists.choose_spec.1⟩

/-! ## 命题 7.1 -/

/-- 命题 7.1 第 1 条：可数选择公理推出 `AC_ω(ℝ)`，这是特例。 -/
theorem countableChoiceReal_of_countableChoice :
    CountableChoice.{0} → Ch02.CountableChoiceReal :=
  fun h S hS => h S hS

/-- 命题 7.1 第 2 条：选择公理推出实数集可良序化，这是良序定理（定理 6.1）的特例。 -/
theorem realsWellOrderable_of_ac : AxiomOfChoice.{0} → RealsWellOrderable :=
  fun h => Ch06.wellOrdering_of_ac h ℝ

/-- 命题 7.1 第 3 条：实数集可良序化推出 `ℝ` 的非空子集组成的每个集合族 `S i` 都有选择函数：
`f i` 是 `S i` 在良序下的最小元。最小元唯一；Lean 的 `WellFounded.min` 用 `Classical.choice`
把它取成函数。 -/
theorem choice_real_of_wellOrderable : RealsWellOrderable →
    ∀ {I : Type u} (S : I → Set ℝ), (∀ i, (S i).Nonempty) → ∃ f : I → ℝ, ∀ i, f i ∈ S i := by
  rintro ⟨r, hr⟩ I S hS
  exact ⟨fun i => hr.wf.min (S i) (hS i), fun i => hr.wf.min_mem (S i) (hS i)⟩

/-- 命题 7.1 第 3 条（特别地）：实数集可良序化推出 `AC_ω(ℝ)`。 -/
theorem countableChoiceReal_of_wellOrderable : RealsWellOrderable → Ch02.CountableChoiceReal :=
  fun h S hS => choice_real_of_wellOrderable h S hS

/-- 命题 7.1 第 4 条：有限集的选择公理推出每个 n 元集的选择公理（`n` 是正整数）。 -/
theorem choiceN_of_finiteChoice {n : ℕ} (hn : 0 < n) : FiniteChoice.{u} → ChoiceN.{u} n := by
  intro h I α S hS
  refine h S (fun i => ?_) (fun i => ?_)
  · obtain ⟨e⟩ := hS i
    obtain ⟨x, hx⟩ := e.symm ⟨0, hn⟩
    exact ⟨x, hx⟩
  · obtain ⟨e⟩ := hS i
    exact Set.finite_coe_iff.1 (Finite.of_equiv _ e.symm)

/-- 命题 7.1 第 5 条：`mn` 元集的选择公理推出 n 元集的选择公理。`A i × m` 恰有 `mn` 个元素，
它的元素的第一个分量属于 `A i`。 -/
theorem choiceN_of_choiceN_mul (m n : ℕ) : ChoiceN.{u} (m * n) → ChoiceN.{u} n := by
  intro h I α A hA
  -- `A i × m` 写成 `α × Fin m` 的子集 `A i ×ˢ univ`。
  let B : I → Set (α × ULift.{u} (Fin m)) := fun i => A i ×ˢ Set.univ
  have hB : ∀ i, Nonempty (B i ≃ Fin (m * n)) := fun i => by
    obtain ⟨e⟩ := hA i
    exact ⟨(Equiv.Set.prod (A i) Set.univ).trans
      ((e.prodCongr ((Equiv.Set.univ _).trans Equiv.ulift)).trans
        ((Equiv.prodComm _ _).trans finProdFinEquiv))⟩
  -- 假设只用在这一步：`(A i × m)` 有选择函数 `h'`。
  obtain ⟨h', hh'⟩ := h B hB
  exact ⟨fun i => (h' i).1, fun i => (hh' i).1⟩

end AC.Ch07
