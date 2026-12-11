import Mathlib.Data.Finset.Insert
import Mathlib.Data.Set.Lattice.Bounded
import AC.Defs

/-!
# Zorn 引理推出 Tukey 引理，Tukey 引理推出选择公理（定理 6.7）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。两个蕴含都把所用的原理写成显式假设，
证明按书中的论证写。

* Zorn 引理推出 Tukey 引理：把 Zorn 引理用于具有有限特征的集合族，按包含关系排序。
  一条链的并的每个有限子集落在链的某一个成员中，所以并仍属于集合族。
* Tukey 引理推出选择公理：`I × α` 中满足 `x ∈ S i` 的有序对 `(i, x)` 组成的单值子集
  构成一个具有有限特征的集合族。它的极大元在每个 `i` 处都有定义，是一个选择函数的图像。
-/

namespace AC.Ch06

universe u

/-- 定理 6.7：设 Zorn 引理成立，则非空的、具有有限特征的集合族有在包含关系下极大的成员。 -/
theorem tukey_of_zorn : ZornLemma.{u} → TukeyLemma.{u} := by
  intro hZ α F hF hFC
  classical
  -- 集合族中成员的有限子集仍在集合族中。
  have hfin : ∀ s ∈ F, ∀ t : Finset α, (↑t : Set α) ⊆ s → (↑t : Set α) ∈ F :=
    fun s hs => (hFC s).1 hs
  -- 每条链有上界。
  have hbound : ∀ K : Set {s : Set α // s ∈ F}, IsChain (· ≤ ·) K → BddAbove K := by
    intro K hK
    rcases K.eq_empty_or_nonempty with hKe | ⟨c₀, hc₀⟩
    · -- 空链：集合族中任意一个成员都是上界。
      obtain ⟨s₀, hs₀⟩ := hF
      refine ⟨⟨s₀, hs₀⟩, ?_⟩
      intro c hc
      rw [hKe] at hc
      exact hc.elim
    · -- 非空链：上界是链中各成员的并 `U`。
      -- 先证明 `U` 的每个有限子集落在链的某一个成员中。
      have hone : ∀ t : Finset α, (↑t : Set α) ⊆ ⋃ c ∈ K, c.1 →
          ∃ c ∈ K, (↑t : Set α) ⊆ c.1 := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨c₀, hc₀, by simp⟩
        | insert a t _ ih =>
          intro hat
          rw [Finset.coe_insert, Set.insert_subset_iff] at hat
          obtain ⟨c, hcK, htc⟩ := ih hat.2
          have ha := hat.1
          simp only [Set.mem_iUnion] at ha
          obtain ⟨d, hdK, had⟩ := ha
          -- `c` 与 `d` 可比较，取较大的一个。
          rcases hK.total hcK hdK with hcd | hdc
          · refine ⟨d, hdK, ?_⟩
            rw [Finset.coe_insert, Set.insert_subset_iff]
            exact ⟨had, htc.trans hcd⟩
          · refine ⟨c, hcK, ?_⟩
            rw [Finset.coe_insert, Set.insert_subset_iff]
            exact ⟨hdc had, htc⟩
      -- 由有限特征，`U` 属于集合族。
      have hU : (⋃ c ∈ K, c.1) ∈ F := by
        refine (hFC _).2 fun t ht => ?_
        obtain ⟨c, _, htc⟩ := hone t ht
        exact hfin c.1 c.2 t htc
      refine ⟨⟨⋃ c ∈ K, c.1, hU⟩, ?_⟩
      intro c hc x hx
      exact Set.mem_biUnion hc hx
  -- 由 Zorn 引理得到极大成员。
  obtain ⟨m, hm⟩ := hZ {s : Set α // s ∈ F} hbound
  exact ⟨m.1, m.2, fun s hs hms => congrArg Subtype.val (hm ⟨s, hs⟩ hms)⟩

/-- 定理 6.7 反方向：设 Tukey 引理成立，则每一族非空集合都有选择函数。 -/
theorem ac_of_tukey : TukeyLemma.{u} → AxiomOfChoice.{u} := by
  intro hT I α S hS
  classical
  -- 单值子集组成的集合族：只含满足 `x ∈ S i` 的有序对，第一个坐标相同的两个有序对相等。
  let F : Set (Set (I × α)) :=
    {G | (∀ p ∈ G, p.2 ∈ S p.1) ∧ ∀ p ∈ G, ∀ q ∈ G, p.1 = q.1 → p = q}
  -- 这两个条件都只涉及至多两个有序对，所以集合族具有有限特征。
  have hFC : FiniteCharacter F := by
    intro G
    constructor
    · intro hG t ht
      exact ⟨fun p hp => hG.1 p (ht hp), fun p hp q hq => hG.2 p (ht hp) q (ht hq)⟩
    · intro h
      refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
      · have hp' := h {p} (by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact hp)
        exact hp'.1 p (by simp)
      · have hpq' := h {p, q} (by
          rw [Finset.coe_pair, Set.insert_subset_iff, Set.singleton_subset_iff]
          exact ⟨hp, hq⟩)
        exact hpq'.2 p (by simp) q (by simp) hpq
  have hFne : F.Nonempty := ⟨∅, fun _ hp => hp.elim, fun _ hp => hp.elim⟩
  obtain ⟨m, hmF, hmax⟩ := hT F hFne hFC
  -- 极大元在每个 `i` 处都有定义。
  have htot : ∀ i, ∃ x, (i, x) ∈ m := by
    intro i
    by_contra hne0
    have hne : ∀ x, (i, x) ∉ m := fun x hx => hne0 ⟨x, hx⟩
    obtain ⟨x₀, hx₀⟩ := hS i
    -- 把 `(i, x₀)` 加入 `m` 仍得到集合族中的成员。
    have hins : insert (i, x₀) m ∈ F := by
      refine ⟨?_, ?_⟩
      · rintro p (rfl | hp)
        · exact hx₀
        · exact hmF.1 p hp
      · rintro p (rfl | hp) q (rfl | hq) hpq
        · rfl
        · have hiq : i = q.1 := hpq
          exact absurd (show (i, q.2) ∈ m by rw [hiq]; exact hq) (hne q.2)
        · have hpi : p.1 = i := hpq
          exact absurd (show (i, p.2) ∈ m by rw [← hpi]; exact hp) (hne p.2)
        · exact hmF.2 p hp q hq hpq
    have hmeq := hmax _ hins (Set.subset_insert _ _)
    exact hne x₀ (hmeq ▸ Set.mem_insert _ _)
  -- 由图像取出函数：Lean 中这一步用 `Exists.choose`（即 `Classical.choice`）。
  -- 在 ZF 中极大元 `m` 本身就是函数，不需要再做选择。
  exact ⟨fun i => (htot i).choose, fun i => hmF.1 _ (htot i).choose_spec⟩

end AC.Ch06
