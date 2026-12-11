import Mathlib.Order.Preorder.Chain
import Mathlib.Order.SetNotation
import Mathlib.Data.Set.Lattice.Bounded
import AC.Defs

/-!
# Zorn 引理与 Hausdorff 极大原理等价（定理 6.6）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。两个方向都把所用的原理写成显式假设，
证明按书中的论证写。

* Zorn 引理推出 Hausdorff 极大原理：把 Zorn 引理用于偏序集中所有链组成的集合族，
  按包含关系排序。一族链若按包含关系成链，它们的并仍是链。
* Hausdorff 极大原理推出 Zorn 引理：取一条极大链，它的上界 `u` 是极大元。
  若 `u ≤ a`，把 `a` 加入极大链仍得到链，所以 `a` 已在链中，`a ≤ u`。
-/

namespace AC.Ch06

universe u

/-- 定理 6.6：设 Zorn 引理成立，则每个偏序集都有极大链。 -/
theorem hausdorff_of_zorn : ZornLemma.{u} → HausdorffMaximalPrinciple.{u} := by
  intro hZ α _
  -- 链的链有上界：它们的并。
  have hbound : ∀ K : Set {c : Set α // IsChain (· ≤ ·) c}, IsChain (· ≤ ·) K → BddAbove K := by
    intro K hK
    refine ⟨⟨⋃ c ∈ K, c.1, ?_⟩, ?_⟩
    · -- 并中的两个元素分属 `K` 中的两条链，较大的一条链同时含有它们。
      intro x hx y hy hxy
      simp only [Set.mem_iUnion] at hx hy
      obtain ⟨c, hcK, hxc⟩ := hx
      obtain ⟨d, hdK, hyd⟩ := hy
      rcases hK.total hcK hdK with hcd | hdc
      · exact d.2 (hcd hxc) hyd hxy
      · exact c.2 hxc (hdc hyd) hxy
    · intro c hc x hx
      exact Set.mem_biUnion hc hx
  -- 由 Zorn 引理得到一条按包含关系极大的链。
  obtain ⟨m, hm⟩ := hZ {c : Set α // IsChain (· ≤ ·) c} hbound
  refine ⟨m.1, m.2, fun t ht hmt => ?_⟩
  exact (congrArg Subtype.val (hm ⟨t, ht⟩ hmt)).symm

/-- 定理 6.6 反方向：设 Hausdorff 极大原理成立，则 Zorn 引理成立。 -/
theorem zorn_of_hausdorff : HausdorffMaximalPrinciple.{u} → ZornLemma.{u} := by
  intro hH α _ hchain
  obtain ⟨c, hc⟩ := hH α
  obtain ⟨u, hu⟩ := hchain c hc.1
  refine ⟨u, fun a hua => ?_⟩
  -- 链中每个元素都不超过 `u ≤ a`，所以把 `a` 加入链仍得到链。
  have hca : IsChain (· ≤ ·) (insert a c) :=
    hc.1.insert fun b hb _ => Or.inr ((hu hb).trans hua)
  -- 由链的极大性，`a` 已在链中，所以 `a ≤ u`。
  have hac : a ∈ c := (hc.2 hca (Set.subset_insert a c)) ▸ Set.mem_insert a c
  exact le_antisymm (hu hac) hua

end AC.Ch06
