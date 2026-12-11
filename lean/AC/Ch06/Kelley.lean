import Mathlib.Data.Finset.Insert
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import AC.Defs

/-!
# Tychonoff 定理推出选择公理（定理 6.10 反方向，Kelley 1950）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。定理把 Tychonoff 定理写成显式假设，
证明按书中的论证，并且真正用到这个假设：选择函数是由乘积空间的
紧性得到的一个点给出的。

设 `S i` 是一族非空集合。书中的 `Y i = S i ∪ {*}` 在这里写成 `Option (S i)`，
新添的点 `*` 是 `none`。`Y i` 上的拓扑只有三个开集：空集、`{none}` 和全空间。

* 每个 `Y i` 是紧空间：含某个点 `some x` 的开集是全空间。
* 由假设，乘积 `∀ i, Y i` 是紧空间。
* `Z i = {y | (y i).isSome}` 由第 `i` 个坐标不是 `none` 的点组成。它是闭集 `{none}ᶜ`
  在第 `i` 个投影下的原像，是闭集。
* 有限多个 `Z i` 的交非空：对有限指标集做归纳，每一步只从一个 `S a` 中取一个元素，
  其余坐标取 `none`。
* 紧空间中具有有限交性质的闭集合族的交非空。交中的点 `y` 在每个坐标上取值于 `S i`，
  它就是选择函数。
-/

namespace AC.Ch06

universe u

/-- 定理 6.10 反方向的证明：`Y i = Option β` 上只有三个开集的拓扑，空集、`{none}` 和全空间。 -/
@[instance_reducible]
def kelleyTopology (β : Type u) : TopologicalSpace (Option β) where
  IsOpen U := U ⊆ {none} ∨ U = Set.univ
  isOpen_univ := Or.inr rfl
  isOpen_inter U V hU hV := by
    rcases hU with hU | rfl
    · exact Or.inl (Set.inter_subset_left.trans hU)
    · rcases hV with hV | rfl
      · exact Or.inl (Set.inter_subset_right.trans hV)
      · exact Or.inr (Set.inter_self _)
  isOpen_sUnion F hF := by
    by_cases h : ∃ U ∈ F, U = Set.univ
    · obtain ⟨U, hUF, rfl⟩ := h
      exact Or.inr (Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem hUF))
    · exact Or.inl (Set.sUnion_subset fun U hU => (hF U hU).resolve_right fun hu => h ⟨U, hU, hu⟩)

attribute [local instance] kelleyTopology

/-- 定理 6.10 反方向的证明：在拓扑 `kelleyTopology` 下，`U` 是开集当且仅当 `U ⊆ {none}` 或 `U` 是全空间。 -/
theorem kelleyTopology_isOpen_iff {β : Type u} {U : Set (Option β)} :
    IsOpen U ↔ U ⊆ {none} ∨ U = Set.univ :=
  Iff.rfl

/-- 定理 6.10 反方向的证明：`β` 非空时，`Option β` 在拓扑 `kelleyTopology` 下是紧空间。 -/
theorem kelleyTopology_compactSpace {β : Type u} (h : Nonempty β) : CompactSpace (Option β) := by
  obtain ⟨x₀⟩ := h
  refine ⟨isCompact_of_finite_subcover fun U hU hcover => ?_⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover (Set.mem_univ (some x₀)))
  have hUj : U j = Set.univ :=
    (kelleyTopology_isOpen_iff.1 (hU j)).resolve_left fun hsub =>
      Option.some_ne_none x₀ (Set.mem_singleton_iff.1 (hsub hj))
  refine ⟨{j}, fun y _ => Set.mem_iUnion₂.2 ⟨j, Finset.mem_singleton_self j, ?_⟩⟩
  rw [hUj]
  exact Set.mem_univ y

/-- 定理 6.10 反方向（Kelley 1950）：设 Tychonoff 定理成立，则每一族非空集合都有选择函数。 -/
theorem ac_of_tychonoff : TychonoffTheorem.{u} → AxiomOfChoice.{u} := by
  intro hT I α S hS
  -- 每个 `Y i = Option (S i)` 是紧空间。
  have hc : ∀ i, CompactSpace (Option (S i)) := fun i =>
    kelleyTopology_compactSpace (hS i).to_subtype
  -- 由 Tychonoff 定理，乘积 `∀ i, Y i` 是紧空间。
  have hY : CompactSpace (∀ i, Option (S i)) := hT I (fun i => Option (S i)) hc
  -- `Z i` 由第 `i` 个坐标不是 `none` 的点组成。
  let Z : I → Set (∀ i, Option (S i)) := fun i => {y | (y i).isSome}
  -- `{none}` 是开集，所以它的补集是闭集，`Z i` 是这个闭集在投影下的原像。
  have hZ : ∀ i, IsClosed (Z i) := by
    intro i
    have hcl : IsClosed {o : Option (S i) | o.isSome} := by
      rw [← isOpen_compl_iff]
      refine kelleyTopology_isOpen_iff.2 (Or.inl fun o ho => ?_)
      cases o with
      | none => rfl
      | some x => exact absurd rfl ho
    have hpre : Z i = (fun y : ∀ i, Option (S i) => y i) ⁻¹' {o | o.isSome} := rfl
    rw [hpre]
    exact hcl.preimage (continuous_apply i)
  -- 有限多个 `Z i` 的交非空。对有限指标集归纳：空集时取处处为 `none` 的点；
  -- 添入指标 `a` 时，只从 `S a` 中取一个元素，改写第 `a` 个坐标。
  have hfin : ∀ t : Finset I, (⋂ i ∈ t, Z i).Nonempty := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨fun _ => none, by simp⟩
    | insert a t _ ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨x, hx⟩ := hS a
      refine ⟨Function.update y a (some ⟨x, hx⟩), Set.mem_iInter₂.2 fun i hi => ?_⟩
      by_cases hia : i = a
      · subst hia
        show (Function.update y i (some ⟨x, hx⟩) i).isSome
        rw [Function.update_self]
        rfl
      · have hit : i ∈ t := (Finset.mem_insert.1 hi).resolve_left hia
        show (Function.update y a (some ⟨x, hx⟩) i).isSome
        rw [Function.update_of_ne hia]
        exact Set.mem_iInter₂.1 hy i hit
  -- 紧空间中闭集合族具有有限交性质，所以全体 `Z i` 的交非空。
  obtain ⟨y, hy⟩ := CompactSpace.iInter_nonempty hZ hfin
  -- 交中的点 `y` 在每个坐标 `i` 上取值于 `S i`，给出选择函数。
  -- 这里的 `y` 由存在量词消去得到，不需要再做选择。
  have hy' : ∀ i, y ∈ Z i := Set.mem_iInter.1 hy
  exact ⟨fun i => ((y i).get (hy' i)).1, fun i => ((y i).get (hy' i)).2⟩

end AC.Ch06
