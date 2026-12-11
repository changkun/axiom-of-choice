import AC.Ch06.Kelley
import AC.Defs

/-!
# 第 9 章的 Lean 题（习题 9.9）的解答

习题 9.2 的 Lean 形式：可数多个紧空间的乘积总是紧的，则可数选择公理成立。证明照搬
`AC.Ch06.ac_of_tychonoff`，指标集换成 `ℕ`，用到第 6 章的拓扑 `AC.Ch06.kelleyTopology`。
假设只用在一处：由它得到乘积 `∀ n, Option (S n)` 是紧的。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch09.Exercises

universe u

open AC.Ch06

attribute [local instance] kelleyTopology

/-- 习题 9.9：可数多个紧空间的乘积在乘积拓扑下是紧空间。 -/
def CountableTychonoff : Prop :=
  ∀ (X : ℕ → Type u) [∀ n, TopologicalSpace (X n)],
    (∀ n, CompactSpace (X n)) → CompactSpace (∀ n, X n)

/-- 习题 9.9（习题 9.2 的 Lean 形式）：如果可数多个紧空间的乘积总是紧的，那么可数选择公理成立。 -/
theorem countableChoice_of_countableTychonoff :
    CountableTychonoff.{u} → CountableChoice.{u} := by
  intro hT α S hS
  -- 每个 `Y n = Option (S n)` 是紧空间。
  have hc : ∀ n, CompactSpace (Option (S n)) := fun n =>
    kelleyTopology_compactSpace (hS n).to_subtype
  -- 由假设，乘积 `∀ n, Y n` 是紧空间。这是唯一用到假设的一步。
  have hY : CompactSpace (∀ n, Option (S n)) := hT (fun n => Option (S n)) hc
  -- `Z n` 由第 `n` 个坐标不是 `none` 的点组成，它是闭集。
  let Z : ℕ → Set (∀ n, Option (S n)) := fun n => {y | (y n).isSome}
  have hZ : ∀ n, IsClosed (Z n) := by
    intro n
    have hcl : IsClosed {o : Option (S n) | o.isSome} := by
      rw [← isOpen_compl_iff]
      refine kelleyTopology_isOpen_iff.2 (Or.inl fun o ho => ?_)
      cases o with
      | none => rfl
      | some x => exact absurd rfl ho
    have hpre : Z n = (fun y : ∀ n, Option (S n) => y n) ⁻¹' {o | o.isSome} := rfl
    rw [hpre]
    exact hcl.preimage (continuous_apply n)
  -- 有限多个 `Z n` 的交非空。
  have hfin : ∀ t : Finset ℕ, (⋂ n ∈ t, Z n).Nonempty := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨fun _ => none, by simp⟩
    | insert a t _ ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨x, hx⟩ := hS a
      refine ⟨Function.update y a (some ⟨x, hx⟩), Set.mem_iInter₂.2 fun n hn => ?_⟩
      by_cases hna : n = a
      · subst hna
        show (Function.update y n (some ⟨x, hx⟩) n).isSome
        rw [Function.update_self]
        rfl
      · have hnt : n ∈ t := (Finset.mem_insert.1 hn).resolve_left hna
        show (Function.update y a (some ⟨x, hx⟩) n).isSome
        rw [Function.update_of_ne hna]
        exact Set.mem_iInter₂.1 hy n hnt
  -- 紧空间中具有有限交性质的闭集合族的交非空，交中的点给出选择函数。
  -- 这里显式地用 `hY`，不经过实例搜索，以免找到 Mathlib 的 `Pi.compactSpace`。
  obtain ⟨y, -, hy⟩ := hY.isCompact_univ.inter_iInter_nonempty Z hZ fun t => by
    simpa using hfin t
  have hy' : ∀ n, y ∈ Z n := Set.mem_iInter.1 hy
  exact ⟨fun n => ((y n).get (hy' n)).1, fun n => ((y n).get (hy' n)).2⟩

end AC.Ch09.Exercises
