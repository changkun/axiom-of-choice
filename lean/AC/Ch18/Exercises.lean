import AC.Ch18.Forcing

/-!
# 习题 18.8 的解答

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch18.Exercises

universe u

open AC.Ch18

/-- 习题 18.8 第 1 问：设力迫偏序 `ℙ` 的每个条件上方都有两个不兼容的条件，`G` 是滤子。则 `ℙ \ G` 是
稠密集。 -/
theorem dense_sdiff_of_splitting (ℙ : ForcingPoset.{u})
    (hsplit : ∀ p ∈ ℙ.carrier, ∃ q r, ℙ.Le p q ∧ ℙ.Le p r ∧ ¬ℙ.Compatible q r)
    {G : ZFSet.{u}} (hG : ℙ.IsFilter G) : ℙ.IsDense (ℙ.carrier \ G) := by
  refine ⟨fun x hx => (ZFSet.mem_sdiff.1 hx).1, fun p hp => ?_⟩
  obtain ⟨q, r, hpq, hpr, hqr⟩ := hsplit p hp
  by_cases hq : q ∈ G
  · by_cases hr : r ∈ G
    · -- `q`、`r` 都属于 `G` 时，滤子给出比二者都强的 `s ∈ G ⊆ ℙ`，它们兼容，矛盾。
      obtain ⟨s, hs, hqs, hrs⟩ := hG.2.2.2 q hq r hr
      exact absurd ⟨s, hG.1 hs, hqs, hrs⟩ hqr
    · exact ⟨r, ZFSet.mem_sdiff.2 ⟨(ℙ.mem_of_le hpr).2, hr⟩, hpr⟩
  · exact ⟨q, ZFSet.mem_sdiff.2 ⟨(ℙ.mem_of_le hpq).2, hq⟩, hpq⟩

/-- 习题 18.8 第 2 问：在同样的条件下，滤子 `G` 不能与每个稠密集都相交：它与 `ℙ \ G` 不相交。 -/
theorem not_forall_dense_meets (ℙ : ForcingPoset.{u})
    (hsplit : ∀ p ∈ ℙ.carrier, ∃ q r, ℙ.Le p q ∧ ℙ.Le p r ∧ ¬ℙ.Compatible q r)
    {G : ZFSet.{u}} (hG : ℙ.IsFilter G) : ¬∀ D, ℙ.IsDense D → ∃ p ∈ D, p ∈ G := by
  intro h
  obtain ⟨p, hpD, hpG⟩ := h _ (dense_sdiff_of_splitting ℙ hsplit hG)
  exact (ZFSet.mem_sdiff.1 hpD).2 hpG

end AC.Ch18.Exercises
