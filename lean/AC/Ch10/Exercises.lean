import AC.Ch06.WellOrdering
import AC.Ch10.Vitali

/-!
# 第 10 章的 Lean 题（习题 10.10）的解答

第 1 问是习题 10.4 的 Lean 写法：`ℝ` 上的良序 `r` 给出 Vitali 集，`V` 由 `[0,1)` 中那些在
自己的等价类与 `[0,1)` 的交里 `r`-最小的点组成，取法由规则确定。第 2 问把它与定理 6.1 的
`AC.Ch06.wellOrdering_of_ac` 合起来，重新得到定理 10.1。
-/

namespace AC.Ch10.Exercises

open Set

/-- 习题 10.10 第 1 问（习题 10.4）：设 `r` 是 `ℝ` 上的良序，则存在 Vitali 集。 -/
theorem exists_vitali_of_wellOrder (r : ℝ → ℝ → Prop) [IsWellOrder ℝ r] :
    ∃ V : Set ℝ, IsVitali V := by
  refine ⟨{v | v ∈ Ico 0 1 ∧ ∀ w ∈ ratClass v ∩ Ico 0 1, ¬ r w v}, fun v hv => hv.1, fun x => ?_⟩
  -- `v` 是 `(x + ℚ) ∩ [0,1)` 在 `r` 下的最小元。
  have hwf : WellFounded r := IsWellOrder.wf
  have hne := (ratClass_inter_Ioo x).2
  set v := hwf.min _ hne with hvdef
  have hv : v ∈ ratClass x ∩ Ico 0 1 := hwf.min_mem _ hne
  refine ⟨v, ⟨⟨hv.2, fun w hw => ?_⟩, hv.1⟩, ?_⟩
  · rw [ratClass_eq_of_mem hv.1] at hw
    exact hwf.not_lt_min _ hw
  · -- 同一等价类中的两个最小元互不在 `r` 下小于对方，由三分律相等。
    rintro w ⟨⟨hw01, hwmin⟩, hwx⟩
    have h1 : ¬ r w v := hwf.not_lt_min (ratClass x ∩ Ico 0 1) ⟨hwx, hw01⟩
    have h2 : ¬ r v w := by
      refine hwmin _ ⟨?_, hv.2⟩
      rw [ratClass_eq_of_mem hwx]
      exact hv.1
    rcases trichotomous_of r w v with h | h | h
    · exact absurd h h1
    · exact h
    · exact absurd h h2

/-- 习题 10.10 第 2 问：由第 1 问和定理 6.1，选择公理推出存在 Vitali 集。 -/
theorem exists_vitali' (hAC : AxiomOfChoice.{0}) : ∃ V : Set ℝ, IsVitali V := by
  obtain ⟨r, hr⟩ := Ch06.wellOrdering_of_ac hAC ℝ
  exact exists_vitali_of_wellOrder r

end AC.Ch10.Exercises
