import AC.Ch45.Calculus

/-!
# 第 45 章的 Lean 题

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

习题 45.8：在 ε 演算中证明习题 45.1 第 1 问，`⊢_ε εx (x = t) = t`，其中 `t` 不含变元 `x`。
-/

namespace AC.Ch45.Exercises

open FirstOrder FirstOrder.Language AC.Ch45

universe u v

variable {L : Language.{u, v}}

/-- 习题 45.8（习题 45.1 第 1 问）：设项 `t` 不含变元 `x`，即 `t` 写成 `t.lift` 放在 `εx` 之下。则
`⊢_ε εx (x = t) = t`，用或不用 ε 外延公理都可以。公式 `x = t` 对项 `t` 的临界公式是
`t = t → εx (x = t) = t`，前件是等词公理。 -/
theorem eps_eq_self (ext : Bool) (t : ETerm L) :
    EpsProvable ext ∅ (εₑ (.var 0 =ₑ t.lift) =ₑ t) := by
  have hc : EpsProvable ext ∅ ((.var 0 =ₑ t.lift).inst t →ₑ
      (.var 0 =ₑ t.lift).inst (εₑ (.var 0 =ₑ t.lift))) :=
    .ax (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, t, rfl⟩))))
  simp only [EFormula.inst, EFormula.subst, ETerm.subst, scons, ETerm.lift_subst_scons] at hc
  exact .mp (.ax (Or.inr (Or.inl (Or.inl ⟨t, rfl⟩)))) hc

end AC.Ch45.Exercises
