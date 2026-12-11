import ACStrict.Basic

/-!
# 选择公理与"每个满射有右逆"等价（定理 6.3）

满射 `g : α → β` 以图像给出：`g a b` 表示 `g` 把 `a` 映到 `b`。右逆 `h : β → α`
同样以图像给出，条件 `∀ b a, h b a → g a b` 就是 `g (h b) = b`。

两个方向都不用排中律。
-/

namespace ACStrict

universe u

/-- 定理 6.3：每个满射 `g` 有右逆 `h`，即 `g (h b) = b`；两个函数都以图像给出。 -/
def RightInverse : Prop :=
  ∀ (α β : Type u) (g : α → β → Prop), IsGraph g → (∀ b, ∃ a, g a b) →
    ∃ h : β → α → Prop, IsGraph h ∧ ∀ b a, h b a → g a b

/-- 定理 6.3：选择公理推出每个满射有右逆，`h b` 取自原像 `{a | g a b}`。 -/
theorem rightInverse_of_ac (hAC : AxiomOfChoice.{u}) : RightInverse.{u} := by
  intro α β g _ hsurj
  obtain ⟨h, hh, hsel⟩ := hAC β α (fun b a => g a b) hsurj
  exact ⟨h, hh, hsel⟩

/-- info: 'ACStrict.rightInverse_of_ac' does not depend on any axioms -/
#guard_msgs in #print axioms rightInverse_of_ac

/-- 定理 6.3 反方向：每个满射有右逆推出选择公理，满射取有序对 `(i, x)`（`x ∈ S i`）到 `i` 的投影。 -/
theorem ac_of_rightInverse (hR : RightInverse.{u}) : AxiomOfChoice.{u} := by
  intro I α S hS
  obtain ⟨h, hhg, hhs⟩ := hR {p : I × α // S p.1 p.2} I (fun p i => p.1.1 = i)
    (fun p => ⟨p.1.1, rfl, fun i hi => hi.symm⟩)
    (fun i => match hS i with | ⟨x, hx⟩ => ⟨⟨(i, x), hx⟩, rfl⟩)
  refine ⟨fun i x => ∃ p, h i p ∧ p.1.2 = x, ?_, ?_⟩
  · intro i
    obtain ⟨p, hp, hpu⟩ := hhg i
    refine ⟨p.1.2, ⟨p, hp, rfl⟩, ?_⟩
    intro y ⟨q, hq, hqy⟩
    have hqp : q = p := hpu q hq
    subst hqp
    exact hqy.symm
  · intro i x ⟨p, hp, hpx⟩
    have hpi : p.1.1 = i := hhs i p hp
    subst hpx
    subst hpi
    exact p.2

/-- info: 'ACStrict.ac_of_rightInverse' does not depend on any axioms -/
#guard_msgs in #print axioms ac_of_rightInverse

/-- 定理 6.3 的两个方向合起来：选择公理与"每个满射有右逆"等价。 -/
theorem ac_iff_rightInverse : AxiomOfChoice.{u} ↔ RightInverse.{u} :=
  ⟨rightInverse_of_ac, ac_of_rightInverse⟩

/-- info: 'ACStrict.ac_iff_rightInverse' does not depend on any axioms -/
#guard_msgs in #print axioms ac_iff_rightInverse

end ACStrict
