import Mathlib.SetTheory.Cardinal.Arithmetic
import AC.Defs

/-!
# 无穷集与自身的乘积等势（定理 6.5）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

本文件只有正方向，引用 Mathlib 的 `Cardinal.mul_eq_self`。反方向（Tarski 1924）
另有文件。
-/

namespace AC.Ch06

universe u

/-- 定理 6.5：对每个无穷集 `α`，`α × α` 与 `α` 之间有双射。 -/
theorem prod_self_equiv (α : Type u) [Infinite α] : Nonempty (α × α ≃ α) := by
  apply Cardinal.eq.1
  rw [Cardinal.mk_prod, Cardinal.lift_id,
    Cardinal.mul_eq_self (Cardinal.infinite_iff.1 inferInstance)]

end AC.Ch06
