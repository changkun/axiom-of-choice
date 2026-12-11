import Mathlib.Data.Set.Basic

/-!
# 定理 43.4 证明中的普通数学

定理 43.4 说的是 HOL Light 的逻辑能证明什么，库中没有这个形式系统，所以它只有数学陈述。这里证明的是它的证明中
与形式系统无关的那一步：设 `ε` 对类型 `β` 上的每个性质 `P` 给出一个元素 `ε P`，满足 SELECT_AX
（只要某个 `y` 满足 `P`，`ε P` 就满足 `P`），则 `f = λx. ε (λy. R x y)` 是 `∀x ∃y R x y` 的见证函数。
`ε` 是假设，不是 Lean 的 `Classical.epsilon`；HOL Light 的 `bool` 写成 Lean 的 `Prop`。

第 32 章的 `AC.Ch32.choice_of_tau` 对 Bourbaki 的 `τ` 证明集合族的形式，所用的算子和公理与这里相同。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以库 `AC` 中
Lean 一般不检查选择公理的使用；这里的定理的公理报告是不依赖任何公理。
-/

namespace AC.Ch43

universe u v

/-- 定理 43.4 证明中的普通数学：设 `ε : (β → Prop) → β` 满足 SELECT_AX，则对每个 `R : α → β → Prop`，
`∀x ∃y R x y` 推出 `∃f ∀x R x (f x)`，见证是 `f = λx. ε (λy. R x y)`。 -/
theorem choice_of_epsilon {α : Type u} {β : Type v} (ε : (β → Prop) → β)
    (hε : ∀ (P : β → Prop) (y : β), P y → P (ε P)) (R : α → β → Prop) :
    (∀ x, ∃ y, R x y) → ∃ f : α → β, ∀ x, R x (f x) :=
  fun h => ⟨fun x => ε (fun y => R x y),
    fun x => match h x with | ⟨y, hy⟩ => hε (fun y => R x y) y hy⟩

end AC.Ch43
