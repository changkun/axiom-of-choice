/-!
# 严格检查库：基本定义

本库不依赖任何外部库，也不使用 Lean 内置的选择公理。
排中律在需要它的定理中写成假设 `em : ∀ p : Prop, p ∨ ¬p`，不设为全局公理。

不使用内置的选择公理时，由 `∀ a, ∃! b, F a b` 得不到一个函数项
`α → β`，因为 `Exists` 只能消去到 `Prop` 中。所以本库中"存在一个函数"一律写成
"存在一个函数图像"：一个二元谓词 `F`，对每个 `a` 恰有一个 `b` 使 `F a b` 成立。
-/

namespace ACStrict

universe u

/-- 二元谓词 `F` 是一个函数的图像：对每个 `a` 恰有一个 `b` 使 `F a b` 成立。 -/
def IsGraph {α β : Type u} (F : α → β → Prop) : Prop :=
  ∀ a, ∃ b, F a b ∧ ∀ b', F a b' → b' = b

/-- `F` 是集合族 `S` 的选择函数（以图像给出）：`F` 是函数图像，并且 `F i x` 推出 `x ∈ S i`。
这是第 1 章中选择函数的定义。 -/
def IsChoice {I α : Type u} (S : I → α → Prop) (F : I → α → Prop) : Prop :=
  IsGraph F ∧ ∀ i x, F i x → S i x

/-- 选择公理（第 1 章）：每一族非空集合 `S i` 都有选择函数。
集合 `S i` 写成谓词 `S i : α → Prop`，选择函数写成图像。 -/
def AxiomOfChoice : Prop :=
  ∀ (I α : Type u) (S : I → α → Prop), (∀ i, ∃ x, S i x) → ∃ F, IsChoice S F

end ACStrict
