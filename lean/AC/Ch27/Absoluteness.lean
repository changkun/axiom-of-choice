import AC.Ch15.Absoluteness

/-!
# 有界公式的绝对性（引理 27.2）

引理 27.2 重述引理 15.2。包含映射 `AC.Ch15.inclusion`、`AC.Ch15.isInitial_inclusion` 和引理 15.2 的证明
`AC.Ch15.bounded_absolute` 在第 15 章的文件 `AC.Ch15.Absoluteness` 中，这里的 `bounded_absolute` 引用它。
集合论语言的结构写成 Foundation 的 `SetStructure V`，`N : Set V` 上的子结构是 Foundation 的 `submodel N`，
有界公式是 Foundation 的 `ℬ[∈, ℒₛₑₜ].Closure φ`（定义 15.5）。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace AC.Ch27

variable {V : Type*} [SetStructure V]

/-- 引理 27.2（即引理 15.2）：设 `N ⊆ V`，`N` 中元素在 `V` 中的元素都属于 `N`。则对每个有界公式 `φ` 和
`N` 中的赋值，`φ` 在子结构 `N` 中成立当且仅当它在 `V` 中成立。引用第 15 章的 `AC.Ch15.bounded_absolute`。 -/
theorem bounded_absolute {ξ : Type*} (N : Set V) (hN : ∀ b ∈ N, ∀ a, a ∈ b → a ∈ N) {n : ℕ}
    {φ : SetTheorySemiformula ξ n} (hφ : ℬ[∈, ℒₛₑₜ].Closure φ) (e : Fin n → N) (ε : ξ → N) :
    Semiformula.Eval e ε φ ↔ Semiformula.Eval (Subtype.val ∘ e) (Subtype.val ∘ ε) φ :=
  AC.Ch15.bounded_absolute N hN hφ e ε

end AC.Ch27
