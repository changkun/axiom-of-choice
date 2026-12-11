import Foundation.FirstOrder.SetTheory.ZF.ZF
import Foundation.FirstOrder.Tarski.HierarchicalDefinability.Absoluteness

/-!
# 有界公式的绝对性（引理 15.2）

集合论语言的结构写成 Foundation 的 `SetStructure V`：类型 `V` 上给定一个二元关系 `∈`，等号解释为相等，
这就是正文的结构 `(M, E)`。`N : Set V` 上的子结构是 Foundation 的 `submodel N`：属于关系限制在 `N` 上。
有界公式（定义 15.5）是 Foundation 的 `ℬ[∈, ℒₛₑₜ].Closure φ`：由原子公式和它们的否定出发，用 `∧`、`∨`
和形如 `∀ x ∈ t`、`∃ x ∈ t`（`t` 不含 `x`）的量词构造出的公式。Foundation 的公式把否定推到原子公式上，
`¬`、`→` 和 `↔` 都由这些构造写出，所以这与定义 15.5 相同。

证明引用 Foundation 的 `Bounding.bounded_absolute`：对把每个被界住的元素都留在像中的嵌入，有界公式在
两边同真同假。第 27 章的引理 27.2 重述这个引理，`AC.Ch27.bounded_absolute` 引用这里的证明。
`closure_ballMem`、`closure_bexsMem` 是 simp 引理：形如 `∀ x ∈ t`、`∃ x ∈ t` 的公式是有界公式，当且仅当
被界住的部分是，第 15 章和第 27 章证明公式有界时都用它们。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace AC.Ch15

variable {V : Type*} [SetStructure V]

/-- 引理 15.1、15.2 所用：子结构 `N` 到 `V` 的包含映射保持并且反映等号和属于关系，是嵌入。 -/
def inclusion (N : Set V) : N ↪ₛ[ℒₛₑₜ] V where
  toFun := Subtype.val
  func' := fun f => Empty.elim f
  rel' := by
    intro k r v h
    rcases Language.Set.rel_eq_eq_or_mem r with ⟨rfl, (rfl | rfl)⟩
    · simp only [Function.comp_def]; simp at h ⊢; exact congrArg Subtype.val h
    · simp only [Function.comp_def]; simp at h ⊢; exact h
  rel_inv' := by
    intro k r v h
    rcases Language.Set.rel_eq_eq_or_mem r with ⟨rfl, (rfl | rfl)⟩
    · simp only [Function.comp_def] at h; simp at h ⊢; exact Subtype.ext h
    · simp only [Function.comp_def] at h; simp at h ⊢; exact h
  toFun_inj := Subtype.val_injective

/-- 引理 15.1、15.2 所用：包含映射把 `x` 送到它自己。 -/
@[simp] lemma inclusion_apply (N : Set V) (x : N) : inclusion N x = x.val := rfl

/-- 引理 15.1、15.2 所用：包含映射作为函数就是 `Subtype.val`。 -/
@[simp] lemma coe_inclusion (N : Set V) : ⇑(inclusion N) = Subtype.val := rfl

/-- 引理 15.2 所用：如果 `N` 中元素的 `∈` 元素都在 `N` 中，包含映射满足 Foundation 的 `IsInitial`
的两个条件：它保持属于关系，并且 `V` 中属于 `N` 的元素的元素都在像中。 -/
theorem isInitial_inclusion (N : Set V) (hN : ∀ b ∈ N, ∀ a, a ∈ b → a ∈ N) :
    ℬ[∈, ℒₛₑₜ].IsInitial (inclusion N) where
  operator_iff := by
    intro R hR a b
    simp [Bounding.mem] at hR
    subst hR
    simp
    exact Iff.rfl
  initial := by
    intro R hR a b h
    simp [Bounding.mem] at hR
    subst hR
    simp at h
    exact ⟨⟨b, hN a a.2 b h⟩, rfl⟩

/-- 定义 15.5 所用：`∀ x ∈ t, φ` 是有界公式当且仅当 `φ` 是。 -/
@[simp] lemma closure_ballMem {ξ : Type*} {n : ℕ} (t : SetTheorySemiterm ξ n)
    (φ : SetTheorySemiformula ξ (n + 1)) :
    ℬ[∈, ℒₛₑₜ].Closure (Semiformula.ballMem t φ) ↔ ℬ[∈, ℒₛₑₜ].Closure φ :=
  Bounding.Closure.ball_iff (by rfl) (by simp)

/-- 定义 15.5 所用：`∃ x ∈ t, φ` 是有界公式当且仅当 `φ` 是。 -/
@[simp] lemma closure_bexsMem {ξ : Type*} {n : ℕ} (t : SetTheorySemiterm ξ n)
    (φ : SetTheorySemiformula ξ (n + 1)) :
    ℬ[∈, ℒₛₑₜ].Closure (Semiformula.bexsMem t φ) ↔ ℬ[∈, ℒₛₑₜ].Closure φ :=
  Bounding.Closure.bexs_iff (by rfl) (by simp)

/-- 引理 15.2：设 `N ⊆ V`，`N` 中元素在 `V` 中的元素都属于 `N`。则对每个有界公式 `φ` 和 `N` 中的
赋值，`φ` 在子结构 `N` 中成立当且仅当它在 `V` 中成立。引用 Foundation 的 `Bounding.bounded_absolute`。 -/
theorem bounded_absolute {ξ : Type*} (N : Set V) (hN : ∀ b ∈ N, ∀ a, a ∈ b → a ∈ N) {n : ℕ}
    {φ : SetTheorySemiformula ξ n} (hφ : ℬ[∈, ℒₛₑₜ].Closure φ) (e : Fin n → N) (ε : ξ → N) :
    Semiformula.Eval e ε φ ↔ Semiformula.Eval (Subtype.val ∘ e) (Subtype.val ∘ ε) φ := by
  have := isInitial_inclusion N hN
  simpa using Bounding.bounded_absolute (inclusion N) hφ e ε

end AC.Ch15
