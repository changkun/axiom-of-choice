import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Fin.Basic
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.WellFounded
import AC.Defs
import AC.Ch06.Lemmas

/-!
# 无穷集与自身的乘积等势推出良序定理（定理 6.5 反方向，Tarski 1924）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。定理把"每个无穷集合 `α` 与 `α × α` 之间有双射"
写成显式假设，证明按书中 Tarski 的论证写，并且真正用到这个假设：
良序是从假设给出的双射构造出来的。

设 `α` 是集合。有限集合与某个 `Fin n` 之间有双射，可以良序化，这一步不用选择公理。
下面设 `α` 是无穷集合。由引理 6.3 取一个序数 `o`，它不能单射进 `α`；`β` 是与 `o` 序同构的
良序集 `o.ToType`，`s` 是它的顺序。书中的 `Z = X ∪ ℵ(X)` 在这里写成不交并 `α ⊕ β`。
`α ⊕ β` 是无穷集合，由假设有双射 `e : (α ⊕ β) × (α ⊕ β) ≃ α ⊕ β`。
令 `φ (a, b) = e (inl a, inr b)`，它是单射。Lean 中把 `φ` 写成两个参数的函数 `φ a b`。

* 第一步：对每个 `a`，有 `b` 使 `φ (a, b)` 落在 `β` 中。否则 `b ↦ φ (a, b)` 是从 `β`
  到 `α` 的单射。
* 第二步：取这样的 `b` 中按 `s` 最小的一个，记作 `b a`，令 `φ (a, b a) = inr (j a)`。
* 第三步：`φ` 是单射，所以 `j` 是单射。把 `β` 上的良序沿 `j` 拉回到 `α` 上。
-/

namespace AC.Ch06

universe u

/-- 定理 6.5 反方向（Tarski 1924）：设每个无穷集 `α` 与 `α × α` 之间都有双射，则每个集合上都有良序。 -/
theorem wellOrdering_of_squareEquivSelf : SquareEquivSelf.{u} → WellOrderingTheorem.{u} := by
  intro hsq α
  rcases finite_or_infinite α with hfin | hinf
  · -- 有限情形：沿双射 `α ≃ Fin n` 拉回 `Fin n` 上的 `<`，不用假设。
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    exact ⟨_, (RelEmbedding.preimage e.toEmbedding (· < ·)).isWellOrder⟩
  · -- 无穷情形。由引理 6.3 取序数 `o`，与它序同构的良序集 `(β, s)` 不能单射进 `α`。
    obtain ⟨o, hβ⟩ := hartogs_toType α
    let β := o.ToType
    let s : β → β → Prop := (· < ·)
    have hs : IsWellOrder β s := inferInstance
    have hwf : WellFounded s := hs.wf
    -- `α ⊕ β` 是无穷集合，由假设有双射 `e`。
    obtain ⟨e⟩ := hsq (α ⊕ β) inferInstance
    -- `φ a b = e (inl a, inr b)`，即书中的 `φ (a, b)`。`φ` 是单射，
    -- 下面用到的是：`φ a b = φ a' b'` 推出 `a = a'`。
    let φ : α → β → α ⊕ β := fun a b => e (Sum.inl a, Sum.inr b)
    have hφ : ∀ a a' b b', φ a b = φ a' b' → a = a' := by
      intro a a' b b' h
      have h' := e.injective h
      simp only [Prod.mk.injEq] at h'
      exact Sum.inl_injective h'.1
    -- 第一步：对每个 `a`，有 `b` 使 `φ a b` 落在 `β` 中。
    -- 否则 `b ↦ φ a b` 全落在 `α` 中，给出单射 `β ↪ α`，与引理 6.3 矛盾。
    have step1 : ∀ a, ∃ b, (φ a b).isRight := by
      intro a
      by_contra hne
      have hleft : ∀ b, (φ a b).isLeft := fun b => Sum.not_isRight.1 (fun h => hne ⟨b, h⟩)
      let g : β → α := fun b => (φ a b).getLeft (hleft b)
      have hg : Function.Injective g := by
        intro b b' h
        have h' : φ a b = φ a b' := by
          rw [← Sum.inl_getLeft (φ a b) (hleft b), ← Sum.inl_getLeft (φ a b') (hleft b')]
          exact congrArg Sum.inl h
        have h'' := e.injective h'
        simp only [Prod.mk.injEq] at h''
        exact Sum.inr_injective h''.2
      exact hβ.false ⟨g, hg⟩
    -- 第二步：`b a` 是满足 `φ a b ∈ β` 的 `b` 中按 `s` 最小的一个，`j a` 是 `φ a (b a)`
    -- 在 `β` 中的值。Mathlib 的 `WellFounded.min` 用 `Classical.choose` 取出最小元。
    -- 最小元由 `a` 唯一确定，在 ZF 中由分离公理按规则给出，不需要选择。
    let B : α → Set β := fun a => {b | (φ a b).isRight}
    let b : α → β := fun a => hwf.min (B a) (step1 a)
    have hb : ∀ a, (φ a (b a)).isRight := fun a => hwf.min_mem (B a) (step1 a)
    let j : α → β := fun a => (φ a (b a)).getRight (hb a)
    -- 第三步：`j` 是单射，因为 `φ` 是单射。
    have hj : Function.Injective j := by
      intro a a' h
      have h' : φ a (b a) = φ a' (b a') := by
        rw [← Sum.inr_getRight (φ a (b a)) (hb a), ← Sum.inr_getRight (φ a' (b a')) (hb a')]
        exact congrArg Sum.inr h
      exact hφ a a' (b a) (b a') h'
    -- 把 `β` 上的良序沿 `j` 拉回到 `α` 上。
    exact ⟨_, @RelEmbedding.isWellOrder _ _ _ _ (RelEmbedding.preimage ⟨j, hj⟩ s) hs⟩

end AC.Ch06
