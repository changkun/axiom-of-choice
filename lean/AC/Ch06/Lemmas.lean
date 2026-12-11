import Mathlib.Order.InitialSeg
import Mathlib.SetTheory.Ordinal.Basic
import AC.Defs

/-!
# 第 6 章的三个引理

* 引理 6.1：沿良基关系的超限递归，函数存在并且唯一。
* 引理 6.2：两个良序集或者序同构，或者一个与另一个的真前段序同构；
  特别地，有一个能单射进另一个。
* 引理 6.3（Hartogs）：对每个集合 `α`，有一个序数不能单射进 `α`。

引理 6.1 的存在性由 Lean 核心的 `WellFounded.fix` 给出，唯一性沿正文的论证证明。
引理 6.2 和 6.3 引用 Mathlib 中已有的定理。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。书中这三个引理在 ZF 中成立，不需要选择公理。
-/

namespace AC.Ch06

universe u v

/-- 引理 6.1：沿良基关系 `r` 的超限递归，恰有一个 `g` 对每个 `x` 满足 `g x = F x (g 在 x 的前驱上的限制)`。 -/
theorem transfinite_recursion {α : Type u} {C : α → Sort v} {r : α → α → Prop}
    (hwf : WellFounded r) (F : ∀ x, (∀ y, r y x → C y) → C x) :
    ∃! g : ∀ x, C x, ∀ x, g x = F x (fun y _ => g y) := by
  refine ⟨hwf.fix F, hwf.fix_eq F, fun g hg => funext fun x => ?_⟩
  -- 唯一性：对 `x` 作良基归纳，两个函数在 `x` 的前驱上相同，由等式在 `x` 处也相同。
  induction x using hwf.induction with
  | _ x IH =>
    rw [hg x, hwf.fix_eq F x]
    exact congrArg (F x) (funext fun y => funext fun hy => IH y hy)

/-- 引理 6.2：两个良序集 `(α, r)` 与 `(β, s)` 序同构，或者 `α` 与 `β` 的一个真前段序同构，或者 `β` 与 `α` 的一个真前段序同构。 -/
theorem wellOrder_trichotomy {α : Type u} {β : Type v} (r : α → α → Prop) (s : β → β → Prop)
    [IsWellOrder α r] [IsWellOrder β s] :
    Nonempty (RelIso r s) ∨ Nonempty (PrincipalSeg r s) ∨ Nonempty (PrincipalSeg s r) :=
  match PrincipalSeg.trichotomy r s with
  | .inl f => Or.inr (Or.inl ⟨f⟩)
  | .inr (.inl f) => Or.inl ⟨f⟩
  | .inr (.inr g) => Or.inr (Or.inr ⟨g⟩)

/-- 引理 6.2（特别地）：两个良序集之间，存在从 `α` 到 `β` 的单射，或者存在从 `β` 到 `α` 的单射。 -/
theorem wellOrder_embedding {α : Type u} {β : Type v} (r : α → α → Prop) (s : β → β → Prop)
    [IsWellOrder α r] [IsWellOrder β s] : Nonempty (α ↪ β) ∨ Nonempty (β ↪ α) := by
  rcases wellOrder_trichotomy r s with h | h | h
  · obtain ⟨f⟩ := h
    exact Or.inl ⟨f.toEquiv.toEmbedding⟩
  · obtain ⟨f⟩ := h
    exact Or.inl ⟨f.toRelEmbedding.toEmbedding⟩
  · obtain ⟨g⟩ := h
    exact Or.inr ⟨g.toRelEmbedding.toEmbedding⟩

/-- 引理 6.3：对每个集合 `α`，存在一个序数 `o`，不存在从它（比 `o` 小的序数组成的集合 `Set.Iio o`）到 `α` 的单射。 -/
theorem hartogs (α : Type u) : ∃ o : Ordinal.{u}, IsEmpty (Set.Iio o ↪ α) := by
  refine ⟨(Order.succ (Cardinal.mk α)).ord, ⟨fun f => ?_⟩⟩
  -- `Set.Iio o` 的大小是 `#α` 的后继基数，它不能单射进 `α`。
  have h := Cardinal.lift_mk_le'.2 ⟨f⟩
  rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord, Cardinal.lift_lift, Cardinal.lift_le] at h
  exact (Order.lt_succ (Cardinal.mk α)).not_ge h

/-- 引理 6.3 的另一种写法，供第 6 章的证明使用：序数 `o` 的元素换成 Mathlib 中与它序同构、与 `α` 同在一个宇宙的类型 `o.ToType`。 -/
theorem hartogs_toType (α : Type u) : ∃ o : Ordinal.{u}, IsEmpty (o.ToType ↪ α) := by
  obtain ⟨o, ho⟩ := hartogs α
  exact ⟨o, ⟨fun f => ho.false (Ordinal.ToType.mk.toEquiv.toEmbedding.trans f)⟩⟩

end AC.Ch06
