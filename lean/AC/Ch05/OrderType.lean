import Mathlib.SetTheory.ZFC.Ordinal

/-!
# 每个良序集恰与一个序数序同构（定理 5.5）

定理 5.5 把良序集和 von Neumann 序数联系起来，陈述建立在 Mathlib 的 `ZFSet` 上。`ZFSet` 是 Mathlib 在
Lean 中造出的一个 ZFC 的模型，它的元素是集合，`∈` 是属于关系。序数按定义 5.4 写出：`δ.IsTransitive`
说 `δ` 是传递集，`IsWellOrder _ (Subrel (· ∈ ·) (· ∈ δ))` 说属于关系是 `δ` 的元素上的良序。良序集
`(W, ≺)` 是类型 `α` 和其上的良序 `r`。

证明引用 Mathlib：存在的序数是 `(Ordinal.type r).toZFSet`，即序型对应的 von Neumann 序数，序同构由
`Ordinal.enum`（良序集与比它的序型小的序数组成的集合序同构）和 `Ordinal.toZFSet_mem_toZFSet_iff`
给出；唯一性用 `ZFSet.IsOrdinal.toZFSet_rank_eq`（每个 von Neumann 序数是它的秩对应的序数）比较序型。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean 没有
检查选择公理的使用。
-/

namespace AC.Ch05

universe u

open Order ZFSet

/-- 定理 5.5 的证明用到：比 `o` 小的序数按 `<` 排列，与 `o` 对应的 von Neumann 序数按属于关系排列，两者序同构。 -/
private noncomputable def iioIsoToZFSet (o : Ordinal.{u}) :
    ((· < ·) : Set.Iio o → Set.Iio o → Prop) ≃r Subrel (· ∈ ·) (· ∈ o.toZFSet) where
  toFun a := ⟨a.1.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.2 a.2⟩
  invFun x := ⟨x.1.rank, by
    obtain ⟨a, ha, hx⟩ := Ordinal.mem_toZFSet_iff.1 x.2
    rw [← hx, Ordinal.rank_toZFSet]
    exact ha⟩
  left_inv a := Subtype.ext (Ordinal.rank_toZFSet a.1)
  right_inv x := by
    obtain ⟨a, ha, hx⟩ := Ordinal.mem_toZFSet_iff.1 x.2
    apply Subtype.ext
    simp only
    rw [← hx, Ordinal.rank_toZFSet]
  map_rel_iff' {a b} := by
    change a.1.toZFSet ∈ b.1.toZFSet ↔ a.1 < b.1
    exact Ordinal.toZFSet_mem_toZFSet_iff

/-- 定理 5.5：对每个良序集 `(W, ≺)`，恰有一个序数 `δ`（定义 5.4：传递集，属于关系是它上面的良序）使 `(W, ≺) ≅ (δ, ∈)`。这里的集合是 Mathlib 的 ZFC 模型 `ZFSet` 中的集合。 -/
theorem exists_unique_ordinal_iso {α : Type u} (r : α → α → Prop) [IsWellOrder α r] :
    ∃! δ : ZFSet.{u}, (δ.IsTransitive ∧ IsWellOrder _ (Subrel (· ∈ ·) (· ∈ δ))) ∧
      Nonempty (r ≃r Subrel (· ∈ ·) (· ∈ δ)) := by
  refine ⟨(Ordinal.type r).toZFSet, ⟨isOrdinal_iff_isWellOrder.1 (ZFSet.isOrdinal_toZFSet _),
    ⟨(Ordinal.enum r).symm.trans (iioIsoToZFSet _)⟩⟩, ?_⟩
  rintro δ ⟨hδ, ⟨f⟩⟩
  have hδ' : δ.IsOrdinal := isOrdinal_iff_isWellOrder.2 hδ
  -- `δ` 是它的秩对应的 von Neumann 序数，比较两边的序型。
  rw [← hδ'.toZFSet_rank_eq] at f ⊢
  congr 1
  have g := f.trans ((iioIsoToZFSet δ.rank).symm.trans Ordinal.ToType.mk.toRelIsoLT)
  rw [g.ordinalType_congr, Ordinal.type_toType]


end AC.Ch05
