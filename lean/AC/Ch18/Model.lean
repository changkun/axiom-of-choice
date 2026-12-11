import AC.Ch18.Forcing
import Foundation.FirstOrder.SetTheory.Universe
import Foundation.FirstOrder.SetTheory.LoewenheimSkolem

/-!
# `ZFSet` 中的可数传递模型

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

本章的十四个只有陈述的定义以"`M` 是 ZF 或 ZFC 的可数传递模型"为假设。`exists_countableTransitiveModel_zfc`
证明 `ZFSet` 中有这样的 `M`，满足 `𝗭𝗙𝗖` 的全部公理。证明照 15.6 节的后两步：

* Foundation 在 Lean 中造出满足 `𝗭𝗙𝗖` 的结构 `Universe`（`Universe.models_zfc`），它的属于关系是良基的
  （`Universe.wellFounded`）。
* 它的 Skolem 闭包 `Collapse Universe`（Foundation 的 `LoewenheimSkolem`）可数，属于关系是限制，与
  `Universe` 满足同样的句子（`Hull.elementaryEquiv`），所以也满足 `𝗭𝗙𝗖`，外延公理在其中成立。
* 第 15 章的 Mostowski 坍塌 `Ch15.mostowski_collapse` 把它变成 `ZFSet` 中的可数传递集 `N`；`(N, ∈)` 与闭包
  同构，由 Foundation 的 `ElementaryEquiv.of_equiv`，`N` 也满足 `𝗭𝗙𝗖`。

这是关于 Lean 中的模型 `ZFSet` 的事实：Lean 的类型分层使 `Universe` 能在高一层的类型中造出并验证满足
ZFC。如果 ZFC 相容，它不是 ZFC 的定理，否则 ZFC 证明 Con(ZFC)；15.6 节说明，ZF 加上 Con(ZF) 只要相容，
就不能证明这样的模型存在。
-/

namespace AC.Ch18

universe u

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 定理 18.1 等各行的假设：`ZFSet` 中有 ZFC 的可数传递模型 `M`，即 `(M, ∈)` 满足 `𝗭𝗙𝗖` 的全部公理。 -/
theorem exists_countableTransitiveModel_zfc :
    ∃ M : ZFSet.{u}, Ch15.IsCountableTransitiveModel 𝗭𝗙𝗖 M := by
  -- `Universe` 的可数 Skolem 闭包满足 `𝗭𝗙𝗖`。
  let α := ↥(Collapse Universe.{u})
  have hmodels : (Collapse Universe.{u})↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 :=
    Tarski.Structure.ElementaryEquiv.modelsTheory.2 Universe.models_zfc
  have : Small.{u} α := Countable.toSmall α
  -- 闭包上的属于关系是 `Universe` 的属于关系的限制，良基；外延公理在闭包中成立。
  let r : α → α → Prop := fun a b => a ∈ b
  have hwf : WellFounded r := InvImage.wf Subtype.val Universe.wellFounded
  have hmin : ∀ S : Set α, S.Nonempty → ∃ m ∈ S, ∀ b ∈ S, ¬r b m :=
    fun S hS => hwf.has_min S hS
  have hext : ∀ a b : α, (∀ c, r c a ↔ r c b) → a = b := by
    have := hmodels
    intro a b h
    exact mem_ext fun c => h c
  -- Mostowski 坍塌（定理 15.6）给出传递集 `N` 和保持属于关系的双射 `π`。
  obtain ⟨⟨⟨N, π⟩, hcol, -⟩, -⟩ := Ch15.mostowski_collapse r hmin hext
  obtain ⟨hN, hmem, hinj, hsurj, hrel⟩ := hcol
  let e : α ≃ (N : Set ZFSet.{u}) :=
    Equiv.ofBijective (fun a => ⟨π a, hmem a⟩)
      ⟨fun a b h => hinj (congrArg Subtype.val h), fun y => by
        obtain ⟨a, ha⟩ := hsurj y.1 y.2
        exact ⟨a, Subtype.ext ha⟩⟩
  have hne : Nonempty (N : Set ZFSet.{u}) := ⟨e (Classical.arbitrary α)⟩
  -- 同构的结构满足同样的句子。
  have hequiv : α ≡ₑ[ℒₛₑₜ] (N : Set ZFSet.{u}) := by
    refine Tarski.Structure.ElementaryEquiv.of_equiv e (fun R v₁ v₂ hv => ?_) fun f => Empty.elim f
    cases R with
    | eq =>
      change v₁ 0 = v₁ 1 ↔ v₂ 0 = v₂ 1
      rw [← hv 0, ← hv 1]
      exact e.injective.eq_iff.symm
    | mem =>
      change r (v₁ 0) (v₁ 1) ↔ (v₂ 0).1 ∈ (v₂ 1).1
      rw [← hv 0, ← hv 1]
      exact hrel _ _
  refine Exists.intro N (And.intro (And.intro hN (And.intro
    (Exists.intro _ (hmem (Classical.arbitrary α))) ?_)) ?_)
  · intro _
    exact (Tarski.Structure.ElementaryEquiv.modelsTheory (h := hequiv)).1 hmodels
  · -- `N` 是可数集 `α` 在 `π` 下的像。
    refine (Set.countable_range π).mono fun y hy => ?_
    obtain ⟨a, ha⟩ := hsurj y hy
    exact ⟨a, ha⟩

/-- 定理 18.1 等各行的假设：`ZFSet` 中有 ZF 的可数传递模型；ZFC 的可数传递模型就是一个。 -/
theorem exists_countableTransitiveModel_zf :
    ∃ M : ZFSet.{u}, Ch15.IsCountableTransitiveModel 𝗭𝗙 M := by
  obtain ⟨M, hM⟩ := exists_countableTransitiveModel_zfc.{u}
  refine ⟨M, ⟨hM.1.1, hM.1.2.1, ?_⟩, hM.2⟩
  intro _
  exact models_of_subtheory (U := 𝗭𝗙𝗖) hM.1.2.2

end AC.Ch18
