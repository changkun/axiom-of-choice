import Mathlib.SetTheory.ZFC.Ordinal
import Foundation.FirstOrder.SetTheory.ZF.ZF

/-!
# Mostowski 坍塌与可数传递模型（定理 15.6，定义 15.3、15.8）

与第 5 章、第 23 章、第 37 章一样，这里的集合是 Mathlib 的 `ZFSet`，说的是 Lean 中造出的这一个
集合论模型。定理 15.6 中的集合 `M` 写成类型 `α`，`[Small.{u} α]` 说 `α` 与 `Type u` 中的某个类型等势，
这是以 `α` 的元素为指标在 `ZFSet.{u}` 中取集合（Mathlib 的 `ZFSet.range`）所需的条件；`E` 是 `α` 上的关系 `r`，`a_E` 是 `{c | r c a}`。良基关系照定义 5.6
写成"每个非空子集有 `r` 极小元"，与第 5 章定理 5.9 相同；由 Mathlib 的 `WellFounded.wellFounded_iff_has_min`，
它就是 Lean 的 `WellFounded r`，递归和归纳用后者。坍塌得到的 `N` 是 `ZFSet.{u}`
的元素，`π` 是从 `α` 到 `ZFSet.{u}` 的函数。
`IsCollapse r N π` 说 `N` 是传递集，`π` 是从 `α` 到 `N` 的双射，并且 `r a b` 当且仅当 `π a ∈ π b`。

证明照正文的证明思路：沿良基关系 `r` 用 Lean 的良基递归 `WellFounded.fix` 定义
`π(a) = {π(b) : r b a}`（Mathlib 的 `ZFSet.range`），单射性、`r` 与 `∈` 的对应和唯一性都沿 `r` 归纳。

定义 15.3 和 15.8 写成 `IsTransitiveModel` 和 `IsCountableTransitiveModel`：`M` 是非空的传递集，
`M` 的元素组成的结构 `(M, ∈)`（Foundation 的写法 `(M : Set ZFSet)↓[ℒₛₑₜ]`，第 23 章、第 37 章同样）
是理论 `T` 的模型；后者还要求 `M` 可数。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch15

universe u

/-! ### 定理 15.6 -/

section Collapse

variable {α : Type*} (r : α → α → Prop)

/-- 定理 15.6：`N` 是传递集，`π` 是从 `α` 到 `N` 的双射，并且对 `α` 中的任意 `a`、`b`，`r a b` 当且仅当
`π a ∈ π b`。 -/
def IsCollapse (N : ZFSet.{u}) (π : α → ZFSet.{u}) : Prop :=
  N.IsTransitive ∧ (∀ a, π a ∈ N) ∧ Function.Injective π ∧ (∀ y ∈ N, ∃ a, π a = y) ∧
    ∀ a b, r a b ↔ π a ∈ π b

/-- 定理 15.6 的证明所用：沿良基关系 `r` 递归定义的 `π(a) = {π(b) : r b a}`。 -/
noncomputable def collapse [Small.{u} α] (hwf : WellFounded r) : α → ZFSet.{u} :=
  hwf.fix fun a IH => ZFSet.range fun b : {b // r b a} => IH b.1 b.2

/-- 定理 15.6 的证明所用：`π(a)` 的元素恰好是 `π(b)`，`r b a`。 -/
lemma mem_collapse [Small.{u} α] (hwf : WellFounded r) (a : α) (z : ZFSet.{u}) :
    z ∈ collapse r hwf a ↔ ∃ b, r b a ∧ collapse r hwf b = z := by
  rw [collapse, hwf.fix_eq, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨b, hb⟩, rfl⟩
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, hb⟩, rfl⟩

/-- 定理 15.6 的证明所用：`π` 是单射。沿 `r` 归纳：`π(a) = π(b)` 时 `a` 与 `b` 的 `r` 前驱相同，
由外延性 `a = b`。 -/
lemma collapse_injective [Small.{u} α] (hwf : WellFounded r)
    (hext : ∀ a b, (∀ c, r c a ↔ r c b) → a = b) : Function.Injective (collapse r hwf) := by
  intro a
  induction a using hwf.induction with
  | _ a ih =>
    intro b hab
    apply hext
    intro c
    constructor
    · intro hc
      have : collapse r hwf c ∈ collapse r hwf b := hab ▸ (mem_collapse r hwf a _).2 ⟨c, hc, rfl⟩
      obtain ⟨d, hd, hcd⟩ := (mem_collapse r hwf b _).1 this
      rwa [ih c hc hcd.symm]
    · intro hc
      have : collapse r hwf c ∈ collapse r hwf a := hab ▸ (mem_collapse r hwf b _).2 ⟨c, hc, rfl⟩
      obtain ⟨d, hd, hcd⟩ := (mem_collapse r hwf a _).1 this
      rwa [← ih d hd hcd]

/-- 定理 15.6 的唯一性所用：满足 `IsCollapse` 的 `π` 都满足 `π(a) = {π(b) : r b a}`。 -/
lemma mem_of_isCollapse {N : ZFSet.{u}} {π : α → ZFSet.{u}} (h : IsCollapse r N π) (a : α)
    (z : ZFSet.{u}) : z ∈ π a ↔ ∃ b, r b a ∧ π b = z := by
  obtain ⟨hN, hmem, -, hsurj, hrel⟩ := h
  constructor
  · intro hz
    obtain ⟨b, rfl⟩ := hsurj z (hN.mem_trans hz (hmem a))
    exact ⟨b, (hrel b a).2 hz, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact (hrel b a).1 hb

/-- 定理 15.6（Mostowski 坍塌）：设 `r` 是 `α` 上的良基关系（定义 5.6：每个非空子集有 `r` 极小元），并且
`r` 前驱相同的元素相等。则恰有一对传递集 `N` 和双射 `π : α → N`，使 `r a b` 当且仅当 `π a ∈ π b`；
并且对每个这样的 `π` 和每个 `a`，`π(a) = {π(b) : r b a}`。 -/
theorem mostowski_collapse [Small.{u} α] (hmin : ∀ S : Set α, S.Nonempty → ∃ m ∈ S, ∀ b ∈ S, ¬r b m)
    (hext : ∀ a b, (∀ c, r c a ↔ r c b) → a = b) :
    (∃! p : ZFSet.{u} × (α → ZFSet.{u}), IsCollapse r p.1 p.2) ∧
      ∀ (N : ZFSet.{u}) (π : α → ZFSet.{u}), IsCollapse r N π →
        ∀ a z, z ∈ π a ↔ ∃ b, r b a ∧ π b = z := by
  -- 定义 5.6 的写法就是 Lean 的 `WellFounded r`（Mathlib 的 `WellFounded.wellFounded_iff_has_min`）。
  have hwf : WellFounded r := WellFounded.wellFounded_iff_has_min.2 hmin
  set π := collapse r hwf with hπ
  have hinj : Function.Injective π := collapse_injective r hwf hext
  have hrel : ∀ a b, r a b ↔ π a ∈ π b := by
    intro a b
    rw [mem_collapse]
    constructor
    · intro h
      exact ⟨a, h, rfl⟩
    · rintro ⟨c, hc, hca⟩
      rwa [← hinj hca]
  have hcol : IsCollapse r (ZFSet.range π) π := by
    refine ⟨?_, fun a => ZFSet.mem_range_self a, hinj, fun y hy => ZFSet.mem_range.1 hy, hrel⟩
    rw [ZFSet.isTransitive_iff_mem_trans]
    intro z y hz hy
    obtain ⟨a, rfl⟩ := ZFSet.mem_range.1 hy
    obtain ⟨b, -, rfl⟩ := (mem_collapse r hwf a z).1 hz
    exact ZFSet.mem_range_self b
  refine ⟨⟨(ZFSet.range π, π), hcol, ?_⟩, fun N π' h => mem_of_isCollapse r h⟩
  rintro ⟨N', π'⟩ h'
  -- 沿 `r` 归纳，`π' a = π a`。
  have hπ' : π' = π := by
    funext a
    induction a using hwf.induction with
    | _ a ih =>
      ext z
      rw [mem_of_isCollapse r h' a z, mem_of_isCollapse r hcol a z]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨b, hb, (ih b hb).symm⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨b, hb, ih b hb⟩
  have hN' : N' = ZFSet.range π := by
    ext y
    rw [ZFSet.mem_range]
    constructor
    · intro hy
      obtain ⟨a, rfl⟩ := h'.2.2.2.1 y hy
      exact ⟨a, by rw [hπ']⟩
    · rintro ⟨a, rfl⟩
      have := h'.2.1 a
      rwa [hπ'] at this
  simp only [Prod.mk.injEq]
  exact ⟨hN', hπ'⟩

end Collapse

/-! ### 定义 15.3 和 15.8 -/

section Models

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 定义 15.3：`M` 是理论 `T` 的传递模型：`M` 是非空的传递集，`(M, ∈)` 是 `T` 的模型。`M` 非空是
Foundation 谈论模型的前提，写成方括号中的条件。 -/
def IsTransitiveModel (T : SetTheory) (M : ZFSet.{u}) : Prop :=
  M.IsTransitive ∧ (∃ x, x ∈ M) ∧ ∀ [Nonempty (M : Set ZFSet.{u})], (M : Set ZFSet.{u})↓[ℒₛₑₜ] ⊧* T

/-- 定义 15.8：`M` 是理论 `T` 的可数传递模型：`M` 是 `T` 的传递模型，并且 `M` 可数。 -/
def IsCountableTransitiveModel (T : SetTheory) (M : ZFSet.{u}) : Prop :=
  IsTransitiveModel T M ∧ (M : Set ZFSet.{u}).Countable

end Models

end AC.Ch15
