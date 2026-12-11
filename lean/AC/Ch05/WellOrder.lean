import Mathlib.SetTheory.Ordinal.Basic
import AC.Ch06.Lemmas

/-!
# 良序集的基本性质与比较（定理 5.1、5.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean 没有
检查选择公理的使用。书中这两个定理在 ZF 中成立，不需要选择公理。

良序集 `(W, ≺)` 写成类型 `α` 和关系 `r`，`[IsWellOrder α r]` 说 `r` 是 `α` 上的良序。`W` 的子集 `D`
带上限制的顺序写成 `Subrel r (· ∈ D)`，由 `w` 确定的前段 `W_{≺w}` 写成 `Subrel r (r · w)`，序同构写成
`≃r`。

* 定理 5.1 的四条都按正文的论证证明：第 2 条由第 1 条，第 3、4 条由第 2 条。
* 定理 5.2：三条中至少一条成立引用第 6 章的 `AC.Ch06.wellOrder_trichotomy`（它引用 Mathlib 的
  `PrincipalSeg.trichotomy`）；至多一条成立和元素唯一，比较两个良序集的序型 `Ordinal.type` 和
  前段的序型 `Ordinal.typein`。"特别地"一句是第 6 章的 `AC.Ch06.wellOrder_embedding`。
-/

namespace AC.Ch05

universe u v

section wellOrder

variable {α : Type u} (r : α → α → Prop) [IsWellOrder α r]

/-- 定理 5.1 第 1 条（沿良序集的超限归纳）：设 `B ⊆ W`，如果对每个 `w`，`W_{≺w} ⊆ B` 推出 `w ∈ B`，那么 `B = W`。 -/
theorem wellOrder_induction (B : Set α) (h : ∀ w, {v | r v w} ⊆ B → w ∈ B) : B = Set.univ := by
  by_contra hB
  -- 设 `w` 是 `W ∖ B` 的最小元。
  have hne : Bᶜ.Nonempty := Set.nonempty_compl.2 hB
  have hwf : WellFounded r := IsWellOrder.wf
  have hw := hwf.min_mem Bᶜ hne
  refine hw (h _ fun v hv => ?_)
  by_contra hvB
  exact hwf.not_lt_min Bᶜ hvB hv

/-- 定理 5.1 第 2 条：从 `W` 到 `W` 的严格递增函数 `f` 满足 `w ≼ f(w)`。 -/
theorem self_le_of_strictMono (f : α → α) (hf : ∀ v w, r v w → r (f v) (f w)) (w : α) :
    r w (f w) ∨ w = f w := by
  -- 令 `B = {w : w ≼ f(w)}`，用第 1 条。
  have hB := wellOrder_induction r {w | r w (f w) ∨ w = f w} fun w hw => by
    rcases trichotomous_of r w (f w) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · -- `f(w) ≺ w` 时 `f(w) ∈ B`，而 `f(f(w)) ≺ f(w)`，矛盾。
      exfalso
      have h2 := hf _ _ h
      rcases hw h with h3 | h3
      · exact asymm h3 h2
      · rw [← h3] at h2
        exact irrefl_of r _ h2
  have : w ∈ {w | r w (f w) ∨ w = f w} := hB ▸ Set.mem_univ w
  exact this

/-- 定理 5.1 第 3 条：`W` 不与它的任何真前段 `D` 序同构。`D` 是前段，即对 `≺` 向下封闭；`D ≠ W`。 -/
theorem not_iso_initialSeg (D : Set α) (hD : ∀ v d, r v d → d ∈ D → v ∈ D) (hDW : D ≠ Set.univ) :
    IsEmpty (r ≃r Subrel r (· ∈ D)) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨w, hw⟩ := Set.nonempty_compl.2 hDW
  -- 把 `f` 看作从 `W` 到 `W` 的函数，它严格递增，由第 2 条 `w ≼ f(w)`。
  have hmono : ∀ v w, r v w → r (f v).1 (f w).1 := fun v w h => f.map_rel_iff.2 h
  rcases self_le_of_strictMono r (fun x => (f x).1) hmono w with h | h
  · exact hw (hD _ _ h (f w).2)
  · exact hw (h ▸ (f w).2)

/-- 定理 5.1 第 4 条：两个良序集序同构时，它们之间的序同构只有一个。 -/
theorem relIso_unique {β : Type v} (s : β → β → Prop) [IsWellOrder β s] (f g : r ≃r s) :
    f = g := by
  -- `g⁻¹ ∘ f` 和 `f⁻¹ ∘ g` 严格递增，由第 2 条得 `g(w) ≼' f(w)` 和 `f(w) ≼' g(w)`。
  have key : ∀ f g : r ≃r s, ∀ w, s (g w) (f w) ∨ g w = f w := fun f g w => by
    rcases self_le_of_strictMono r (fun x => g.symm (f x))
        (fun v w h => g.symm.map_rel_iff.2 (f.map_rel_iff.2 h)) w with h | h
    · left
      have := g.map_rel_iff.2 h
      rwa [RelIso.apply_symm_apply] at this
    · right
      have := congrArg g h
      rwa [RelIso.apply_symm_apply] at this
  ext w
  rcases key f g w with h | h
  · rcases key g f w with h' | h'
    · exact (asymm h h').elim
    · exact h'
  · exact h.symm

end wellOrder

section compare

variable {α : Type u} {β : Type v} (r : α → α → Prop) (s : β → β → Prop)
  [IsWellOrder α r] [IsWellOrder β s]

/-- 定理 5.2：下面三条恰有一条成立：`W ≅ W'`；有 `w'` 使 `W ≅ W'_{≺' w'}`；有 `w` 使 `W_{≺ w} ≅ W'`。第 2、3 条中的元素是唯一的。 -/
theorem wellOrder_compare :
    ((Nonempty (r ≃r s) ∨ (∃ b, Nonempty (r ≃r Subrel s (s · b))) ∨
        ∃ a, Nonempty (Subrel r (r · a) ≃r s)) ∧
      ¬(Nonempty (r ≃r s) ∧ ∃ b, Nonempty (r ≃r Subrel s (s · b))) ∧
      ¬(Nonempty (r ≃r s) ∧ ∃ a, Nonempty (Subrel r (r · a) ≃r s)) ∧
      ¬((∃ b, Nonempty (r ≃r Subrel s (s · b))) ∧ ∃ a, Nonempty (Subrel r (r · a) ≃r s))) ∧
    (∀ b b', Nonempty (r ≃r Subrel s (s · b)) → Nonempty (r ≃r Subrel s (s · b')) → b = b') ∧
    (∀ a a', Nonempty (Subrel r (r · a) ≃r s) → Nonempty (Subrel r (r · a') ≃r s) → a = a') := by
  -- 三种情形分别给出两个序型之间的 `=`、`<`、`>`，比较两边的序型。
  have hA : ∀ f : r ≃r s, Ordinal.lift.{v} (Ordinal.type r) = Ordinal.lift.{u} (Ordinal.type s) :=
    fun f => f.ordinal_lift_type_eq
  have hB : ∀ b, ∀ f : r ≃r Subrel s (s · b),
      Ordinal.lift.{v} (Ordinal.type r) = Ordinal.lift.{u} (Ordinal.typein s b) :=
    fun b f => f.ordinal_lift_type_eq
  have hC : ∀ a, ∀ f : Subrel r (r · a) ≃r s,
      Ordinal.lift.{v} (Ordinal.typein r a) = Ordinal.lift.{u} (Ordinal.type s) :=
    fun a f => f.ordinal_lift_type_eq
  have ltB : ∀ b, Ordinal.lift.{u} (Ordinal.typein s b) < Ordinal.lift.{u} (Ordinal.type s) :=
    fun b => Ordinal.lift_lt.2 (Ordinal.typein_lt_type s b)
  have ltC : ∀ a, Ordinal.lift.{v} (Ordinal.typein r a) < Ordinal.lift.{v} (Ordinal.type r) :=
    fun a => Ordinal.lift_lt.2 (Ordinal.typein_lt_type r a)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rcases AC.Ch06.wellOrder_trichotomy r s with h | ⟨⟨f⟩⟩ | ⟨⟨g⟩⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨f.top, ⟨f.subrelIso.symm⟩⟩)
    · exact Or.inr (Or.inr ⟨g.top, ⟨g.subrelIso⟩⟩)
  · rintro ⟨⟨f⟩, b, ⟨g⟩⟩
    have := (hA f).symm.trans (hB b g)
    exact (ltB b).ne this.symm
  · rintro ⟨⟨f⟩, a, ⟨g⟩⟩
    have := (hC a g).trans (hA f).symm
    exact (ltC a).ne this
  · rintro ⟨⟨b, ⟨f⟩⟩, a, ⟨g⟩⟩
    have h1 := (hB b f) ▸ ltB b
    have h2 := (hC a g) ▸ ltC a
    exact lt_asymm h1 h2
  · rintro b b' ⟨f⟩ ⟨g⟩
    have := (hB b f).symm.trans (hB b' g)
    exact (Ordinal.typein_inj s).1 (Ordinal.lift_inj.1 this)
  · rintro a a' ⟨f⟩ ⟨g⟩
    have := (hC a f).trans (hC a' g).symm
    exact (Ordinal.typein_inj r).1 (Ordinal.lift_inj.1 this)

end compare

end AC.Ch05
