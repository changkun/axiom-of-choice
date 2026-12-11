import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Topology.Order.Category.FrameAdjunction
import AC.Defs

/-!
# 第 33 章的基本定义：点、空间式、正则、乘积框架的性质

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 框架（定义 33.2）是 Mathlib 的 `Order.Frame`，框架同态是 `FrameHom`。locale 之间的映射
  是反方向的框架同态，所以本章的陈述都直接写框架。
* 点（定义 33.4）：Mathlib 的 `Locale.PT L` 是从 `L` 到 `Prop` 的框架同态，`Prop` 是正文的
  `𝟐`。完全素滤子是使 `p a` 成立的元素 `a` 组成的集合。
* locale 紧（定义 33.5）：`IsCompactElement (⊤ : L)`。由 Mathlib 的
  `isCompactElement_iff_exists_le_sSup_of_le_sSup`，它说上确界为 `1` 的子集有一个有限子集，
  上确界也是 `1`。
* `IsSpatial`（定义 33.4）、`WellInside` 和 `IsRegular`（33.4 节）照正文写出。
* `IsFrameCoproduct`（定义 33.5）：乘积框架由它的性质刻画，即正文对 `⟨G ∣ R⟩` 所说的
  "恰有一个框架同态"。
-/

namespace AC.Ch33

universe u v w

open Order

section Frame

variable {L : Type u} [Frame L]

/-- 33.4 节：`b ⋐ a`，即有 `c` 使 `b ∧ c = 0`、`c ∨ a = 1`。 -/
def WellInside (b a : L) : Prop := ∃ c, b ⊓ c = ⊥ ∧ c ⊔ a = ⊤

/-- 33.4 节：框架 `L` 是正则的，即每个元素 `a` 是 `{b : b ⋐ a}` 的上确界。 -/
def IsRegular (L : Type u) [Frame L] : Prop := ∀ a : L, a = sSup {b | WellInside b a}

/-- 定义 33.4：以 `L` 为框架的 locale 是空间式的，即 `a ≰ b` 时有点 `p` 使 `p a` 成立、
`p b` 不成立。 -/
def IsSpatial (L : Type u) [Frame L] : Prop :=
  ∀ a b : L, ¬ a ≤ b → ∃ p : Locale.PT L, p a ∧ ¬ p b

/-- 定理 33.4 的证明：`y ⋐ x` 推出 `y ≤ x`，因为 `y = y ∧ (c ∨ x) = y ∧ x`。 -/
theorem WellInside.le {b a : L} (h : WellInside b a) : b ≤ a := by
  obtain ⟨c, hbc, hca⟩ := h
  calc b = b ⊓ (c ⊔ a) := by rw [hca, inf_top_eq]
    _ = b ⊓ c ⊔ b ⊓ a := inf_sup_left _ _ _
    _ = b ⊓ a := by rw [hbc, bot_sup_eq]
    _ ≤ a := inf_le_right

/-- 定理 33.3 第 2 条和定理 33.4 的证明共用的一步：设以 `L` 为框架的 locale 是紧的，
`y ∧ c₀ = 0`，`c₀ ∨ ⋁T = 1`。则 `y` 不大于 `T` 中有限多个元素的并：由紧性，
`1 = c₀ ∨ t₁ ∨ ⋯ ∨ tₘ`，于是 `y = (y ∧ t₁) ∨ ⋯ ∨ (y ∧ tₘ) ≤ t₁ ∨ ⋯ ∨ tₘ`。 -/
theorem exists_finset_le_of_inf_eq_bot (hc : IsCompactElement (⊤ : L)) {y c₀ : L} {T : Set L}
    (hy : y ⊓ c₀ = ⊥) (hT : c₀ ⊔ sSup T = ⊤) : ∃ F : Finset L, ↑F ⊆ T ∧ y ≤ F.sup id := by
  classical
  obtain ⟨F, hFsub, hFtop⟩ := (isCompactElement_iff_exists_le_sSup_of_le_sSup _).1 hc
    (insert c₀ T) (by rw [sSup_insert, hT])
  refine ⟨F.erase c₀, fun f hf => ?_, ?_⟩
  · have hf' := Finset.mem_erase.1 hf
    exact (Set.mem_insert_iff.1 (hFsub hf'.2)).resolve_left hf'.1
  · have h1 : F.sup id ≤ c₀ ⊔ (F.erase c₀).sup id := Finset.sup_le fun f hf => by
      by_cases hfc : f = c₀
      · subst hfc; exact le_sup_left
      · exact le_sup_of_le_right (Finset.le_sup (f := id) (Finset.mem_erase.2 ⟨hfc, hf⟩))
    calc y = y ⊓ ⊤ := (inf_top_eq y).symm
      _ ≤ y ⊓ (c₀ ⊔ (F.erase c₀).sup id) := inf_le_inf_left _ (hFtop.trans h1)
      _ = y ⊓ c₀ ⊔ y ⊓ (F.erase c₀).sup id := inf_sup_left _ _ _
      _ = y ⊓ (F.erase c₀).sup id := by rw [hy, bot_sup_eq]
      _ ≤ _ := inf_le_right

end Frame

/-- 定义 33.5：框架 `P` 连同框架同态 `inj i : L i → P`（正文的 `u ↦ ι_i(u)`）具有乘积框架
的性质：对 `Type z` 中的每个框架 `M` 和每一族框架同态 `g i : L i → M`，恰有一个框架同态
`h : P → M` 使 `h ∘ inj i = g i`。 -/
def IsFrameCoproduct.{z, u', v', w'} {ι : Type u'} (L : ι → Type v') [∀ i, Frame (L i)]
    (P : Type w') [Frame P] (inj : ∀ i, FrameHom (L i) P) : Prop :=
  ∀ (M : Type z) [Frame M] (g : ∀ i, FrameHom (L i) M), ∃! h : FrameHom P M, ∀ i, h.comp (inj i) = g i

end AC.Ch33
