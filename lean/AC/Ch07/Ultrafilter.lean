import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import AC.Defs
import AC.Ch06.WellOrdering
import AC.Ch06.Zorn
import AC.Ch07.Principles

/-!
# 选择公理、布尔素理想定理与超滤子引理（定理 7.8、7.9）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。两个定理都把所用的原理写成显式假设，
证明按正文的论证写，最后由 `IsUltrafilterSets.toUltrafilter` 得到 Mathlib 的超滤子。

* 定理 7.8：由选择公理和定理 6.1、6.2 得到 Zorn 引理，用于包含 `F` 的滤子组成的集合 `Q`，
  滤子按定义 7.3 写成子集组成的集合，按包含关系排序。极大元是超滤子。
* 定理 7.9：商集 `𝒫(X)/~` 写成 Mathlib 的 `F.Germ Prop`：`X` 的子集是 `X → Prop`，
  两个子集在 `F` 的几乎每一点相同，即对称差的补集属于 `F`，它们就在同一类中。
  这个商集已经是有界分配格，每个元素 `[A]` 有补元 `[X \ A]`，所以是布尔代数。
-/

namespace AC.Ch07

universe u

open Filter

/-- 定理 7.8 和 7.9 的证明用到：Mathlib 的滤子 `F` 在 `F.NeBot` 时是定义 7.3 的滤子。 -/
theorem isFilterSets_of_neBot {α : Type u} (F : Filter α) (hF : F.NeBot) :
    IsFilterSets F.sets :=
  ⟨univ_mem, fun h => hF.ne (empty_mem_iff_bot.1 h), fun _ hA _ hB => inter_mem hA hB,
    fun _ hA _ hAB => mem_of_superset hA hAB⟩

/-- 定理 7.8：在 ZF 中，选择公理推出超滤子引理。 -/
theorem ultrafilter_of_ac : AxiomOfChoice.{u} → UltrafilterLemma.{u} := by
  intro hAC α F hF
  -- 由选择公理和 Zorn 引理（定理 6.1、6.2）。选择公理只用在这一步。
  have hZ : ZornLemma.{u} := Ch06.zorn_of_wellOrdering (Ch06.wellOrdering_of_ac hAC)
  -- `Q`：`α` 上全体包含 `F` 的滤子，按包含关系排序。
  let Q := {𝓖 : Set (Set α) // IsFilterSets 𝓖 ∧ F.sets ⊆ 𝓖}
  have hFQ : IsFilterSets F.sets := isFilterSets_of_neBot F hF
  -- 每条链都有上界：空链以 `F` 为上界，非空链的并是滤子。
  have hchain : ∀ c : Set Q, IsChain (· ≤ ·) c → BddAbove c := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | ⟨G₀, hG₀⟩
    · exact ⟨⟨F.sets, hFQ, subset_rfl⟩, fun _ h => h.elim⟩
    have hfil : IsFilterSets (⋃ G ∈ c, G.1) := by
      simp only [IsFilterSets, Set.mem_iUnion]
      refine ⟨⟨G₀, hG₀, G₀.2.1.1⟩, ?_, ?_, ?_⟩
      · rintro ⟨G, -, hG⟩
        exact G.2.1.2.1 hG
      · -- 两个成员分别属于 `𝓖₁ ⊆ 𝓖₂`，它们的交集属于 `𝓖₂`。
        rintro A ⟨G₁, hG₁, hA⟩ B ⟨G₂, hG₂, hB⟩
        rcases hc.total hG₁ hG₂ with h | h
        · exact ⟨G₂, hG₂, G₂.2.1.2.2.1 A (h hA) B hB⟩
        · exact ⟨G₁, hG₁, G₁.2.1.2.2.1 A hA B (h hB)⟩
      · rintro A ⟨G, hG, hA⟩ B hAB
        exact ⟨G, hG, G.2.1.2.2.2 A hA B hAB⟩
    refine ⟨⟨⋃ G ∈ c, G.1, hfil, G₀.2.2.trans (Set.subset_biUnion_of_mem (u := fun G : Q => G.1) hG₀)⟩,
      fun G hG => Set.subset_biUnion_of_mem (u := fun G : Q => G.1) hG⟩
  -- 由 Zorn 引理，`Q` 有极大元 `𝓤`。
  obtain ⟨m, hm⟩ := hZ Q hchain
  -- `𝓤` 是超滤子：设 `X \ A ∉ 𝓤`，则 `𝓤' = {C | 有 B ∈ 𝓤 使 B ∩ A ⊆ C}` 是包含 `𝓤` 的滤子。
  have hU : IsUltrafilterSets m.1 := by
    refine ⟨m.2.1, fun A => or_iff_not_imp_right.2 fun hAc => ?_⟩
    obtain ⟨huniv, hempty, hinter, hsup⟩ := m.2.1
    -- 每个 `B ∈ 𝓤` 都与 `A` 相交，否则 `B ⊆ X \ A`。
    have hmeet : ∀ B ∈ m.1, (B ∩ A).Nonempty := by
      intro B hB
      by_contra h
      exact hAc (hsup B hB _ fun x hx hxA => h ⟨x, hx, hxA⟩)
    let U' : Set (Set α) := {C | ∃ B ∈ m.1, B ∩ A ⊆ C}
    have hU' : IsFilterSets U' := by
      refine ⟨⟨Set.univ, huniv, Set.subset_univ _⟩, ?_, ?_, ?_⟩
      · rintro ⟨B, hB, hBA⟩
        obtain ⟨x, hx⟩ := hmeet B hB
        exact hBA hx
      · rintro C ⟨B₁, hB₁, h₁⟩ D ⟨B₂, hB₂, h₂⟩
        refine ⟨B₁ ∩ B₂, hinter _ hB₁ _ hB₂, fun x hx => ⟨h₁ ⟨hx.1.1, hx.2⟩, h₂ ⟨hx.1.2, hx.2⟩⟩⟩
      · rintro C ⟨B, hB, h⟩ D hCD
        exact ⟨B, hB, h.trans hCD⟩
    have hle : m ≤ ⟨U', hU', m.2.2.trans fun B hB => ⟨B, hB, Set.inter_subset_left⟩⟩ :=
      fun B hB => ⟨B, hB, Set.inter_subset_left⟩
    -- 由 `𝓤` 极大，`𝓤' = 𝓤`，而 `A ∈ 𝓤'`。
    have heq : U' = m.1 := congrArg Subtype.val (hm _ hle)
    have hA : A ∈ U' := ⟨Set.univ, huniv, Set.inter_subset_right⟩
    rw [heq] at hA
    exact hA
  exact ⟨hU.toUltrafilter, fun A hA => m.2.2 hA⟩

/-- 定理 7.9 的证明：`F.Germ Prop` 中每个元素都有补元，`[A]` 的补元是 `[X \ A]`。 -/
theorem germProp_complementedLattice {α : Type u} (F : Filter α) :
    ComplementedLattice (F.Germ Prop) :=
  ⟨fun a => Germ.inductionOn a fun p => ⟨↑(fun x => ¬ p x), by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [← Germ.const_bot]
      exact Germ.coe_eq.2 (Eventually.of_forall fun x => by simp)
    · rw [← Germ.const_top]
      exact Germ.coe_eq.2 (Eventually.of_forall fun x => by simp [em])⟩⟩

/-- 定理 7.9：在 ZF 中，布尔素理想定理推出超滤子引理。 -/
theorem ultrafilter_of_bpi : BooleanPrimeIdealTheorem.{u} → UltrafilterLemma.{u} := by
  intro hB α F hF
  -- `B = 𝒫(X)/~`，`[A]` 是 `A` 所在的类。
  have := germProp_complementedLattice F
  let _ : BooleanAlgebra (F.Germ Prop) := DistribLattice.booleanAlgebraOfComplemented _
  let cls : Set α → F.Germ Prop := fun A => ↑(fun x => x ∈ A)
  -- 运算由代表元计算：`[A ∩ C] = [A] ∧ [C]`，`[X \ A] = [A]'`，`A ⊆ C` 推出 `[A] ≤ [C]`。
  have hinf : ∀ A C, cls (A ∩ C) = cls A ⊓ cls C := fun _ _ => rfl
  have hcompl : ∀ A, cls Aᶜ = (cls A)ᶜ := by
    intro A
    refine (IsCompl.compl_eq ?_).symm
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [← Germ.const_bot]
      exact Germ.coe_eq.2 (Eventually.of_forall fun x => by simp)
    · rw [← Germ.const_top]
      exact Germ.coe_eq.2 (Eventually.of_forall fun x => by simp [em])
  have hmono : ∀ A C, A ⊆ C → cls A ≤ cls C := fun _ _ h =>
    Germ.coe_le.2 (Eventually.of_forall fun _ hx => h hx)
  have hbot : cls ∅ = ⊥ := by
    rw [← Germ.const_bot]
    exact Germ.coe_eq.2 (Eventually.of_forall fun x => by simp)
  have htop : ∀ A ∈ F, cls A = ⊤ := by
    intro A hA
    rw [← Germ.const_top]
    exact Germ.coe_eq.2 (mem_of_superset hA fun x hx => by simp [hx])
  -- `0 ≠ 1`：`X` 与 `∅` 的对称差是 `X`，而 `∅ ∉ F`。
  have h01 : (⊥ : F.Germ Prop) ≠ ⊤ := by
    rw [← hbot, ← htop Set.univ univ_mem]
    intro h
    have h' := Germ.coe_eq.1 h
    obtain ⟨x, hx⟩ := h'.exists
    simp at hx
  -- 布尔素理想定理只用在这一步：`B` 有素理想 `J`。
  obtain ⟨J, ⟨hJ0, hJ1, hJsup, hJle⟩, hJprime⟩ := hB (F.Germ Prop) h01
  -- `𝓤 = {A | [A] ∉ J}`。
  let U : Set (Set α) := {A | cls A ∉ J}
  -- `a` 与 `a'` 不能都属于 `J`，否则 `1 = a ∨ a' ∈ J`。
  have hnot_both : ∀ a, a ∈ J → aᶜ ∈ J → False := fun a ha hac =>
    hJ1 (by simpa using hJsup a ha aᶜ hac)
  have hU : IsUltrafilterSets U := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · -- `[X] = 1 ∉ J`。
      show cls Set.univ ∉ J
      rw [htop Set.univ univ_mem]
      exact hJ1
    · -- `[∅] = 0 ∈ J`。
      show ¬ cls ∅ ∉ J
      rw [hbot]
      exact not_not.2 hJ0
    · -- `[A]'`、`[C]'` 属于 `J`，所以 `([A] ∧ [C])' = [A]' ∨ [C]'` 属于 `J`；
      -- `[A ∩ C]` 若也属于 `J`，则 `1 ∈ J`。
      intro A hA C hC hAC
      have hA' : (cls A)ᶜ ∈ J := (hJprime _).resolve_left hA
      have hC' : (cls C)ᶜ ∈ J := (hJprime _).resolve_left hC
      have hsup := hJsup _ hA' _ hC'
      rw [← compl_inf] at hsup
      exact hnot_both _ (hinf A C ▸ hAC) hsup
    · -- 理想对较小的元素封闭。
      intro A hA C hAC hC
      exact hA (hJle _ hC _ (hmono A C hAC))
    · -- `[A]` 与 `[X \ A] = [A]'` 不能都属于 `J`。
      intro A
      by_contra h
      push Not at h
      exact hnot_both _ (not_not.1 h.1) (hcompl A ▸ not_not.1 h.2)
  -- `F ⊆ 𝓤`：`A ∈ F` 时 `[A] = 1 ∉ J`。
  refine ⟨hU.toUltrafilter, fun A hA => ?_⟩
  show cls A ∉ J
  rw [htop A hA]
  exact hJ1

end AC.Ch07
