import Foundation.FirstOrder.SetTheory.ZF.ZF
import Foundation.FirstOrder.SetTheory.FunctionSet
import Foundation.FirstOrder.SetTheory.Ordinal

/-!
# 广义连续统假设的句子（定义 16.4）

广义连续统假设按定义 16.4 写成 `ℒₛₑₜ` 的句子 `gch`：对每个无穷集 `x`，不存在 `y` 使
`|x| < |y| < |𝒫(x)|`。其中 `|x| ≤ |y|` 是"有从 `x` 到 `y` 的单射"，`|x| < |y|` 是 `|x| ≤ |y|` 并且 `x` 与 `y`
不等势（定义 0.5.1），有限是"与某个自然数等势"（定义 0.5.2）；函数、单射和幂集用 Foundation 的公式
`function.dfn`、`Injective.dfn`、`power.dfn`。`models_gch_iff` 说明这个句子在 `𝗭𝗙` 的模型中说的就是这件事。
连续统假设（定义 0.5.4）是其中 `x = ω` 的情形，写成句子 `ch`，`models_ch_iff` 说明它的意思。
`not_isFin_omega` 说在 `𝗭𝗙` 的模型中 `ω` 不是有限集：从 `ω` 的元素 `n` 出发的函数取在 `ω` 中的值有上界
（对 `n` 归纳，Foundation 的 `naturalNumber_induction`），上界本身不是值。由此 `gch` 在 `𝗭𝗙` 的模型中推出 `ch`
（`models_ch_of_gch`）。

第 27 章的推论 27.2 和定理 27.3 用这里的 `gch`。本文件只导入 Foundation。Foundation 和 Mathlib 到处使用
Lean 内置的选择公理 `Classical.choice`，所以这里 Lean 没有检查选择公理的使用。
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace AC.Ch16

/-- 定义 16.4 所用（定义 0.5.1）：`x` 与 `y` 等势，即有从 `x` 到 `y` 的双射，写成公式。 -/
def equinum.dfn : SetTheorySemisentence 2 :=
  f“x y. ∃ f, f ∈ !function.dfn y x ∧ !Injective.dfn f ∧ ∀ v ∈ y, ∃ u ∈ x, !kpair.dfn u v ∈ f”

/-- 定义 16.4 所用（定义 0.5.1）：`|x| ≤ |y|`，即有从 `x` 到 `y` 的单射，写成公式。 -/
def cardLe.dfn : SetTheorySemisentence 2 := f“x y. ∃ f, f ∈ !function.dfn y x ∧ !Injective.dfn f”

/-- 定义 16.4 所用（定义 0.5.2）：`x` 是有限集，即与某个自然数等势，写成公式。 -/
def isFinite.dfn : SetTheorySemisentence 1 := “x. ∃ w, !isω w ∧ ∃ n ∈ w, !equinum.dfn n x”

/-- 定义 16.4：广义连续统假设写成 `ℒₛₑₜ` 的句子。 -/
def gch : SetTheorySentence :=
  “∀ x, ¬!isFinite.dfn x → ∀ p, !power.dfn p x →
    ¬∃ y, (!cardLe.dfn x y ∧ ¬!equinum.dfn x y) ∧ (!cardLe.dfn y p ∧ ¬!equinum.dfn y p)”

/-- 推论 16.1 所用（定义 0.5.4）：连续统假设写成 `ℒₛₑₜ` 的句子：不存在 `y` 使 `|ω| < |y| < |𝒫(ω)|`。 -/
def ch : SetTheorySentence :=
  “∀ w, !isω w → ∀ p, !power.dfn p w →
    ¬∃ y, (!cardLe.dfn w y ∧ ¬!equinum.dfn w y) ∧ (!cardLe.dfn y p ∧ ¬!equinum.dfn y p)”

section model

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- 定义 16.4 所用：模型中 `x` 与 `y` 等势。 -/
def Equinum (x y : V) : Prop := ∃ f ∈ y ^ x, Injective f ∧ ∀ v ∈ y, ∃ u ∈ x, ⟨u, v⟩ₖ ∈ f

/-- 定义 16.4 所用：模型中 `|x| ≤ |y|`。 -/
def CardLe (x y : V) : Prop := ∃ f ∈ y ^ x, Injective f

/-- 定义 16.4 所用：模型中 `x` 是有限集。 -/
def IsFin (x : V) : Prop := ∃ n ∈ (ω : V), Equinum n x

/-- 定义 16.4 所用：公式 `equinum.dfn` 在模型中定义 `Equinum`。 -/
instance equinum.defined : ℒₛₑₜ-relation[V] Equinum via equinum.dfn :=
  ⟨fun v => by simp [Equinum, equinum.dfn]⟩

/-- 定义 16.4 所用：公式 `cardLe.dfn` 在模型中定义 `CardLe`。 -/
instance cardLe.defined : ℒₛₑₜ-relation[V] CardLe via cardLe.dfn :=
  ⟨fun v => by simp [CardLe, cardLe.dfn]⟩

/-- 定义 16.4 所用：公式 `isFinite.dfn` 在模型中定义 `IsFin`。 -/
instance isFinite.defined : ℒₛₑₜ-predicate[V] IsFin via isFinite.dfn :=
  ⟨fun v => by simp [IsFin, isFinite.dfn]⟩

/-- 定义 16.4：句子 `gch` 在 `𝗭𝗙` 的模型中成立，当且仅当对每个无穷集 `x`，没有 `y` 使 `|x| < |y| < |𝒫(x)|`。 -/
lemma models_gch_iff : V↓[ℒₛₑₜ] ⊧ gch ↔
    ∀ x : V, ¬IsFin x → ¬∃ y, (CardLe x y ∧ ¬Equinum x y) ∧ (CardLe y (℘ x) ∧ ¬Equinum y (℘ x)) := by
  simp [gch, models_iff]
  refine forall_congr' fun x => imp_congr_right fun _ => forall_congr' fun y => ?_
  tauto

/-- 推论 16.1 所用：句子 `ch` 在 `𝗭𝗙` 的模型中成立，当且仅当没有 `y` 使 `|ω| < |y| < |𝒫(ω)|`。 -/
lemma models_ch_iff : V↓[ℒₛₑₜ] ⊧ ch ↔
    ¬∃ y : V, (CardLe ω y ∧ ¬Equinum ω y) ∧ (CardLe y (℘ ω) ∧ ¬Equinum y (℘ ω)) := by
  simp [ch, models_iff]
  refine forall_congr' fun y => ?_
  tauto

/-- 推论 16.1 所用：`n ∈ ω` 上的函数关系 `g` 取在 `ω` 中的值有上界 `b ∈ ω`。对 `n` 归纳：后继一步比较
`g(n)` 与旧的上界 `b`，两者都是自然数，由序数的三歧性，`g(n) ∈ b` 时仍取 `b`，否则取 `g(n)` 的后继。 -/
private lemma bounded_of_mem_omega : ∀ n ∈ (ω : V), ∀ g : V,
    (∀ k ∈ n, ∀ y y', ⟨k, y⟩ₖ ∈ g → ⟨k, y'⟩ₖ ∈ g → y = y') →
      ∃ b ∈ (ω : V), ∀ k ∈ n, ∀ y ∈ (ω : V), ⟨k, y⟩ₖ ∈ g → y ∈ b := by
  apply naturalNumber_induction
  · definability
  · intro g _
    refine ⟨∅, empty_mem_ω, fun k hk => ?_⟩
    rw [zero_def] at hk
    simp at hk
  · intro n hn ih g hg
    obtain ⟨b, hb, hbg⟩ := ih g fun k hk => hg k (mem_succ_iff.2 (Or.inr hk))
    by_cases hex : ∃ y₀ ∈ (ω : V), ⟨n, y₀⟩ₖ ∈ g
    · obtain ⟨y₀, hy₀, hny₀⟩ := hex
      have : IsOrdinal y₀ := IsOrdinal.nat hy₀
      have : IsOrdinal b := IsOrdinal.nat hb
      rcases IsOrdinal.mem_trichotomy (α := y₀) (β := b) with h | h | h
      · refine ⟨b, hb, fun k hk y hy hky => ?_⟩
        rcases mem_succ_iff.1 hk with rfl | hk
        · rw [hg k (mem_succ_self k) y y₀ hky hny₀]; exact h
        · exact hbg k hk y hy hky
      · refine ⟨succ y₀, ω_succ_closed hy₀, fun k hk y hy hky => ?_⟩
        rcases mem_succ_iff.1 hk with rfl | hk
        · rw [hg k (mem_succ_self k) y y₀ hky hny₀]; exact mem_succ_self _
        · exact mem_succ_iff.2 (Or.inr (h ▸ hbg k hk y hy hky))
      · refine ⟨succ y₀, ω_succ_closed hy₀, fun k hk y hy hky => ?_⟩
        rcases mem_succ_iff.1 hk with rfl | hk
        · rw [hg k (mem_succ_self k) y y₀ hky hny₀]; exact mem_succ_self _
        · exact mem_succ_iff.2
            (Or.inr (IsTransitive.mem_trans (IsTransitive.nat hy₀) (hbg k hk y hy hky) h))
    · refine ⟨b, hb, fun k hk y hy hky => ?_⟩
      rcases mem_succ_iff.1 hk with rfl | hk
      · exact absurd ⟨y, hy, hky⟩ hex
      · exact hbg k hk y hy hky

/-- 推论 16.1 所用：在 `𝗭𝗙` 的模型中 `ω` 不是有限集。设 `f` 是从 `n ∈ ω` 到 `ω` 的双射，`f` 的值有上界
`b ∈ ω`，而 `b` 也是 `f` 的值，于是 `b ∈ b`，与正则公理矛盾。 -/
lemma not_isFin_omega : ¬ IsFin (ω : V) := by
  rintro ⟨n, hn, f, hf, -, hsurj⟩
  obtain ⟨b, hb, hbf⟩ := bounded_of_mem_omega n hn f fun k hk y y' h h' =>
    (exists_unique_of_mem_function hf k hk).unique h h'
  obtain ⟨u, hu, hub⟩ := hsurj b hb
  exact mem_irrefl b (hbf u hu b hb hub)

/-- 推论 16.1 所用：在 `𝗭𝗙` 的模型中，`gch` 成立推出 `ch` 成立：`gch` 用于无穷集 `ω`。 -/
lemma models_ch_of_gch (h : V↓[ℒₛₑₜ] ⊧ gch) : V↓[ℒₛₑₜ] ⊧ ch := by
  rw [models_gch_iff] at h
  rw [models_ch_iff]
  exact h ω not_isFin_omega

end model

end AC.Ch16
