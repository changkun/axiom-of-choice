import Foundation.FirstOrder.SetTheory.ZF.ZF

/-!
# 第 0.2 节 ZF 公理

本节的四个定理都是 ZF 的定理。陈述建立在数理逻辑库 Foundation 上：`ℒₛₑₜ` 是集合论的语言，
`𝗭𝗙` 是 Foundation 的理论 ZF，`𝗭𝗙 ⊢ σ` 说 `𝗭𝗙` 证明句子 `σ`，`“…”` 是 Foundation 写公式的记号。
正文表中的每个声明都说 `𝗭𝗙` 证明某个句子，这个句子就是正文的陈述写成的句子。

证明都分两步：先在理论的任意一个模型 `V` 中按正文的论证验证句子成立，再由 Foundation 的
完备性定理 `SetTheory.complete` 得到可证。在模型中用到的公理由 Foundation 的引理给出：
`mem_ext`（外延公理）、`pairing_exists`（配对公理）、`union_exists`（并集公理）、
`separation_exists`（分离模式）和 `foundation`（正则公理）。

定理 0.2.4 先在更小的理论中证明，再推到 `𝗭𝗙`：第 1 条在只含等号公理的 `𝗘𝗤 ℒₛₑₜ` 中，
第 2、3 条在只含等号公理和分离模式的 `𝗘𝗤 ℒₛₑₜ ∪ 𝗦𝗘𝗣` 中。这两个理论不含正则公理。

Foundation 的 `𝗭𝗙` 与定义 0.2.1 在写法上的差别，见正文第 0.2 节的"Lean 形式化"一节。
Foundation 建立在 Mathlib 上。Lean 这一层的论证（例如 Foundation 对完备性定理的证明）用到
Lean 内置的选择公理 `Classical.choice`，所以每个声明的公理报告都含它，这里 Lean 没有检查
选择公理的使用；`𝗭𝗙` 的公理中没有选择公理，陈述本身说的是 ZF 中的可证性。
-/

namespace AC.Sec02

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-! ### 在模型中的论证 -/

/-- 定理 0.2.4 第 1 条的论证：在集合论语言的任何结构中，把 `x` 取为 `y`，`x ∈ y ↔ x ∉ x` 不成立。 -/
private lemma no_russell {V : Type*} [SetStructure V] (y : V) :
    ∃ x, ¬(x ∈ y ↔ x ∉ x) :=
  ⟨y, iff_not_self⟩

/-- 定理 0.2.4 第 2 条的论证：在集合论语言的任何结构中，元素恰好是 `A` 中不属于自己的元素的 `r` 不属于 `A`。 -/
private lemma not_mem_of_russell {V : Type*} [SetStructure V] {A r : V}
    (hr : ∀ x, x ∈ r ↔ x ∈ A ∧ x ∉ x) : r ∉ A := fun hrA =>
  iff_not_self ((hr r).trans (and_iff_right hrA))

/-- 定理 0.2.4 第 2、3 条用的分离模式：在满足分离模式的结构中，`A` 中不属于自己的元素组成一个集合 `R_A`。 -/
private lemma russell_set_exists {V : Type*} [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗦𝗘𝗣] (A : V) : ∃ r : V, ∀ x, x ∈ r ↔ x ∈ A ∧ x ∉ x := by
  have h := Theory.models V 𝗦𝗘𝗣 (Separation.separation (“x. x ∉ x” : SetTheorySemiproposition 1))
  simp [models_iff, Axiom.separationSchema, Semiformula.eval_univCl] at h
  exact h A

/-- 定理 0.2.1 的论证：在 `𝗭𝗙` 的模型中，元素恰好是满足 `P` 的 `z` 的两个集合由外延公理相等。 -/
private lemma eq_of_mem_iff {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {P : V → Prop} {y y' : V} (hy : ∀ z, z ∈ y ↔ P z) (hy' : ∀ z, z ∈ y' ↔ P z) : y = y' :=
  mem_ext fun z => (hy z).trans (hy' z).symm

/-- 定理 0.2.2 的唯一性：在 `𝗭𝗙` 的模型中，元素由 `P` 描述的集合如果有一个，就恰有一个（定理 0.2.1 的论证）。 -/
private lemma existsUnique_of_mem_iff {V : Type*} [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {P : V → Prop} {s : V} (hs : ∀ z, z ∈ s ↔ P z) :
    ∃! s : V, ∀ z, z ∈ s ↔ P z :=
  ⟨s, hs, fun _ ht => eq_of_mem_iff ht hs⟩

/-! ### 定理 0.2.1 -/

/-- 定理 0.2.1：对每个公式 `φ(z)`，`𝗭𝗙` 证明元素恰好是满足 `φ` 的 `z` 的集合至多一个，参数加全称量词。 -/
theorem eq_of_same_members (φ : SetTheorySemiproposition 1) :
    𝗭𝗙 ⊢ (“∀ y y', (∀ z, z ∈ y ↔ !φ z) ∧ (∀ z, z ∈ y' ↔ !φ z) → y = y'” :
      SetTheoryProposition).univCl := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff]
  exact fun _ _ _ hy hy' => eq_of_mem_iff hy hy'

/-! ### 定理 0.2.2 -/

/-- 定理 0.2.2 第 1 条：`𝗭𝗙` 证明对每个 `a` 恰有一个集合以 `a` 为唯一的元素。 -/
theorem exists_unique_singleton :
    𝗭𝗙 ⊢ (“∀ a, ∃! s, ∀ z, z ∈ s ↔ z = a” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff]
  intro a
  -- 配对公理取 `b` 为 `a`。
  obtain ⟨p, hp⟩ := pairing_exists a a
  exact existsUnique_of_mem_iff fun z => (hp z).trans or_self_iff

/-- 定理 0.2.2 第 2 条：`𝗭𝗙` 证明对每个 `a`、`b` 恰有一个集合，它的元素恰好是 `a` 的元素和 `b` 的元素。 -/
theorem exists_unique_union :
    𝗭𝗙 ⊢ (“∀ a b, ∃! s, ∀ z, z ∈ s ↔ z ∈ a ∨ z ∈ b” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff]
  intro a b
  -- 配对公理给出 `{a, b}`，并集公理给出 `⋃{a, b}`。
  obtain ⟨p, hp⟩ := pairing_exists a b
  obtain ⟨u, hu⟩ := union_exists p
  refine existsUnique_of_mem_iff (s := u) fun z => (hu z).trans ⟨?_, ?_⟩
  · rintro ⟨w, hw, hz⟩
    rcases (hp w).mp hw with rfl | rfl
    exacts [Or.inl hz, Or.inr hz]
  · rintro (hz | hz)
    exacts [⟨a, (hp a).mpr (Or.inl rfl), hz⟩, ⟨b, (hp b).mpr (Or.inr rfl), hz⟩]

/-- 定理 0.2.2 第 3 条前一半：`𝗭𝗙` 证明对每个 `a`、`b` 恰有一个集合，它的元素恰好是 `a` 和 `b` 共同的元素。 -/
theorem exists_unique_inter :
    𝗭𝗙 ⊢ (“∀ a b, ∃! s, ∀ z, z ∈ s ↔ z ∈ a ∧ z ∈ b” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff]
  intro a b
  -- 对 `a` 用分离模式，公式取 `x ∈ b`。
  obtain ⟨s, hs⟩ := separation_exists a (fun z => z ∈ b) (by definability)
  exact existsUnique_of_mem_iff hs

/-- 定理 0.2.2 第 3 条后一半：`𝗭𝗙` 证明对每个 `a`、`b` 恰有一个集合，它的元素恰好是 `a` 中不属于 `b` 的元素。 -/
theorem exists_unique_sdiff :
    𝗭𝗙 ⊢ (“∀ a b, ∃! s, ∀ z, z ∈ s ↔ z ∈ a ∧ z ∉ b” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff]
  intro a b
  -- 对 `a` 用分离模式，公式取 `x ∉ b`。
  obtain ⟨s, hs⟩ := separation_exists a (fun z => z ∉ b) (by definability)
  exact existsUnique_of_mem_iff hs

/-- 定理 0.2.2 第 4 条：`𝗭𝗙` 证明对每个非空的 `A` 恰有一个集合，它的元素恰好是属于 `A` 的每个元素的那些集合。 -/
theorem exists_unique_sInter :
    𝗭𝗙 ⊢ (“∀ A, (∃ c, c ∈ A) → ∃! s, ∀ z, z ∈ s ↔ ∀ y ∈ A, z ∈ y” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff]
  intro A c hc
  -- 对 `A` 的元素 `c` 用分离模式，公式取 `∀ y (y ∈ A → x ∈ y)`。
  obtain ⟨s, hs⟩ := separation_exists c (fun z => ∀ y ∈ A, z ∈ y) (by definability)
  refine existsUnique_of_mem_iff (s := s) fun z => (hs z).trans ⟨fun h => h.2, fun h => ?_⟩
  exact ⟨h c hc, h⟩

/-! ### 定理 0.2.3 -/

/-- 定理 0.2.3：`𝗭𝗙` 证明没有集合属于自己。 -/
theorem not_mem_self : 𝗭𝗙 ⊢ (“∀ x, x ∉ x” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp only [models_iff]
  simp [-mem_irrefl]
  intro x hx
  -- 配对公理给出 `{x}`，它非空。
  obtain ⟨p, hp⟩ := pairing_exists x x
  have hxp : x ∈ p := (hp x).mpr (Or.inl rfl)
  have : IsNonempty p := ⟨⟨x, hxp⟩⟩
  -- 正则公理给出 `{x}` 的一个元素 `y`，它与 `{x}` 没有公共元素；`y` 只能是 `x`。
  obtain ⟨y, hy, hdisj⟩ := foundation p
  have hyx : y = x := or_self_iff.mp ((hp y).mp hy)
  -- 假如 `x ∈ x`，`x` 就是 `x` 与 `{x}` 的公共元素。
  exact hdisj x hxp (hyx ▸ hx)

/-! ### 定理 0.2.4 -/

/-- 定理 0.2.4 第 1 条（只用逻辑）：只含等号公理的理论 `𝗘𝗤 ℒₛₑₜ` 证明没有集合恰好以不属于自己的集合为元素。 -/
theorem no_set_of_non_self_members_in_logic :
    𝗘𝗤 ℒₛₑₜ ⊢ (“¬∃ y, ∀ x, x ∈ y ↔ x ∉ x” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff]
  exact no_russell

/-- 定理 0.2.4：等号公理和分离模式都是 `𝗭𝗙` 的公理，由此从较小的理论推到 `𝗭𝗙`。 -/
private instance eq_sep_weakerThan_zf : (𝗘𝗤 ℒₛₑₜ ∪ 𝗦𝗘𝗣 : SetTheory) ⪯ 𝗭𝗙 :=
  Entailment.WeakerThan.ofSubset <| Set.union_subset
    (fun _ h => Or.inl (Or.inl (BasicSetTheory.equality _ h))) (fun _ h => Or.inl (Or.inr h))

/-- 定理 0.2.4：只含等号公理和分离模式的理论包含等号公理。 -/
private instance eq_weakerThan_eq_sep : 𝗘𝗤 ℒₛₑₜ ⪯ (𝗘𝗤 ℒₛₑₜ ∪ 𝗦𝗘𝗣 : SetTheory) :=
  Entailment.WeakerThan.ofSubset Set.subset_union_left

/-- 定理 0.2.4：只含等号公理和分离模式的理论包含分离模式。 -/
private instance sep_weakerThan_eq_sep : 𝗦𝗘𝗣 ⪯ (𝗘𝗤 ℒₛₑₜ ∪ 𝗦𝗘𝗣 : SetTheory) :=
  Entailment.WeakerThan.ofSubset Set.subset_union_right

/-- 定理 0.2.4 第 2 条（只用分离模式）：`𝗘𝗤 ℒₛₑₜ ∪ 𝗦𝗘𝗣` 证明对每个 `A`，有 `R_A`，它不属于 `A`。 -/
theorem russell_set_not_mem_in_sep :
    (𝗘𝗤 ℒₛₑₜ ∪ 𝗦𝗘𝗣 : SetTheory) ⊢
      (“∀ A, ∃ r, (∀ x, x ∈ r ↔ x ∈ A ∧ x ∉ x) ∧ r ∉ A” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  have : V↓[ℒₛₑₜ] ⊧* 𝗦𝗘𝗣 := models_of_subtheory (U := 𝗘𝗤 ℒₛₑₜ ∪ 𝗦𝗘𝗣) inferInstance
  simp [models_iff]
  intro A
  -- 分离模式给出 `R_A`，其余只用逻辑。
  obtain ⟨r, hr⟩ := russell_set_exists A
  exact ⟨r, hr, not_mem_of_russell hr⟩

/-- 定理 0.2.4 第 3 条（只用分离模式）：`𝗘𝗤 ℒₛₑₜ ∪ 𝗦𝗘𝗣` 证明没有集合以全体集合为元素。 -/
theorem no_universal_set_in_sep :
    (𝗘𝗤 ℒₛₑₜ ∪ 𝗦𝗘𝗣 : SetTheory) ⊢ (“¬∃ y, ∀ x, x ∈ y” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  have : V↓[ℒₛₑₜ] ⊧* 𝗦𝗘𝗣 := models_of_subtheory (U := 𝗘𝗤 ℒₛₑₜ ∪ 𝗦𝗘𝗣) inferInstance
  simp [models_iff]
  intro y
  -- 分离模式给出 `R_y`，由第 2 条的论证它不属于 `y`。
  obtain ⟨r, hr⟩ := russell_set_exists y
  exact ⟨r, not_mem_of_russell hr⟩

/-- 定理 0.2.4 第 1 条：`𝗭𝗙` 证明没有集合恰好以不属于自己的集合为元素。 -/
theorem no_set_of_non_self_members :
    𝗭𝗙 ⊢ (“¬∃ y, ∀ x, x ∈ y ↔ x ∉ x” : SetTheorySentence) :=
  Entailment.WeakerThan.pbl no_set_of_non_self_members_in_logic

/-- 定理 0.2.4 第 2 条：`𝗭𝗙` 证明对每个 `A`，有集合 `R_A`，它的元素恰好是 `A` 中不属于自己的元素，并且 `R_A ∉ A`。 -/
theorem russell_set_not_mem :
    𝗭𝗙 ⊢ (“∀ A, ∃ r, (∀ x, x ∈ r ↔ x ∈ A ∧ x ∉ x) ∧ r ∉ A” : SetTheorySentence) :=
  Entailment.WeakerThan.pbl russell_set_not_mem_in_sep

/-- 定理 0.2.4 第 3 条：`𝗭𝗙` 证明没有集合以全体集合为元素。 -/
theorem no_universal_set : 𝗭𝗙 ⊢ (“¬∃ y, ∀ x, x ∈ y” : SetTheorySentence) :=
  Entailment.WeakerThan.pbl no_universal_set_in_sep

end AC.Sec02
