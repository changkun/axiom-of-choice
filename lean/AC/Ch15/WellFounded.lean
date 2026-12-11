import AC.Ch15.Regularity
import AC.Ch05.Ordinals
import Foundation.FirstOrder.SetTheory.Recursion

/-!
# 良基集与内模型（定义 15.6、15.7，引理 15.3，定理 15.3）

定义 5.7 的累积层级和定义 15.6 的 `WF` 写成 `ℒₛₑₜ` 的公式。`pairMem f β v` 说 Kuratowski 有序对 `(β, v)` 属于
`f`，即 `f` 在 `β` 处取值 `v`（Foundation 的 `kpair.dfn`）。`isVSeq f α` 说 `f` 是累积层级到 `α` 为止的一段：
`f` 的元素都是有序对 `(β, v)`，`β ∈ α` 或 `β = α`；对每个这样的 `β`，`f` 在 `β` 处恰有一个值 `v`，并且照
定义 5.7 的三种情形：`β = ∅` 时 `v = ∅`；`β = γ ∪ {γ}` 时 `v = 𝒫(f(γ))`；`β` 非空并且不是后继时
`v = ⋃_{γ ∈ β} f(γ)`。`wfF x` 说有序数 `α`（第 5 章照定义 5.4 写出的 `AC.Ch05.IsOrd.dfn`，它不用正则公理）和
这样的 `f`，使 `x ∈ f(α)`，即 `x` 属于某个 `V_α`。

`IsInnerModelIn T C` 是定义 15.7 照字面的写法：`T` 证明 `C` 给出的类是传递类、包含每个序数，并且证明 ZF 的
每条公理相对于 `C` 的相对化。引理 15.3 的三条和定理 15.3 写成 `ZF⁻` 中的可证性，都是值为命题的定义，没有证明：
证明要在 `ZF⁻` 的模型中发展序数和超限递归，而 Foundation 只在满足含正则公理的理论（`𝗭`、`𝗭𝗙`）的模型中发展它们。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace AC.Ch15

/-! ### 公式 -/

/-- 定义 5.7 所用：有序对 `(β, v)` 属于 `f`，即 `f` 在 `β` 处取值 `v`。 -/
def pairMem : SetTheorySemisentence 3 := “f β v. ∃ p ∈ f, !kpair.dfn p β v”

/-- 定义 5.7：`f` 是累积层级 `V_β`（`β ≤ α`）组成的函数，定义域是 `α ∪ {α}`，各处的值照三种情形确定。 -/
def isVSeq : SetTheorySemisentence 2 :=
  “f α. (∀ p ∈ f, ∃ β, ∃ v, !kpair.dfn p β v ∧ (β ∈ α ∨ β = α)) ∧
    ∀ β, (β ∈ α ∨ β = α) → ∃ v, !pairMem f β v ∧ (∀ v', !pairMem f β v' → v' = v) ∧
      ((∀ z, z ∉ β) → ∀ y, y ∉ v) ∧
      (∀ γ, (∀ z, z ∈ β ↔ z ∈ γ ∨ z = γ) → ∀ w, !pairMem f γ w → ∀ y, y ∈ v ↔ y ⊆ w) ∧
      ((∃ z, z ∈ β) → (¬∃ γ, ∀ z, z ∈ β ↔ z ∈ γ ∨ z = γ) →
        ∀ y, y ∈ v ↔ ∃ γ ∈ β, ∃ w, !pairMem f γ w ∧ y ∈ w)”

/-- 定义 15.6：`x ∈ WF`，即有序数 `α` 使 `x ∈ V_α`。 -/
def wfF : SetTheorySemisentence 1 :=
  “x. ∃ α, ∃ f, !AC.Ch05.IsOrd.dfn α ∧ !isVSeq f α ∧ ∃ v, !pairMem f α v ∧ x ∈ v”

/-! ### 定义 15.7 和引理 15.3、定理 15.3 的陈述 -/

/-- 定义 15.7：由 `C` 给出的类是 `T` 中 ZF 的内模型：`T` 证明它是传递类、每个序数（定义 5.4）都属于它，
并且对 ZF 的每条公理 `σ`，`T ⊢ σ^C`。 -/
def IsInnerModelIn (T : SetTheory) (C : SetTheorySemisentence 1) : Prop :=
  T ⊢ (“∀ x, !C x → ∀ y ∈ x, !C y” : SetTheorySentence) ∧
    T ⊢ (“∀ x, !AC.Ch05.IsOrd.dfn x → !C x” : SetTheorySentence) ∧
      ∀ σ ∈ 𝗭𝗙, T ⊢ relativize C σ

/-- 引理 15.3 第 1 条的陈述：`ZF⁻` 证明 `WF` 是传递类，每个序数都属于 `WF`。只有陈述，没有证明。 -/
def WFTransitive : Prop :=
  ZFMinus ⊢ (“(∀ x, !wfF x → ∀ y ∈ x, !wfF y) ∧ ∀ x, !AC.Ch05.IsOrd.dfn x → !wfF x” :
    SetTheorySentence)

/-- 引理 15.3 第 2 条的陈述：`ZF⁻` 证明 `x ∈ WF` 当且仅当 `x ⊆ WF`。只有陈述，没有证明。 -/
def WFSubsetIff : Prop :=
  ZFMinus ⊢ (“∀ x, !wfF x ↔ ∀ y ∈ x, !wfF y” : SetTheorySentence)

/-- 引理 15.3 第 3 条的陈述：`ZF⁻` 证明 `WF` 中每个非空集合 `x` 有一个元素 `y`，`y` 与 `x` 没有公共元素。
只有陈述，没有证明。 -/
def WFRegular : Prop :=
  ZFMinus ⊢ (“∀ x, !wfF x → (∃ y, y ∈ x) → ∃ y ∈ x, ∀ z ∈ y, z ∉ x” : SetTheorySentence)

/-- 定理 15.3 的陈述：`WF` 是 `ZF⁻` 中 ZF 的内模型。只有陈述，没有证明。 -/
def WFInnerModel : Prop := IsInnerModelIn ZFMinus wfF

/-! ### 在 `𝗭𝗙` 的模型中检验公式 -/

section model

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- 定义 5.7 所用：在 `𝗭𝗙` 的模型中，`pairMem` 说 `(β, v) ∈ f`。 -/
@[simp] lemma eval_pairMem (f β v : V) : V ⊧/![f, β, v] pairMem ↔ ⟨β, v⟩ₖ ∈ f := by
  simp [pairMem]

/-- 定义 5.7 的检验所用：`f` 和 `g` 在 `β` 处的值相同（有值时）。 -/
def SameAt (f g β : V) : Prop := ∀ v w, ⟨β, v⟩ₖ ∈ f → ⟨β, w⟩ₖ ∈ g → v = w

/-- 定义 5.7 的检验所用：`SameAt` 写成 `ℒₛₑₜ` 的公式。 -/
def SameAt.dfn : SetTheorySemisentence 3 :=
  “f g β. ∀ v w, !pairMem f β v → !pairMem g β w → v = w”

omit [Nonempty V] in
/-- 定义 5.7 的检验所用：公式 `SameAt.dfn` 定义关系 `SameAt`。 -/
instance SameAt.defined : ℒₛₑₜ-relation₃[V] SameAt via SameAt.dfn :=
  ⟨fun v => by simp [SameAt, SameAt.dfn, pairMem]⟩

/-- 定义 5.7 的检验：在 `𝗭𝗙` 的模型中，`isVSeq` 唯一确定各处的值：若 `f`、`g` 分别满足 `isVSeq f α`、
`isVSeq g α'`，则在 `α` 和 `α'` 共有的每个 `β` 处，两者的值相同。沿序数归纳，按 `β` 是空集、后继或
非空而不是后继分三种情形，即定义 5.7 的三个等式。 -/
theorem isVSeq_unique {f g α α' : V} [hα : IsOrdinal α] [hα' : IsOrdinal α']
    (hf : V ⊧/![f, α] isVSeq) (hg : V ⊧/![g, α'] isVSeq) :
    ∀ β v w, ⟨β, v⟩ₖ ∈ f → ⟨β, w⟩ₖ ∈ g → v = w := by
  simp [isVSeq] at hf hg
  obtain ⟨hfd, hf⟩ := hf
  obtain ⟨hgd, hg⟩ := hg
  -- `f` 的元素 `(β, v)` 中 `β ∈ α` 或 `β = α`。
  have hdomf : ∀ {β v : V}, ⟨β, v⟩ₖ ∈ f → β ∈ α ∨ β = α := by
    intro β v h
    obtain ⟨β', ⟨v', hp⟩, hβ'⟩ := hfd _ h
    rwa [(kpair_inj hp).1]
  have hdomg : ∀ {β v : V}, ⟨β, v⟩ₖ ∈ g → β ∈ α' ∨ β = α' := by
    intro β v h
    obtain ⟨β', ⟨v', hp⟩, hβ'⟩ := hgd _ h
    rwa [(kpair_inj hp).1]
  have hord : ∀ {β δ : V}, IsOrdinal δ → (β ∈ δ ∨ β = δ) → IsOrdinal β := by
    rintro β δ hδ (h | rfl)
    · exact hδ.of_mem h
    · exact hδ
  have hdown : ∀ {β γ δ : V}, IsOrdinal δ → (β ∈ δ ∨ β = δ) → γ ∈ β → (γ ∈ δ ∨ γ = δ) := by
    rintro β γ δ hδ (h | rfl) hγ
    · exact Or.inl (hδ.transitive β h γ hγ)
    · exact Or.inl hγ
  have hP : ℒₛₑₜ-predicate (fun β : V => SameAt f g β) := by
    have : ℒₛₑₜ-relation₃[V] SameAt := SameAt.defined.to_definable
    exact Language.DefinableRel₃.comp (P := SameAt) (f₁ := fun _ => f) (f₂ := fun _ => g)
      (f₃ := fun v => v 0) (Language.DefinableFunction.const f) (Language.DefinableFunction.const g)
      (Language.DefinableFunction.projection 0)
  have key := transfinite_induction (V := V) (fun β => SameAt f g β) hP ?_
  · intro β v w hv hw
    have : IsOrdinal β := hord hα (hdomf hv)
    exact key (IsOrdinal.toOrdinal β) v w hv hw
  intro β ih v w hv hw
  have hβ := hdomf hv
  have hβ' := hdomg hw
  obtain ⟨v0, -, hvu, h0, hs, hl⟩ := hf β hβ
  obtain ⟨w0, -, hwu, h0', hs', hl'⟩ := hg β hβ'
  obtain rfl := hvu v hv
  obtain rfl := hwu w hw
  -- 在 `β` 的元素 `γ` 处，两者的值相同（归纳假设）。
  have hIH : ∀ γ ∈ (β : V), ∀ a b, ⟨γ, a⟩ₖ ∈ f → ⟨γ, b⟩ₖ ∈ g → a = b := by
    intro γ hγ a b ha hb
    have : IsOrdinal γ := β.ordinal.of_mem hγ
    exact ih (IsOrdinal.toOrdinal γ) (Ordinal.lt_def.2 hγ) a b ha hb
  by_cases hsucc : ∃ γ : V, ∀ z, z ∈ (β : V) ↔ z ∈ γ ∨ z = γ
  · -- 后继：两边都是同一个值的幂集。
    obtain ⟨γ, hγ⟩ := hsucc
    have hγβ : γ ∈ (β : V) := (hγ γ).2 (Or.inr rfl)
    obtain ⟨a, ha, -⟩ := hf γ (hdown hα hβ hγβ)
    obtain ⟨b, hb, -⟩ := hg γ (hdown hα' hβ' hγβ)
    have hab := hIH γ hγβ a b ha hb
    ext y
    rw [hs γ hγ a ha y, hs' γ hγ b hb y, hab]
  · by_cases hne : ∃ z, z ∈ (β : V)
    · -- 非空而不是后继：两边都是前面各值的并。
      obtain ⟨z, hz⟩ := hne
      have hns : ∀ γ : V, ∃ z', ¬(z' ∈ (β : V) ↔ z' ∈ γ ∨ z' = γ) := by
        intro γ
        by_contra h
        push Not at h
        exact hsucc ⟨γ, h⟩
      ext y
      rw [hl z hz hns y, hl' z hz hns y]
      constructor
      · rintro ⟨γ, hγ, a, ha, hya⟩
        obtain ⟨b, hb, -⟩ := hg γ (hdown hα' hβ' hγ)
        exact ⟨γ, hγ, b, hb, hIH γ hγ a b ha hb ▸ hya⟩
      · rintro ⟨γ, hγ, b, hb, hyb⟩
        obtain ⟨a, ha, -⟩ := hf γ (hdown hα hβ hγ)
        exact ⟨γ, hγ, a, ha, (hIH γ hγ a b ha hb).symm ▸ hyb⟩
    · -- 空集：两边都没有元素。
      push Not at hne
      ext y
      exact ⟨fun h => absurd h (h0 hne y), fun h => absurd h (h0' hne y)⟩

/-- 定义 5.7 的检验所用：递归的一步。`g` 是到某个序数为止的一段（定义域是这个序数）；定义域是后继 `γ ∪ {γ}`
时取 `𝒫(g(γ))`（`γ` 是定义域的并），否则取 `g` 的各个值的并（定义域为 `∅` 时是 `∅`）。 -/
noncomputable def vStep (g : V) : V :=
  open Classical in
  if ∃ γ ∈ domain g, domain g = succ γ then ℘ (value g (⋃ˢ domain g)) else ⋃ˢ (range g)

/-- 定义 5.7 的检验所用：`vStep` 在 `𝗭𝗙` 的模型中可以定义。 -/
lemma vStep_definable : ℒₛₑₜ-function₁[V] vStep := by
  suffices ℒₛₑₜ-relation (fun y g : V ↦
      ((∃ γ ∈ domain g, domain g = succ γ) ∧ y = ℘ (value g (⋃ˢ domain g))) ∨
        (¬(∃ γ ∈ domain g, domain g = succ γ) ∧ y = ⋃ˢ (range g))) by
    apply Language.Definable.of_iff this
    intro v
    by_cases h : ∃ γ ∈ domain (v 1), domain (v 1) = succ γ <;> simp [vStep, h]
  definability

/-- 定义 5.7 在 `𝗭𝗙` 的模型中：由 Foundation 的超限递归 `transfiniteRec` 和 `vStep` 得到的 `V_β`。 -/
noncomputable def vStage : V → V := Replacement.transfiniteRec vStep vStep_definable

/-- 定义 5.7 的检验所用：`vStage` 可以定义。 -/
lemma vStage_definable : ℒₛₑₜ-function₁[V] vStage :=
  Replacement.transfiniteRec_definable vStep_definable

/-- 定义 5.7 的检验所用：`(β, v)` 属于 `{(γ, F γ) : γ ∈ X}` 当且仅当 `β ∈ X` 并且 `v = F β`。 -/
private lemma pair_mem_repl {F : V → V} (hdef : ℒₛₑₜ-function₁ (fun β => ⟨β, F β⟩ₖ)) (X β v : V) :
    ⟨β, v⟩ₖ ∈ repl (fun β => ⟨β, F β⟩ₖ) hdef X ↔ β ∈ X ∧ v = F β := by
  rw [repl_spec]
  constructor
  · rintro ⟨γ, hγ, h⟩
    obtain ⟨rfl, rfl⟩ := kpair_inj h
    exact ⟨hγ, rfl⟩
  · rintro ⟨hβ, rfl⟩
    exact ⟨β, hβ, rfl⟩

/-- 定义 5.7 的检验所用：`vStage β` 满足定义 5.7 的三个等式。 -/
private lemma vStage_eqs (β : V) [hβ : IsOrdinal β] :
    ((∀ z, z ∉ β) → ∀ y, y ∉ vStage β) ∧
    (∀ γ, β = succ γ → ∀ y, y ∈ vStage β ↔ y ⊆ vStage γ) ∧
    ((∃ z, z ∈ β) → (¬∃ γ, β = succ γ) → ∀ y, y ∈ vStage β ↔ ∃ γ ∈ β, y ∈ vStage γ) := by
  have hspec := Replacement.transfiniteRec_spec vStep vStep_definable (IsOrdinal.toOrdinal β)
  simp only [IsOrdinal.toOrdinal_val] at hspec
  set G := repl (fun γ ↦ ⟨γ, Replacement.transfiniteRec vStep vStep_definable γ⟩ₖ) _ β with hG
  have hmem : ∀ γ v, ⟨γ, v⟩ₖ ∈ G ↔ γ ∈ β ∧ v = vStage γ := fun γ v => pair_mem_repl _ β γ v
  have hdom : domain G = β := by
    ext x
    rw [mem_domain_iff]
    constructor
    · rintro ⟨y, hy⟩
      exact ((hmem x y).1 hy).1
    · intro hx
      exact ⟨vStage x, (hmem x _).2 ⟨hx, rfl⟩⟩
  have hran : ∀ y, y ∈ range G ↔ ∃ γ ∈ β, y = vStage γ := by
    intro y
    rw [mem_range_iff]
    constructor
    · rintro ⟨γ, hγ⟩
      exact ⟨γ, ((hmem γ y).1 hγ).1, ((hmem γ y).1 hγ).2⟩
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨γ, (hmem γ _).2 ⟨hγ, rfl⟩⟩
  have hval : ∀ γ ∈ β, value G γ = vStage γ := by
    intro γ hγ
    ext z
    simp only [value, mem_sep_iff, mem_sUnion_iff, hran]
    constructor
    · rintro ⟨-, y, hzy, hy⟩
      rw [((hmem γ y).1 hy).2] at hzy
      exact hzy
    · intro hz
      exact ⟨⟨vStage γ, ⟨γ, hγ, rfl⟩, hz⟩, vStage γ, hz, (hmem γ _).2 ⟨hγ, rfl⟩⟩
  have hV : vStage β = vStep G := hspec
  refine ⟨fun h0 y hy => ?_, fun γ hγ y => ?_, fun hne hns y => ?_⟩
  · -- `β = ∅`：定义域没有元素，取各值的并，它是空集。
    have hnot : ¬∃ γ ∈ domain G, domain G = succ γ := by
      rintro ⟨γ, hγ, -⟩
      rw [hdom] at hγ
      exact h0 γ hγ
    rw [hV, vStep] at hy
    simp only [hnot, ↓reduceIte, mem_sUnion_iff] at hy
    obtain ⟨w, hw, -⟩ := hy
    obtain ⟨γ, hγ, -⟩ := (hran w).1 hw
    exact h0 γ hγ
  · -- `β = γ ∪ {γ}`：取 `𝒫(G(γ))`，`γ` 是 `β` 的并。
    have hγβ : γ ∈ β := by rw [hγ]; simp
    have hγo : IsOrdinal γ := hβ.of_mem hγβ
    have hU : ⋃ˢ β = γ := by
      ext z
      rw [mem_sUnion_iff, hγ]
      constructor
      · rintro ⟨w, hw, hzw⟩
        rcases mem_succ_iff.1 hw with rfl | hw
        · exact hzw
        · exact hγo.transitive w hw z hzw
      · intro hz
        exact ⟨γ, mem_succ_iff.2 (Or.inl rfl), hz⟩
    have hyes : ∃ γ' ∈ domain G, domain G = succ γ' := ⟨γ, hdom ▸ hγβ, hdom ▸ hγ⟩
    rw [hV, vStep]
    simp only [hyes, ↓reduceIte]
    rw [hdom, hU, hval γ hγβ, mem_power_iff]
  · -- `β` 非空而不是后继：取各值的并。
    have hnot : ¬∃ γ ∈ domain G, domain G = succ γ := by
      rintro ⟨γ, -, h⟩
      exact hns ⟨γ, hdom ▸ h⟩
    rw [hV, vStep]
    simp only [hnot, ↓reduceIte, mem_sUnion_iff]
    constructor
    · rintro ⟨w, hw, hyw⟩
      obtain ⟨γ, hγ, rfl⟩ := (hran w).1 hw
      exact ⟨γ, hγ, hyw⟩
    · rintro ⟨γ, hγ, hyγ⟩
      exact ⟨vStage γ, (hran _).2 ⟨γ, hγ, rfl⟩, hyγ⟩

/-- 定义 5.7 的检验：在 `𝗭𝗙` 的模型中，对每个序数 `α`，由 Foundation 的超限递归得到的
`f = {(β, V_β) : β ∈ α ∪ {α}}` 满足 `isVSeq f α`。与 `isVSeq_unique` 合起来：`isVSeq f α` 恰好说 `f` 是累积层级
到 `α` 为止的一段，`wfF x` 说 `x` 属于某个 `V_α`。这里的序数是 Foundation 的 `IsOrdinal`，`wfF` 用的是
`AC.Ch05.IsOrd.dfn`；在 `𝗭𝗙` 的模型中两者一致，见第 5 章的 `AC.Ch05.isOrd_iff_isOrdinal`。 -/
theorem exists_isVSeq (α : V) [hα : IsOrdinal α] :
    ∃ f, V ⊧/![f, α] isVSeq ∧ ∀ β, (β ∈ α ∨ β = α) → ⟨β, vStage β⟩ₖ ∈ f := by
  have : ℒₛₑₜ-function₁[V] vStage := vStage_definable
  have hdef : ℒₛₑₜ-function₁ (fun β : V => ⟨β, vStage β⟩ₖ) := by definability
  set f := repl (fun β : V => ⟨β, vStage β⟩ₖ) hdef (succ α) with hf
  have hmem : ∀ β v, ⟨β, v⟩ₖ ∈ f ↔ (β ∈ α ∨ β = α) ∧ v = vStage β := by
    intro β v
    rw [hf, pair_mem_repl, mem_succ_iff, or_comm]
  have hord : ∀ {β : V}, (β ∈ α ∨ β = α) → IsOrdinal β := by
    rintro β (h | rfl)
    · exact hα.of_mem h
    · exact hα
  refine ⟨f, ?_, fun β hβ => (hmem β _).2 ⟨hβ, rfl⟩⟩
  simp only [isVSeq]
  simp
  refine ⟨fun p hp => ?_, fun β hβ => ?_⟩
  · obtain ⟨β, hβ, rfl⟩ := (repl_spec hdef).1 hp
    exact ⟨β, ⟨vStage β, rfl⟩, by rw [mem_succ_iff] at hβ; exact hβ.symm⟩
  · have : IsOrdinal β := hord hβ
    obtain ⟨h0, hs, hl⟩ := vStage_eqs β
    -- `β` 的元素也在 `f` 的定义域中。
    have hdown : ∀ γ ∈ β, γ ∈ α ∨ γ = α := by
      intro γ hγ
      rcases hβ with h | rfl
      · exact Or.inl (hα.transitive β h γ hγ)
      · exact Or.inl hγ
    refine ⟨vStage β, (hmem β _).2 ⟨hβ, rfl⟩, fun v hv => ((hmem β v).1 hv).2, h0,
      fun γ hγ w hw y => ?_, fun z hz hns y => ?_⟩
    · have hβγ : β = succ γ := by
        ext z
        rw [hγ z, mem_succ_iff, or_comm]
      have hγβ : γ ∈ β := (hγ γ).2 (Or.inr rfl)
      rw [((hmem γ w).1 hw).2]
      exact hs γ hβγ y
    · have hns' : ¬∃ γ, β = succ γ := by
        rintro ⟨γ, rfl⟩
        obtain ⟨z', hz'⟩ := hns γ
        apply hz'
        rw [mem_succ_iff, or_comm]
      rw [hl ⟨z, hz⟩ hns' y]
      constructor
      · rintro ⟨γ, hγ, hyγ⟩
        exact ⟨γ, hγ, vStage γ, (hmem γ _).2 ⟨hdown γ hγ, rfl⟩, hyγ⟩
      · rintro ⟨γ, hγ, w, hw, hyw⟩
        rw [((hmem γ w).1 hw).2] at hyw
        exact ⟨γ, hγ, hyw⟩

end model

end AC.Ch15
