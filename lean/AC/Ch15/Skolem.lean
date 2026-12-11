import AC.Sec01
import Foundation.FirstOrder.SetTheory.FunctionSet
import Foundation.FirstOrder.SetTheory.ZF.ZF
import Foundation.FirstOrder.Tarski.Skolemization

/-!
# 可数模型与 Skolem 悖论（定理 15.4、15.5）

* 定理 15.4：`countable_model`。语言 `L` 可数写成 `[L.Encodable]`，`T` 相容是 Foundation 的
  `Entailment.Consistent T`，等号的处理与第 0.1 节相同。证明先由完备性定理（`AC.Sec01.completeness_countable`）
  取 `T` 的一个模型 `M`，再取 Foundation 的 Skolem 闭包 `SkolemHull₀ L M`：它是 `M` 中由空集出发、对每个公式的
  Skolem 函数封闭的子集，可数，并且与 `M` 满足同样的句子。这条路线与正文的证明不同，正文直接说完备性定理的
  证明造出的模型可数。取 Skolem 闭包是 12.6 节向下的 Löwenheim–Skolem 定理的做法，在 ZF 中它要用依赖选择
  公理；Skolem 函数由 `Classical.epsilon` 取出，Foundation 的完备性定理经由超滤子（Zorn 引理）证明。`zf_countable_model` 是"特别地"一句，模型写成 Foundation 的 `SetStructure`。
* 定理 15.5：`zf_uncountable_power`（第 1 条）和 `power_omega_countably_infinite`（第 2 条）。`M` 是满足
  `𝗭𝗙` 的结构 `V`，`w` 是 Foundation 在 `V` 中定义的 `ω`，`p` 是 `℘ ω`，`p_E` 是 `{x : V // x ∈ ℘ ω}`。
  "在 `M` 看来是从 `w` 到 `p` 的双射"写成 Foundation 的函数集合 `(℘ ω) ^ ω`、单射 `Injective` 和满射的条件；
  第 1 条另说 `V` 中没有从 `℘ ω` 到 `ω` 的单射，用 Foundation 在模型中证明的 Cantor 定理 `cardLT_power`。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

open FFL FFL.FirstOrder

namespace AC.Ch15

universe u

/-! ### 定理 15.4 -/

/-- 定理 15.4：设 `L` 是可数语言，`T` 是 `L` 中相容的理论（证明等号的公理）。则 `T` 有论域可数的模型，
等号解释为相等。由完备性定理取一个模型，再取它的 Skolem 闭包（Foundation 的 `SkolemHull₀`）。 -/
theorem countable_model {L : Language.{u}} [L.Eq] [L.Encodable] (T : Theory L) [𝗘𝗤 L ⪯ T]
    (hT : Entailment.Consistent T) :
    ∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure L M) (_ : Tarski.Structure.Eq L M),
      Countable M ∧ M↓[L] ⊧* T := by
  obtain ⟨M, _, _, _, hM⟩ := AC.Sec01.completeness_countable T hT
  exact ⟨Tarski.Structure.SkolemHull₀ L M, inferInstance, inferInstance, inferInstance,
    inferInstance, Tarski.Structure.ElementaryEquiv.modelsTheory.mpr hM⟩

open SetTheory in
/-- 定理 15.4 的"特别地"：如果 `𝗭𝗙` 相容，那么 `𝗭𝗙` 有论域可数的模型，写成 Foundation 的 `SetStructure`
（属于关系是一个二元关系，等号是相等）。由 `countable_model` 和 Foundation 的 `QuotNormalize`
（把等号解释为相等的结构写成 `SetStructure`）得到。Foundation 证明了 `𝗭𝗙` 相容（`zf_consistent`），
所以在 Lean 中这个前提成立。 -/
theorem zf_countable_model (h : Entailment.Consistent 𝗭𝗙) :
    ∃ (M : Type) (_ : SetStructure M) (_ : Nonempty M), Countable M ∧ M↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  obtain ⟨M, _, _, _, hc, hM⟩ := countable_model 𝗭𝗙 h
  have : M↓[ℒₛₑₜ] ⊧* (𝗘𝗤 ℒₛₑₜ : SetTheory) := Tarski.Structure.Eq.models_eqAxiom' ℒₛₑₜ M
  exact ⟨QuotNormalize M, inferInstance, inferInstance, QuotNormalize.countable_of_countable M,
    Tarski.Structure.ElementaryEquiv.modelsTheory.mpr hM⟩

/-! ### 定理 15.5 -/

section Skolem

open SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- 定理 15.5 第 2 条所用：`V` 中的自然数 `0, 1, 2, …` 互不相同。`m < n` 时 `m ∈ n`，而没有集合属于自己。 -/
private lemma ofNat_mem_ofNat {m : ℕ} : ∀ {n : ℕ}, m < n → (m : V) ∈ (n : V)
  | 0, h => absurd h (Nat.not_lt_zero m)
  | n + 1, h => by
    rw [num_succ_def, mem_succ_iff]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact Or.inr (ofNat_mem_ofNat h)
    · exact Or.inl rfl

/-- 定理 15.5 第 2 条所用：`n ↦ n` 是从 `ℕ` 到 `V` 的单射。 -/
private lemma ofNat_injective : Function.Injective (fun n : ℕ => (n : V)) := by
  intro m n hmn
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := ofNat_mem_ofNat (V := V) h
    simp only at hmn
    rw [hmn] at this
    exact mem_irrefl _ this
  · have := ofNat_mem_ofNat (V := V) h
    simp only at hmn
    rw [← hmn] at this
    exact mem_irrefl _ this

/-- 定理 15.5 第 1 条：在 `𝗭𝗙` 的模型 `V` 中，`℘ ω` 不能单射进 `ω`；特别地，`V` 中没有元素 `f` 在 `V` 看来
是从 `ω` 到 `℘ ω` 的双射。前一半是 Foundation 在模型中证明的 Cantor 定理 `cardLT_power`，后一半把 `f`
的逆写成 `V` 中的集合。 -/
theorem zf_uncountable_power :
    ¬ ℘ (ω : V) ≤# (ω : V) ∧
      ¬ ∃ f : V, f ∈ ℘ (ω : V) ^ (ω : V) ∧ Injective f ∧
        ∀ y ∈ ℘ (ω : V), ∃ x ∈ (ω : V), ⟨x, y⟩ₖ ∈ f := by
  have hC : ¬ ℘ (ω : V) ≤# (ω : V) := (cardLT_power (ω : V)).2
  refine ⟨hC, ?_⟩
  rintro ⟨f, hf, hinj, hsurj⟩
  apply hC
  -- `f` 的逆 `g = {(y, x) : (x, y) ∈ f}` 是从 `℘ ω` 到 `ω` 的单射。
  let g : V := {q ∈ ℘ (ω : V) ×ˢ (ω : V) ; ∃ x ∈ (ω : V), ∃ y ∈ ℘ (ω : V), q = ⟨y, x⟩ₖ ∧ ⟨x, y⟩ₖ ∈ f}
  have hg : ∀ y x, ⟨y, x⟩ₖ ∈ g ↔ ⟨x, y⟩ₖ ∈ f := by
    intro y x
    constructor
    · intro h
      have := (mem_sep_iff.1 h).2
      obtain ⟨x', -, y', -, hq, hxy⟩ := this
      obtain ⟨rfl, rfl⟩ := kpair_inj hq
      exact hxy
    · intro h
      have hxy := mem_of_mem_functions hf h
      exact mem_sep_iff.2 ⟨mem_prod_iff.2 ⟨y, hxy.2, x, hxy.1, rfl⟩,
        x, hxy.1, y, hxy.2, rfl, h⟩
  refine ⟨g, ?_, ?_⟩
  · apply mem_function.intro
    · intro q hq
      exact (mem_sep_iff.1 hq).1
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := hsurj y hy
      refine ⟨x, (hg y x).2 hxy, fun x' hx' => hinj x' x y ((hg y x').1 hx') hxy⟩
  · intro y₁ y₂ x h₁ h₂
    have hfun : IsFunction f := IsFunction.of_mem hf
    exact IsFunction.unique ((hg y₁ x).1 h₁) ((hg y₂ x).1 h₂)

/-- 定理 15.5 第 2 条：设 `V` 可数。则 `℘ ω` 在 `V` 中的元素组成的集合 `p_E` 是可数无穷集：它与 `ℕ`
之间有双射。可数因为它是 `V` 的子集；无穷因为 `n ↦ {n}` 是从 `ℕ` 到 `p_E` 的单射。 -/
theorem power_omega_countably_infinite [Countable V] :
    Nonempty ({x : V // x ∈ ℘ (ω : V)} ≃ ℕ) := by
  have hinf : Infinite {x : V // x ∈ ℘ (ω : V)} := by
    refine Infinite.of_injective (fun n : ℕ => (⟨{(n : V)}, ?_⟩ : {x : V // x ∈ ℘ (ω : V)})) ?_
    · rw [mem_power_iff]
      intro z hz
      rw [mem_singleton_iff.1 hz]
      exact ofNat_mem_ω n
    · intro m n hmn
      have h1 : ({(m : V)} : V) = {(n : V)} := congrArg Subtype.val hmn
      have h2 : (m : V) ∈ ({(n : V)} : V) := h1 ▸ mem_singleton_iff.2 rfl
      exact ofNat_injective (mem_singleton_iff.1 h2)
  exact nonempty_equiv_of_countable

end Skolem

end AC.Ch15
