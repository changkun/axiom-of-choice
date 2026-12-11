import AC.Ch36
import AC.Ch28.Scheme
import Foundation.FirstOrder.Arithmetic.Schemata

/-!
# 第 46 章 科学中的不可或缺性论证

本章的两个定理说的都是形式理论证明什么，声明建立在数理逻辑库 Foundation 上。Foundation 和 Mathlib
到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean 没有检查选择公理的使用；`𝗭𝗙` 的公理是
Foundation 的，其中没有选择公理，`𝗭𝗙𝗖` 是 `𝗭𝗙 ∪ 𝗔𝗖`。

* 定理 46.1（算术句子）：`zf_proves_of_zfc_proves` 和 `consistent_zfc_of_consistent_zf`，以第 27 章只有陈述的
  `AC.Ch27.ConservativeArithmetic`（定理 27.3）为假设。算术句子与第 27、36、39 章一样是 `arithSentence ψ`，
  `ψ` 是有界公式（`IsArith`）。正文的证明经过可构造宇宙，Lean 的证明走习题 46.2 的路：Foundation 的
  `Theory.compact_add_right` 给出 `Φ` 的有限子集 `s` 和 `𝗭𝗙𝗖 ⊢ s 的合取 → σ`；由引理 27.3 第 2 条，`𝗭𝗙` 的
  每个模型中满足 `θ_ℕ ∧ θ_+ ∧ θ_×` 的只有一组 `w, a, p`（`exists_unique_std`），所以这个蕴含与一个
  `arithSentence χ` 等价（`exists_arith_iff`），再用定理 27.3 和完备性定理 `SetTheory.complete`。
  定理 46.1 含 `Σ¹₂`、`Π¹₂` 句子的情形：`ConservativeWithLaws` 和 `RelativeConsistencyWithLaws`（只有陈述），
  `Σ¹₂`、`Π¹₂` 句子是第 27 章的 `IsSigma12OrPi12Sentence`。证明要用定理 27.4 的可证性形式 `ZF ⊢ σ ↔ σ^𝐋`，
  第 27 章没有它；第 27 章的 `ConservativeSigma12` 用不上，因为 `Φ` 的句子推出 `σ` 的蕴含一般不是
  `sigma12Sentence` 或 `pi12Sentence` 的形状。
* 定理 46.2：`PAProvesThenACAProves` 和 `ACAConservativeOverPA`（只有陈述）。一阶算术的句子 `σ` 由
  Foundation 的 `toSecondOrder Empty 0` 读成二阶算术的句子，这个映射把每个构造换成同名的构造，不添集合变元，
  `𝗣𝗔⁻` 也是这样进入 `𝗭₂` 的；`ACA₀` 是第 28 章的 `AC.Ch28.ACA`。
* `Exercises`：习题 46.9 的解答。
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace AC.Ch46

/-- 定理 46.1 所用：句子 `φ` 是算术句子，即有有界公式 `ψ` 使 `φ` 是第 27 章的 `arithSentence ψ`。 -/
def IsArith (φ : SetTheorySentence) : Prop :=
  ∃ ψ : SetTheorySemisentence 3, ℬ[∈, ℒₛₑₜ].Closure ψ ∧ φ = Ch27.arithSentence ψ

section model

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- 定理 46.1 的证明所用：`w, a, p` 满足 `θ_ℕ(w) ∧ θ_+(a, w) ∧ θ_×(p, a, w)`。 -/
def IsStd (w a p : V) : Prop :=
  V ⊧/![w] Ch27.thetaNat ∧ V ⊧/![a, w] Ch27.thetaAdd ∧ V ⊧/![p, a, w] Ch27.thetaMul

/-- 定理 46.1 的证明所用（引理 27.3 第 2 条）：在 `𝗭𝗙` 的模型中恰有一组 `w, a, p` 满足 `IsStd`。
由可靠性定理把 `thetaNat_iff_nat`、`thetaAdd_unique`、`thetaMul_unique` 用在模型中。 -/
lemma exists_unique_std : ∃ w a p : V, IsStd w a p ∧
    ∀ w' a' p' : V, IsStd w' a' p' → w' = w ∧ a' = a ∧ p' = p := by
  have hN := models_of_provable (inferInstance : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙) Ch27.thetaNat_iff_nat
  have hA := models_of_provable (inferInstance : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙) Ch27.thetaAdd_unique
  have hM := models_of_provable (inferInstance : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙) Ch27.thetaMul_unique
  simp [models_iff] at hN hA hM
  have hω : Sec04.IsLeastInductive (ω : V) := (Ch27.isLeastInductive_iff ω).2 rfl
  obtain ⟨A, hAadd, hAu⟩ := hA ω hω
  obtain ⟨P, -, hPu⟩ := hM ω A hω hAadd
  refine ⟨ω, A, P, ⟨(hN ω).2 hω, (hAu A).2 rfl, (hPu P).2 rfl⟩, ?_⟩
  rintro w' a' p' ⟨hw', ha', hp'⟩
  obtain rfl : w' = ω := (Ch27.isLeastInductive_iff w').1 ((hN w').1 hw')
  obtain rfl : a' = A := (hAu a').1 ha'
  exact ⟨rfl, rfl, (hPu p').1 hp'⟩

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- 定理 46.1 的证明所用（定理 27.2 的证明中的一步）：`arithSentence ψ` 在 `𝗭𝗙` 的模型中成立，当且仅当
`ψ` 对唯一满足 `IsStd` 的那一组 `w, a, p` 成立。 -/
lemma models_arithSentence_iff {w a p : V} (hstd : IsStd w a p)
    (huniq : ∀ w' a' p' : V, IsStd w' a' p' → w' = w ∧ a' = a ∧ p' = p)
    (ψ : SetTheorySemisentence 3) :
    V↓[ℒₛₑₜ] ⊧ Ch27.arithSentence ψ ↔ V ⊧/![w, a, p] ψ := by
  simp only [Ch27.arithSentence, models_iff]
  simp
  constructor
  · rintro ⟨w', hw', a', ha', p', hp', h⟩
    obtain ⟨rfl, rfl, rfl⟩ := huniq w' a' p' ⟨hw', ha', hp'⟩
    exact h
  · intro h
    exact ⟨w, hstd.1, a, hstd.2.1, p, hstd.2.2, h⟩

/-- 定理 46.1 的证明所用：在 `𝗭𝗙` 的模型中，`arithSentence (ψ → χ)` 成立当且仅当 `arithSentence ψ` 推出
`arithSentence χ`。两个算术句子之间的蕴含本身不是 `arithSentence` 的形状，由自然数结构的唯一性，它与这个句子等价。 -/
lemma models_arithSentence_imp (ψ χ : SetTheorySemisentence 3) :
    V↓[ℒₛₑₜ] ⊧ Ch27.arithSentence (ψ 🡒 χ) ↔
      (V↓[ℒₛₑₜ] ⊧ Ch27.arithSentence ψ → V↓[ℒₛₑₜ] ⊧ Ch27.arithSentence χ) := by
  obtain ⟨w, a, p, hstd, huniq⟩ := exists_unique_std (V := V)
  rw [models_arithSentence_iff hstd huniq, models_arithSentence_iff hstd huniq,
    models_arithSentence_iff hstd huniq]
  simp

end model

/-- 定理 46.1 的证明所用：有限个算术句子 `s` 推出算术句子 `σ`，这在 `𝗭𝗙` 的每个模型中等价于一个算术句子
`arithSentence χ`，`χ` 是有界公式 `ψ₁ → ⋯ → ψₖ → ψ`。对 `s` 的元素个数归纳。 -/
lemma exists_arith_iff {Φ : Set SetTheorySentence} (hΦ : ∀ φ ∈ Φ, IsArith φ)
    {σ : SetTheorySentence} (hσ : IsArith σ) (s : Finset SetTheorySentence) (hs : ↑s ⊆ Φ) :
    ∃ χ : SetTheorySemisentence 3, ℬ[∈, ℒₛₑₜ].Closure χ ∧
      ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
        (V↓[ℒₛₑₜ] ⊧ Ch27.arithSentence χ ↔ ((∀ φ ∈ s, V↓[ℒₛₑₜ] ⊧ φ) → V↓[ℒₛₑₜ] ⊧ σ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨ψ, hψ, rfl⟩ := hσ
    exact ⟨ψ, hψ, fun V _ _ _ => by simp⟩
  | @insert φ s _ ih =>
    obtain ⟨χ, hχ, hequiv⟩ := ih (fun x hx => hs (Finset.mem_insert_of_mem hx))
    obtain ⟨ψ, hψ, rfl⟩ := hΦ φ (hs (Finset.mem_insert_self φ s))
    refine ⟨ψ 🡒 χ, (Ch27.closure_imp ψ χ).2 ⟨hψ, hχ⟩, fun V _ _ _ => ?_⟩
    rw [models_arithSentence_imp, hequiv V]
    simp only [Finset.mem_insert, forall_eq_or_imp]
    tauto

/-- 定理 46.1 第一句（算术句子）：设定理 27.3 成立（第 27 章只有陈述的 `ConservativeArithmetic`）。`Φ` 是
算术句子的集合，`σ` 是算术句子。如果 `𝗭𝗙𝗖 ∪ Φ` 证明 `σ`，那么 `𝗭𝗙 ∪ Φ` 证明 `σ`。 -/
theorem zf_proves_of_zfc_proves (hC : Ch27.ConservativeArithmetic) {Φ : Set SetTheorySentence}
    (hΦ : ∀ φ ∈ Φ, IsArith φ) {σ : SetTheorySentence} (hσ : IsArith σ) (h : 𝗭𝗙𝗖 ∪ Φ ⊢ σ) :
    𝗭𝗙 ∪ Φ ⊢ σ := by
  -- 证明只用到 `Φ` 的有限子集 `s`：`𝗭𝗙𝗖` 证明 `s` 的合取推出 `σ`。
  obtain ⟨⟨s, hs⟩, hsσ⟩ := Theory.compact_add_right h
  -- 这个蕴含在 `𝗭𝗙` 的每个模型中等价于算术句子 `arithSentence χ`。
  obtain ⟨χ, hχ, hequiv⟩ := exists_arith_iff hΦ hσ s hs
  have h1 : 𝗭𝗙𝗖 ⊢ Ch27.arithSentence χ :=
    SetTheory.complete _ _ fun (V : Type) _ _ _ => (hequiv V).2 (by
      simpa using models_of_provable (inferInstance : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖) hsσ)
  -- 定理 27.3：`𝗭𝗙` 也证明它。
  have h2 : 𝗭𝗙 ⊢ Ch27.arithSentence χ := Ch36.zfc_conservative_of_conservativeArithmetic hC χ hχ h1
  have h3 : 𝗭𝗙 ⊢ s.conj 🡒 σ :=
    SetTheory.complete _ _ fun (V : Type) _ _ _ => by
      simpa using (hequiv V).1 (models_of_provable (inferInstance : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙) h2)
  -- `s` 的句子都是 `𝗭𝗙 ∪ Φ` 的公理。
  have h4 : 𝗭𝗙 ∪ Φ ⊢ s.conj :=
    Entailment.FConj_iff_forall_provable.2 fun φ hφ => Entailment.by_axm (Or.inr (hs hφ))
  exact (Entailment.Axiomatized.weakening Set.subset_union_left h3) ⨀ h4

/-- 定理 46.1 第二句（算术句子）：设定理 27.3 成立，`Φ` 是算术句子的集合。如果 `𝗭𝗙 ∪ Φ` 相容，那么
`𝗭𝗙𝗖 ∪ Φ` 相容。由第一句，取 `σ` 为 `𝗭𝗙` 否定的算术句子 `arithSentence ⊥`。 -/
theorem consistent_zfc_of_consistent_zf (hC : Ch27.ConservativeArithmetic)
    {Φ : Set SetTheorySentence} (hΦ : ∀ φ ∈ Φ, IsArith φ) :
    Entailment.Consistent (𝗭𝗙 ∪ Φ) → Entailment.Consistent (𝗭𝗙𝗖 ∪ Φ) := by
  intro hzf
  by_contra hzfc
  rw [Entailment.not_consistent_iff_inconsistent] at hzfc
  -- `𝗭𝗙𝗖 ∪ Φ` 证明一切句子，也证明 `arithSentence ⊥`；由第一句，`𝗭𝗙 ∪ Φ` 也证明它。
  have h1 : 𝗭𝗙 ∪ Φ ⊢ Ch27.arithSentence ⊥ :=
    zf_proves_of_zfc_proves hC hΦ ⟨⊥, by simp, rfl⟩ (hzfc _)
  -- `𝗭𝗙` 否定 `arithSentence ⊥`：它在每个模型中都不成立。
  have h2 : 𝗭𝗙 ⊢ Ch27.arithSentence ⊥ 🡒 ⊥ :=
    SetTheory.complete _ _ fun (V : Type) _ _ _ => by simp [Ch27.arithSentence, models_iff]
  exact Entailment.consistent_iff_unprovable_bot.1 hzf
    ((Entailment.Axiomatized.weakening Set.subset_union_left h2) ⨀ h1)

/-- 定理 46.1 第一句的陈述（含 `Σ¹₂`、`Π¹₂` 句子）：`Φ` 的每个句子和 `σ` 都是算术句子（`IsArith`）或
`Σ¹₂`、`Π¹₂` 句子（第 27 章的 `IsSigma12OrPi12Sentence`）。如果 `𝗭𝗙𝗖 ∪ Φ` 证明 `σ`，那么 `𝗭𝗙 ∪ Φ` 证明 `σ`。
只有陈述，没有证明。 -/
def ConservativeWithLaws : Prop :=
  ∀ Φ : Set SetTheorySentence, (∀ φ ∈ Φ, IsArith φ ∨ Ch27.IsSigma12OrPi12Sentence φ) →
    ∀ σ : SetTheorySentence, (IsArith σ ∨ Ch27.IsSigma12OrPi12Sentence σ) →
      𝗭𝗙𝗖 ∪ Φ ⊢ σ → 𝗭𝗙 ∪ Φ ⊢ σ

/-- 定理 46.1 第二句的陈述（含 `Σ¹₂`、`Π¹₂` 句子）：`Φ` 的每个句子都是算术句子或 `Σ¹₂`、`Π¹₂` 句子。
如果 `𝗭𝗙 ∪ Φ` 相容，那么 `𝗭𝗙𝗖 ∪ Φ` 相容。只有陈述，没有证明。 -/
def RelativeConsistencyWithLaws : Prop :=
  ∀ Φ : Set SetTheorySentence, (∀ φ ∈ Φ, IsArith φ ∨ Ch27.IsSigma12OrPi12Sentence φ) →
    Entailment.Consistent (𝗭𝗙 ∪ Φ) → Entailment.Consistent (𝗭𝗙𝗖 ∪ Φ)

/-- 定理 46.2 由 PA 到 ACA₀：一阶算术的句子 `σ` 由 `𝗣𝗔` 证明时，它在二阶算术的语言中的读法由 `ACA` 证明。
只有陈述，没有证明。 -/
def PAProvesThenACAProves : Prop :=
  ∀ σ : FirstOrder.Sentence ℒₒᵣ,
    𝗣𝗔 ⊢ σ → Ch28.ACA ⊢ FirstOrder.Semiformula.toSecondOrder Empty 0 σ

/-- 定理 46.2 由 ACA₀ 到 PA：一阶算术的句子 `σ` 在二阶算术的语言中的读法由 `ACA` 证明时，`𝗣𝗔` 证明 `σ`。
只有陈述，没有证明。 -/
def ACAConservativeOverPA : Prop :=
  ∀ σ : FirstOrder.Sentence ℒₒᵣ,
    Ch28.ACA ⊢ FirstOrder.Semiformula.toSecondOrder Empty 0 σ → 𝗣𝗔 ⊢ σ

namespace Exercises

/-- 习题 46.9 第 1 题：`𝗭𝗙 ∪ Φ` 证明的句子，`𝗭𝗙𝗖 ∪ Φ` 也证明。对任何句子集合 `Φ` 和句子 `σ` 成立：
`𝗭𝗙𝗖` 是 `𝗭𝗙 ∪ 𝗔𝗖`，公理更多的理论证明的更多。 -/
theorem zfc_proves_of_zf_proves (Φ : Set SetTheorySentence) (σ : SetTheorySentence)
    (h : 𝗭𝗙 ∪ Φ ⊢ σ) : 𝗭𝗙𝗖 ∪ Φ ⊢ σ :=
  Entailment.Axiomatized.weakening (Set.union_subset_union_left Φ Set.subset_union_left) h

/-- 习题 46.9 第 2 题：如果 `𝗭𝗙𝗖 ∪ Φ` 相容，那么 `𝗭𝗙 ∪ Φ` 相容。公理更少的理论推出的矛盾，
公理更多的理论也推出。 -/
theorem consistent_zf_of_consistent_zfc (Φ : Set SetTheorySentence) :
    Entailment.Consistent (𝗭𝗙𝗖 ∪ Φ) → Entailment.Consistent (𝗭𝗙 ∪ Φ) := fun h =>
  h.of_subset (Set.union_subset_union_left Φ Set.subset_union_left)

end Exercises

end AC.Ch46
