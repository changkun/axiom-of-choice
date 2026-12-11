import Foundation.FirstOrder.LK.Completeness
import Foundation.FirstOrder.LK.Interpretation

/-!
# 第 0.1 节 一阶逻辑

本文件的陈述建立在数理逻辑库 Foundation（FormalizedFormalLogic）上：语言 `Language`，
句子 `Sentence L`，理论 `Theory L`（句子的集合），Foundation 的矢列演算中的可证性 `T ⊢ σ`，
相容 `Entailment.Consistent`，独立 `Entailment.Independent`，类型 `M` 上的结构
`Tarski.Structure L M`，句子在结构中成立 `M↓[L] ⊧ σ`，结构是理论的模型 `M↓[L] ⊧* T`。

Foundation 的形式系统不把等号算作逻辑符号。正文的逻辑有等号，结构总把它解释为相等。
这里照 Foundation 写 `𝗭𝗙` 的办法处理：语言带一个等号符号（`[L.Eq]`），理论证明等号的公理
`𝗘𝗤 L`（`[𝗘𝗤 L ⪯ T]`），模型把这个符号解释为相等（`[Tarski.Structure.Eq L M]`）。
可数语言写成 `[L.Encodable]`：对每个元数，给定这个元数的符号到自然数的一个编码。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。例如 Foundation 用超积证明紧致性定理，
再由紧致性定理得到完备性定理，可数语言的情形也走这条路。公理报告因此分不出
标注〔ZF〕的可数情形和标注〔超滤子引理〕的一般情形。
-/

namespace AC.Sec01

open FFL FFL.FirstOrder

universe u v w

variable {L : Language.{u}} [L.Eq]

/-! ### 可靠性定理 -/

/-- 定理 0.1.1 第一句：如果 `T ⊢ σ`，那么 `σ` 在 `T` 的每个模型中成立。
引用 Foundation 的可靠性定理 `Theory.Proof.sound`。对任何理论成立，不要求 `T` 证明等号的公理。 -/
theorem soundness (T : Theory L) (σ : Sentence L) (h : T ⊢ σ) :
    ∀ (M : Type v) [Nonempty M] [Tarski.Structure L M] [Tarski.Structure.Eq L M],
      M↓[L] ⊧* T → M↓[L] ⊧ σ :=
  fun M _ _ _ hM => consequence_iff.mp (Theory.Proof.sound h) M hM

/-- 定理 0.1.1 第二句：有模型的理论是相容的。
与正文一样由 `soundness` 得到：不相容的理论证明 `⊥`，而 `⊥` 在任何结构中都不成立。 -/
theorem consistent_of_model (T : Theory L) (M : Type v) [Nonempty M] [Tarski.Structure L M]
    [Tarski.Structure.Eq L M] (hM : M↓[L] ⊧* T) : Entailment.Consistent T := by
  refine Entailment.consistent_iff_unprovable_bot.mpr fun h => ?_
  have : M↓[L] ⊧ (⊥ : Sentence L) := soundness T ⊥ h M hM
  simp at this

/-! ### 完备性定理 -/

/-- 定理 0.1.2 第一种说法：可数语言中每个相容的理论都有模型。
引用 Foundation 的 `Theory.satisfiable_iff_consistent` 和 `satisfiable_iff_eq`；
Foundation 的证明对任意语言成立，没有用到可数的假设 `[L.Encodable]`。 -/
theorem completeness_countable [L.Encodable] (T : Theory L) [𝗘𝗤 L ⪯ T]
    (hT : Entailment.Consistent T) :
    ∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure L M) (_ : Tarski.Structure.Eq L M),
      M↓[L] ⊧* T :=
  satisfiable_iff_eq.mp (Theory.satisfiable_iff_consistent.mpr hT)

/-- 定理 0.1.2 第二种说法：在可数语言中，在 `T` 的每个模型中成立的句子可以由 `T` 证明。
引用 Foundation 的 `Theory.Proof.complete` 和 `consequence_iff_eq`。 -/
theorem provable_of_consequence_countable [L.Encodable] (T : Theory L) [𝗘𝗤 L ⪯ T]
    (σ : Sentence L)
    (h : ∀ (M : Type u) [Nonempty M] [Tarski.Structure L M] [Tarski.Structure.Eq L M],
      M↓[L] ⊧* T → M↓[L] ⊧ σ) :
    T ⊢ σ :=
  Theory.Proof.complete (consequence_iff_eq.mpr h)

/-- 定理 0.1.3 第一种说法：任意语言中每个相容的理论都有模型。
引用 Foundation 的 `Theory.satisfiable_iff_consistent` 和 `satisfiable_iff_eq`。 -/
theorem completeness (T : Theory L) [𝗘𝗤 L ⪯ T] (hT : Entailment.Consistent T) :
    ∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure L M) (_ : Tarski.Structure.Eq L M),
      M↓[L] ⊧* T :=
  satisfiable_iff_eq.mp (Theory.satisfiable_iff_consistent.mpr hT)

/-- 定理 0.1.3 第二种说法：在任意语言中，在 `T` 的每个模型中成立的句子可以由 `T` 证明。
引用 Foundation 的 `Theory.Proof.complete` 和 `consequence_iff_eq`。 -/
theorem provable_of_consequence (T : Theory L) [𝗘𝗤 L ⪯ T] (σ : Sentence L)
    (h : ∀ (M : Type u) [Nonempty M] [Tarski.Structure L M] [Tarski.Structure.Eq L M],
      M↓[L] ⊧* T → M↓[L] ⊧ σ) :
    T ⊢ σ :=
  Theory.Proof.complete (consequence_iff_eq.mpr h)

/-! ### 紧致性定理 -/

/-- 定理 0.1.4 和定理 0.1.5 的证明用到：一个有模型的理论连同等号的公理，在语言所在的那一层
也有模型。模型可以在任何一层，由可靠性定理和 Foundation 的完备性定理换到语言所在的一层。 -/
private lemma satisfiable_union_eq_of_model (T₀ : Theory L)
    (h : ∃ (M : Type v) (_ : Nonempty M) (_ : Tarski.Structure L M)
      (_ : Tarski.Structure.Eq L M), M↓[L] ⊧* T₀) :
    Satisfiable (T₀ ∪ 𝗘𝗤 L) := by
  obtain ⟨M, _, _, _, hM⟩ := h
  have hsat : Semantics.Satisfiable (Tarski.Struc.{v, u} L) (T₀ ∪ 𝗘𝗤 L) := by
    refine satisfiable_intro M ⟨fun σ hσ => ?_⟩
    rcases hσ with hσT | hσE
    · exact hM.models_set hσT
    · exact (Tarski.Structure.Eq.models_eqAxiom' L M).models_set hσE
  exact Theory.small_satisfiable_of_consistent (Theory.consistent_of_satisfiable hsat)

/-- 定理 0.1.4 和定理 0.1.5 的证明用到：每个有限子集都有模型的理论有模型。
引用 Foundation 的紧致性定理 `compact`（用超积证明）和 `satisfiable_iff_eq`。 -/
private lemma model_of_finite_models (T : Theory L)
    (h : ∀ T₀ : Finset (Sentence L), ↑T₀ ⊆ T →
      ∃ (M : Type v) (_ : Nonempty M) (_ : Tarski.Structure L M) (_ : Tarski.Structure.Eq L M),
        M↓[L] ⊧* (T₀ : Theory L)) :
    ∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure L M) (_ : Tarski.Structure.Eq L M),
      M↓[L] ⊧* T := by
  classical
  -- 把 Foundation 的紧致性定理用于 `T` 连同等号的公理。
  have hsat : Satisfiable (T ∪ 𝗘𝗤 L) := by
    refine compact.mpr fun U hU => ?_
    -- `U` 中属于 `T` 的句子组成 `T` 的一个有限子集，它有模型。
    have hU₀ := satisfiable_union_eq_of_model (↑(U.filter (· ∈ T)) : Theory L)
      (h (U.filter (· ∈ T)) (by intro σ hσ; simp at hσ; exact hσ.2))
    refine Semantics.Satisfiable.of_subset hU₀ fun σ hσ => ?_
    rcases hU hσ with hσT | hσE
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hσ, hσT⟩))
    · exact Or.inr hσE
  obtain ⟨M, _, _, _, hM⟩ := satisfiable_iff_eq.mp hsat
  exact ⟨M, inferInstance, inferInstance, inferInstance, models_of_ss hM Set.subset_union_left⟩

/-- 定理 0.1.4：可数语言中的理论，如果每个有限子集都有模型，那么它有模型。
有限子集的模型可以在任何一层（`Type v`），得到的模型在语言所在的一层（`Type u`）。
引用 Foundation 的紧致性定理 `compact`（用超积证明）；可数的假设 `[L.Encodable]` 没有用到。 -/
theorem compactness_countable [L.Encodable] (T : Theory L)
    (h : ∀ T₀ : Finset (Sentence L), ↑T₀ ⊆ T →
      ∃ (M : Type v) (_ : Nonempty M) (_ : Tarski.Structure L M) (_ : Tarski.Structure.Eq L M),
        M↓[L] ⊧* (T₀ : Theory L)) :
    ∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure L M) (_ : Tarski.Structure.Eq L M),
      M↓[L] ⊧* T :=
  model_of_finite_models T h

/-- 定理 0.1.5：任意语言中的理论，如果每个有限子集都有模型，那么它有模型。
有限子集的模型可以在任何一层（`Type v`），得到的模型在语言所在的一层（`Type u`）。
引用 Foundation 的紧致性定理 `compact`（用超积证明）。 -/
theorem compactness (T : Theory L)
    (h : ∀ T₀ : Finset (Sentence L), ↑T₀ ⊆ T →
      ∃ (M : Type v) (_ : Nonempty M) (_ : Tarski.Structure L M) (_ : Tarski.Structure.Eq L M),
        M↓[L] ⊧* (T₀ : Theory L)) :
    ∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure L M) (_ : Tarski.Structure.Eq L M),
      M↓[L] ⊧* T :=
  model_of_finite_models T h

/-! ### 独立性 -/

/-- 定理 0.1.6 第 1 条：如果 `T` 有一个模型使 `σ` 成立，又有一个模型使 `¬σ` 成立，
那么 `σ` 独立于 `T`。两个模型可以在不同的层。证明与正文相同，用 `soundness`。 -/
theorem independent_of_models (T : Theory L) (σ : Sentence L)
    (hσ : ∃ (M : Type v) (_ : Nonempty M) (_ : Tarski.Structure L M)
      (_ : Tarski.Structure.Eq L M), M↓[L] ⊧* T ∧ M↓[L] ⊧ σ)
    (hnσ : ∃ (N : Type w) (_ : Nonempty N) (_ : Tarski.Structure L N)
      (_ : Tarski.Structure.Eq L N), N↓[L] ⊧* T ∧ N↓[L] ⊧ ∼σ) :
    Entailment.Independent T σ := by
  obtain ⟨M, _, _, _, hM, hMσ⟩ := hσ
  obtain ⟨N, _, _, _, hN, hNσ⟩ := hnσ
  constructor
  · -- 如果 `T ⊢ σ`，那么 `σ` 在 `N` 中成立，而 `¬σ` 在 `N` 中成立。
    intro h
    have : N↓[L] ⊧ σ := soundness T σ h N hN
    simp_all
  · -- 如果 `T ⊢ ¬σ`，那么 `¬σ` 在 `M` 中成立，而 `σ` 在 `M` 中成立。
    intro h
    have : M↓[L] ⊧ ∼σ := soundness T (∼σ) h M hM
    simp_all

/-- 定理 0.1.6 第 2 条：如果语言可数，并且 `σ` 独立于 `T`，那么 `T` 有一个模型使 `σ` 成立，
又有一个模型使 `¬σ` 成立。证明与正文相同：`T + ¬σ` 和 `T + σ` 都相容，
由 `completeness_countable` 各有一个模型。 -/
theorem models_of_independent [L.Encodable] (T : Theory L) [𝗘𝗤 L ⪯ T] (σ : Sentence L)
    (h : Entailment.Independent T σ) :
    (∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure L M)
      (_ : Tarski.Structure.Eq L M), M↓[L] ⊧* T ∧ M↓[L] ⊧ σ) ∧
    (∃ (N : Type u) (_ : Nonempty N) (_ : Tarski.Structure L N)
      (_ : Tarski.Structure.Eq L N), N↓[L] ⊧* T ∧ N↓[L] ⊧ ∼σ) := by
  -- 给 `T` 加一个句子，所得的理论仍然证明等号的公理。
  have hEq : ∀ τ : Sentence L, 𝗘𝗤 L ⪯ insert τ T := fun τ =>
    Entailment.WeakerThan.trans inferInstance
      (Theory.Proof.weakerThan_of_le (Set.subset_insert τ T))
  obtain ⟨hnp, hnn⟩ := h
  -- 由 `T ⊬ ¬σ` 得 `T + σ` 相容，由 `T ⊬ σ` 得 `T + ¬σ` 相容。
  have hcσ : Entailment.Consistent (insert σ T) := by
    have h' := Entailment.unprovable_iff_consistent_adjoin.mp hnn
    rwa [show ∼∼σ = σ by simp] at h'
  have hcnσ : Entailment.Consistent (insert (∼σ) T) :=
    Entailment.unprovable_iff_consistent_adjoin.mp hnp
  have := hEq σ
  have := hEq (∼σ)
  obtain ⟨M, _, _, _, hM⟩ := completeness_countable (insert σ T) hcσ
  obtain ⟨N, _, _, _, hN⟩ := completeness_countable (insert (∼σ) T) hcnσ
  rw [Semantics.ModelsSet.insert_iff] at hM hN
  exact ⟨⟨M, inferInstance, inferInstance, inferInstance, hM.2, hM.1⟩,
    ⟨N, inferInstance, inferInstance, inferInstance, hN.2, hN.1⟩⟩

/-! ### 定义性扩张 -/

/-- 定义 0.1.10 的新符号 `R`：只有一个 `n` 元关系符号、没有函数符号的语言。 -/
def RelSymbol (n : ℕ) : Language.{u} where
  Func _ := PEmpty
  Rel k := ULift (PLift (k = n))

/-- 定义 0.1.10 的新符号 `F`：只有一个 `n` 元函数符号、没有关系符号的语言；`n = 0` 时是常元。 -/
def FuncSymbol (n : ℕ) : Language.{u} where
  Func k := ULift (PLift (k = n))
  Rel _ := PEmpty

/-! 定理 0.1.7 第 1 条，与正文相同：`T` 的每个模型在同一个论域上扩张为 `T'` 的模型。 -/

section conservative

variable {S : Language.{u}}

/-- 定理 0.1.7 的证明用到：`L.add S` 的结构把等号解释为相等时，它在 `L` 上的部分也如此。 -/
private lemma eq_lMap_add₁ {M : Type*} [Nonempty M] (s : Tarski.Structure (L.add S) M)
    [Tarski.Structure.Eq (L.add S) M] :
    @Tarski.Structure.Eq L M (s.lMap (Language.Hom.add₁ L S)) _ := by
  let _ : Tarski.Structure L M := s.lMap (Language.Hom.add₁ L S)
  exact ⟨fun a b => by simp [Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq]⟩

omit [L.Eq] in
/-- 定理 0.1.7 的证明用到：`T'` 含有 `T` 的句子时，`T'` 的模型在 `L` 上的部分是 `T` 的模型。 -/
private lemma reduct_models (T : Theory L) (T' : Theory (L.add S))
    (hsub : T.lMap (Language.Hom.add₁ L S) ⊆ T') {N : Type*} [Nonempty N]
    (sN : Tarski.Structure (L.add S) N) (hN : sN.toStruc ⊧* T') :
    (sN.lMap (Language.Hom.add₁ L S)).toStruc ⊧* T :=
  ⟨fun _ hτ => Semiformula.models_lMap.mp (hN.models_set (hsub (Set.mem_image_of_mem _ hτ)))⟩

/-- 定理 0.1.7 第 1 条的证明：如果 `T` 的每个模型都扩张为 `T'` 的模型，那么 `T'` 与 `T`
证明的 `L` 的句子相同。一个方向用 `T'` 的可靠性和 `T` 的完备性（定理 0.1.2），
另一个方向用 `T` 的可靠性和 `T'` 的完备性。 -/
private lemma conservative_of_expansion [L.Encodable] (T : Theory L) [𝗘𝗤 L ⪯ T]
    (T' : Theory (L.add S)) [𝗘𝗤 (L.add S) ⪯ T']
    (hsub : T.lMap (Language.Hom.add₁ L S) ⊆ T')
    (hexp : ∀ (M : Type u) [Nonempty M] (s : Tarski.Structure L M) [Tarski.Structure.Eq L M],
      s.toStruc ⊧* T → ∃ s' : Tarski.Structure (L.add S) M,
        s'.lMap (Language.Hom.add₁ L S) = s ∧ @Tarski.Structure.Eq _ M s' _ ∧ s'.toStruc ⊧* T')
    (σ : Sentence L) :
    T' ⊢ Semiformula.lMap (Language.Hom.add₁ L S) σ ↔ T ⊢ σ := by
  constructor
  · intro h
    refine provable_of_consequence_countable T σ fun M _ s _ hM => ?_
    obtain ⟨s', rfl, hEq, hM'⟩ := hexp M s hM
    exact Semiformula.models_lMap.mp (@soundness _ _ _ _ h M _ s' hEq hM')
  · intro h
    refine provable_of_consequence T' _ fun N _ sN _ hN => ?_
    exact Semiformula.models_lMap.mpr
      (@soundness _ _ _ _ h N _ (sN.lMap _) (eq_lMap_add₁ sN) (reduct_models T T' hsub sN hN))

omit [L.Eq] in
/-- 定理 0.1.7 第 1 条的证明：与 `T` 证明相同的 `L` 的句子的理论，相容当且仅当 `T` 相容。 -/
private lemma consistent_iff_of_conservative {T : Theory L} {T' : Theory (L.add S)}
    (h : ∀ σ : Sentence L, T' ⊢ Semiformula.lMap (Language.Hom.add₁ L S) σ ↔ T ⊢ σ) :
    Entailment.Consistent T' ↔ Entailment.Consistent T := by
  have hbot := h ⊥
  simp only [LogicalConnective.HomClass.map_bot] at hbot
  rw [Entailment.consistent_iff_unprovable_bot, Entailment.consistent_iff_unprovable_bot]
  exact not_congr hbot

end conservative

/-- 定理 0.1.7 的证明用到：`L` 的结构的扩张，新的关系符号解释为 `φ` 定义的关系。 -/
private abbrev expandRel (n : ℕ) {M : Type*} (s : Tarski.Structure L M) (φ : Semisentence L n) :
    Tarski.Structure (L.add (RelSymbol.{u} n)) M where
  func := fun _ f v => match f with
    | Sum.inl f => s.func f v
  rel := fun _ r v => match r with
    | Sum.inl r => s.rel r v
    | Sum.inr ⟨⟨h⟩⟩ => Semiformula.Eval (s := s) (fun i => v (Fin.cast h.symm i)) Empty.elim φ

/-- 定理 0.1.7 的证明用到：扩张 `expandRel` 把等号解释为相等。 -/
private lemma expandRel_eq (n : ℕ) {M : Type*} [Nonempty M] (s : Tarski.Structure L M)
    [Tarski.Structure.Eq L M] (φ : Semisentence L n) :
    @Tarski.Structure.Eq _ M (expandRel n s φ) _ := by
  let _ : Tarski.Structure (L.add (RelSymbol.{u} n)) M := expandRel n s φ
  refine ⟨fun a b => ?_⟩
  have := Tarski.Structure.Eq.eq (L := L) a b
  simp only [Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq] at this ⊢
  exact this

/-- 定理 0.1.7 的证明用到：`T` 的模型的扩张 `expandRel` 是加入关系符号所得理论的模型。 -/
private lemma expandRel_models (T : Theory L) (n : ℕ) {M : Type*} [Nonempty M]
    (s : Tarski.Structure L M) [Tarski.Structure.Eq L M] (φ : Semisentence L n)
    (hM : s.toStruc ⊧* T) :
    (expandRel n s φ).toStruc ⊧* insert (∀¹* (Semiformula.rel
      ((Language.Hom.add₂ L (RelSymbol.{u} n)).rel ⟨⟨rfl⟩⟩) (fun i => #i) 🡘
        Semiformula.lMap (Language.Hom.add₁ L (RelSymbol.{u} n)) φ))
      (T.lMap (Language.Hom.add₁ L (RelSymbol.{u} n)) ∪ 𝗘𝗤 _) := by
  let _ : Tarski.Structure (L.add (RelSymbol.{u} n)) M := expandRel n s φ
  have := expandRel_eq n s φ
  refine ⟨fun τ hτ => ?_⟩
  rcases hτ with rfl | ⟨τ₀, hτ₀, rfl⟩ | hτ
  · simp [models_iff, Semiformula.eval_lMap, Function.comp_def]
    exact fun _ => Iff.rfl
  · exact Semiformula.models_lMap.mpr (hM.models_set hτ₀)
  · exact (Tarski.Structure.Eq.models_eqAxiom' _ M).models_set hτ

/-- 定理 0.1.7 的证明用到：`L` 的结构的扩张，新的函数符号在 `v` 处的值是使 `ψ(v, y)` 成立的
一个 `y`，用 Lean 的 `Classical.epsilon` 取出；在 `T` 的模型中这样的 `y` 唯一。 -/
private noncomputable abbrev expandFunc (n : ℕ) {M : Type*} [Nonempty M]
    (s : Tarski.Structure L M) (ψ : Semisentence L (n + 1)) :
    Tarski.Structure (L.add (FuncSymbol.{u} n)) M where
  func := fun _ f v => match f with
    | Sum.inl f => s.func f v
    | Sum.inr ⟨⟨h⟩⟩ => Classical.epsilon fun y =>
        Semiformula.Eval (s := s) (y :> fun i => v (Fin.cast h.symm i)) Empty.elim ψ
  rel := fun _ r v => match r with
    | Sum.inl r => s.rel r v

/-- 定理 0.1.7 的证明用到：扩张 `expandFunc` 把等号解释为相等。 -/
private lemma expandFunc_eq (n : ℕ) {M : Type*} [Nonempty M] (s : Tarski.Structure L M)
    [Tarski.Structure.Eq L M] (ψ : Semisentence L (n + 1)) :
    @Tarski.Structure.Eq _ M (expandFunc n s ψ) _ := by
  let _ : Tarski.Structure (L.add (FuncSymbol.{u} n)) M := expandFunc n s ψ
  refine ⟨fun a b => ?_⟩
  have := Tarski.Structure.Eq.eq (L := L) a b
  simp only [Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq] at this ⊢
  exact this

/-- 定理 0.1.7 的证明用到：`T` 的模型的扩张 `expandFunc` 是加入函数符号所得理论的模型；
定义公理成立，因为 `T ⊢ ∀ x̄ ∃! y ψ`。 -/
private lemma expandFunc_models (T : Theory L) (n : ℕ) {M : Type u} [Nonempty M]
    (s : Tarski.Structure L M) [Tarski.Structure.Eq L M] (ψ : Semisentence L (n + 1))
    (hψ : T ⊢ ∀¹* (∃¹! ψ)) (hM : s.toStruc ⊧* T) :
    (expandFunc n s ψ).toStruc ⊧* insert (∀¹* (Semiformula.lMap
      (Language.Hom.add₁ L (FuncSymbol.{u} n)) ψ).subst
        (Semiterm.func ((Language.Hom.add₂ L (FuncSymbol.{u} n)).func ⟨⟨rfl⟩⟩) (fun i => #i) :>
          fun i => #i))
      (T.lMap (Language.Hom.add₁ L (FuncSymbol.{u} n)) ∪ 𝗘𝗤 _) := by
  let _ : Tarski.Structure (L.add (FuncSymbol.{u} n)) M := expandFunc n s ψ
  have := expandFunc_eq n s ψ
  have hex : ∀ v : Fin n → M, ∃ y, Semiformula.Eval (s := s) (y :> v) Empty.elim ψ := by
    have := soundness T _ hψ M hM
    simp [models_iff] at this
    exact fun v => (this v).exists
  refine ⟨fun τ hτ => ?_⟩
  rcases hτ with rfl | ⟨τ₀, hτ₀, rfl⟩ | hτ
  · simp [models_iff, Semiformula.eval_lMap, Function.comp_def]
    intro e
    refine Semiformula.Eval.of_eq (Classical.epsilon_spec (hex e)) ?_ rfl
    funext x
    cases x using Fin.cases <;> rfl
  · exact Semiformula.models_lMap.mpr (hM.models_set hτ₀)
  · exact (Tarski.Structure.Eq.models_eqAxiom' _ M).models_set hτ

/-! 定理 0.1.7 第 2 条用 Foundation 的 `DirectTranslation`：它先用新的约束变元给每个子项命名，
再把每个原子公式换成它的符号所对应的公式。下面先证明这种译法不改变自由变元。 -/

section freeVariables

variable {L₀ : Language} {ξ : Type*} [DecidableEq ξ]

omit [L.Eq] in
/-- 定理 0.1.7 第 2 条的证明用到：有限多个公式的合取的自由变元。 -/
private lemma fvar?_conj {n k : ℕ} (v : Fin k → Semiformula L₀ ξ n) (x : ξ) :
    (Matrix.conj v).FVar? x ↔ ∃ i, (v i).FVar? x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Matrix.cons_head_tail v, Matrix.conj_cons, Semiformula.fvar?_and, ih]
    constructor
    · rintro (h | ⟨i, h⟩)
      · exact ⟨0, h⟩
      · exact ⟨i.succ, h⟩
    · rintro ⟨i, h⟩
      cases i using Fin.cases with
      | zero => exact Or.inl h
      | succ i => exact Or.inr ⟨i, h⟩

omit [L.Eq] in
/-- 定理 0.1.7 第 2 条的证明用到：全称量词不改变自由变元。 -/
private lemma fvar?_allItr {n : ℕ} : ∀ {k : ℕ} (φ : Semiformula L₀ ξ (n + k)) (x : ξ),
    (∀¹^[k] φ).FVar? x ↔ φ.FVar? x
  | 0, _, _ => by simp
  | k + 1, φ, x => by rw [allItr_succ, fvar?_allItr, Semiformula.fvar?_all]

omit [L.Eq] in
/-- 定理 0.1.7 第 2 条的证明用到：蕴含式的自由变元。 -/
private lemma fvar?_imp {n : ℕ} (φ ψ : Semiformula L₀ ξ n) (x : ξ) :
    (φ 🡒 ψ).FVar? x ↔ φ.FVar? x ∨ ψ.FVar? x := by
  simp [Semiformula.FVar?, Semiformula.freeVariables_imp]

omit [L.Eq] in
/-- 定理 0.1.7 第 2 条的证明用到：把运算用于没有自由变元的项，所得公式没有自由变元。 -/
private lemma not_fvar?_operator {n k : ℕ} (o : Semiformula.Operator L₀ k)
    (v : Fin k → Semiterm L₀ ξ n) {x : ξ} (hv : ∀ i, ¬(v i).FVar? x) :
    ¬(o.operator v).FVar? x := fun h => by
  rcases Semiformula.fvar?_rew h with ⟨i, hi⟩ | ⟨z, hz, _⟩
  · exact hv i (by simpa using hi)
  · simp [Semiformula.FVar?] at hz

omit [L.Eq] in
/-- 定理 0.1.7 第 2 条的证明用到：保持每个自由变元的改写保持项的自由变元。 -/
private lemma fvar?_rew_term {n₁ n₂ : ℕ} {ω : Rew L₀ ξ n₁ ξ n₂} (hω : ∀ z, ω &z = &z) :
    ∀ {t : Semiterm L₀ ξ n₁} {x : ξ}, t.FVar? x → (ω t).FVar? x
  | #_, _, h => by simp at h
  | &_, _, h => by simp at h; subst h; simp [hω]
  | .func _ v, _, h => by
    simp only [Semiterm.fvar?_func, Rew.func] at h ⊢
    obtain ⟨i, hi⟩ := h
    exact ⟨i, fvar?_rew_term hω hi⟩

omit [L.Eq] in
/-- 定理 0.1.7 第 2 条的证明用到：保持每个自由变元的改写保持公式的自由变元。 -/
private lemma fvar?_rew_of_fvar? {n₁ : ℕ} (φ : Semiformula L₀ ξ n₁) :
    ∀ {n₂ : ℕ} {ω : Rew L₀ ξ n₁ ξ n₂}, (∀ z, ω &z = &z) →
      ∀ {x : ξ}, φ.FVar? x → (ω ▹ φ).FVar? x := by
  induction φ using Semiformula.rec' with
  | hverum => simp
  | hfalsum => simp
  | hrel r v =>
    intro n₂ ω hω x h
    simp only [Semiformula.fvar?_rel, Semiformula.rew_rel] at h ⊢
    obtain ⟨i, hi⟩ := h
    exact ⟨i, fvar?_rew_term hω hi⟩
  | hnrel r v =>
    intro n₂ ω hω x h
    simp only [Semiformula.fvar?_nrel, Semiformula.rew_nrel] at h ⊢
    obtain ⟨i, hi⟩ := h
    exact ⟨i, fvar?_rew_term hω hi⟩
  | hand φ ψ ihφ ihψ =>
    intro n₂ ω hω x h
    simp only [Semiformula.fvar?_and, LogicalConnective.HomClass.map_and] at h ⊢
    exact h.imp (ihφ hω) (ihψ hω)
  | hor φ ψ ihφ ihψ =>
    intro n₂ ω hω x h
    simp only [Semiformula.fvar?_or, LogicalConnective.HomClass.map_or] at h ⊢
    exact h.imp (ihφ hω) (ihψ hω)
  | hall φ ih =>
    intro n₂ ω hω x h
    simp only [Semiformula.fvar?_all, Rewriting.app_all] at h ⊢
    exact ih (by intro z; simp [hω]) h
  | hexs φ ih =>
    intro n₂ ω hω x h
    simp only [Semiformula.fvar?_exs, Rewriting.app_exs] at h ⊢
    exact ih (by intro z; simp [hω]) h

omit [L.Eq] in
/-- 定理 0.1.7 第 2 条的证明用到：保持每个自由变元、把约束变元换成没有自由变元的项的改写，
恰好保持公式的自由变元。 -/
private lemma fvar?_rew_iff {n₁ n₂ : ℕ} {ω : Rew L₀ ξ n₁ ξ n₂} (hω : ∀ z, ω &z = &z)
    (hb : ∀ i x, ¬(ω #i).FVar? x) (φ : Semiformula L₀ ξ n₁) (x : ξ) :
    (ω ▹ φ).FVar? x ↔ φ.FVar? x := by
  refine ⟨fun h => ?_, fvar?_rew_of_fvar? φ hω⟩
  rcases Semiformula.fvar?_rew h with ⟨i, hi⟩ | ⟨z, hz, hzx⟩
  · exact absurd hi (hb i x)
  · rw [hω] at hzx
    simp at hzx
    exact hzx ▸ hz

variable {L₂ : Language} [L₂.Eq] {T : Theory L} [𝗘𝗤 L ⪯ T] (π : DirectTranslation T L₂)

/-- 定理 0.1.7 第 2 条的证明用到：说"一个新的约束变元等于项 `t`"的公式 `π.varEqual t`
与 `t` 的自由变元相同。 -/
private lemma fvar?_varEqual {n : ℕ} (t : Semiterm L₂ ξ n) (x : ξ) :
    (π.varEqual t).FVar? x ↔ t.FVar? x := by
  match t with
  | #y => simp [DirectTranslation.varEqual, Semiformula.Operator.operator,
      Semiformula.Operator.Eq.sentence_eq]
  | &y => simp [DirectTranslation.varEqual, Semiformula.Operator.operator,
      Semiformula.Operator.Eq.sentence_eq]
  | .func (arity := k) f v =>
    have hsub : ∀ i, (Rew.subst (#(i.addCast (n + 1)) :> fun j ↦ #((j.addNat 1).addNat k)) ▹
        π.varEqual (v i)).FVar? x ↔ (v i).FVar? x := fun i =>
      (fvar?_rew_iff (by simp) (fun j y => by cases j using Fin.cases <;> simp) _ x).trans
        (fvar?_varEqual (v i) x)
    simp only [DirectTranslation.varEqual, fvar?_allItr, fvar?_imp, fvar?_conj,
      Semiformula.fvar?_and, Semiterm.fvar?_func]
    constructor
    · rintro (⟨i, hd | hs⟩ | hf)
      · exact absurd hd (not_fvar?_operator _ _ fun j => by cases j using Fin.cases <;> simp)
      · exact ⟨i, (hsub i).mp hs⟩
      · exact absurd hf (not_fvar?_operator _ _ fun j => by cases j using Fin.cases <;> simp)
    · rintro ⟨i, hi⟩
      exact Or.inl ⟨i, Or.inr ((hsub i).mpr hi)⟩

/-- 定理 0.1.7 第 2 条的证明用到：原子公式的译文与它的各项的自由变元相同。 -/
private lemma fvar?_translateRel {n k : ℕ} (r : L₂.Rel k) (v : Fin k → Semiterm L₂ ξ n)
    (x : ξ) : (π.translateRel r v).FVar? x ↔ ∃ i, (v i).FVar? x := by
  have hsub : ∀ i, (Rew.subst (#(i.addCast n) :> fun j ↦ #(j.addNat k)) ▹
      π.varEqual (v i)).FVar? x ↔ (v i).FVar? x := fun i =>
    (fvar?_rew_iff (by simp) (fun j y => by cases j using Fin.cases <;> simp) _ x).trans
      (fvar?_varEqual π (v i) x)
  simp only [DirectTranslation.translateRel, fvar?_allItr, fvar?_imp, fvar?_conj,
    Semiformula.fvar?_and]
  constructor
  · rintro (⟨i, hd | hs⟩ | hf)
    · exact absurd hd (not_fvar?_operator _ _ fun j => by cases j using Fin.cases <;> simp)
    · exact ⟨i, (hsub i).mp hs⟩
    · exact absurd hf (not_fvar?_operator _ _ fun j => by simp)
  · rintro ⟨i, hi⟩
    exact Or.inl ⟨i, Or.inr ((hsub i).mpr hi)⟩

/-- 定理 0.1.7 第 2 条的证明用到：公式的译文与公式的自由变元相同（逐个变元）。 -/
private lemma fvar?_translate {n : ℕ} (φ : Semiformula L₂ ξ n) (x : ξ) :
    (π.translate φ).FVar? x ↔ φ.FVar? x := by
  match φ with
  | .rel R v =>
    rw [DirectTranslation.translate_rel, fvar?_translateRel, Semiformula.fvar?_rel]
  | .nrel R v =>
    rw [DirectTranslation.translate_nrel, Semiformula.fvar?_nrel, ← fvar?_translateRel π R v x]
    simp [Semiformula.FVar?]
  | ⊤ => simp
  | ⊥ => simp
  | φ ⋏ ψ => simp [fvar?_translate φ, fvar?_translate ψ]
  | φ ⋎ ψ => simp [fvar?_translate φ, fvar?_translate ψ]
  | ∀¹ φ =>
    rw [DirectTranslation.translate_all, Semiformula.fvar?_all, ← fvar?_translate φ x]
    simp only [DirectTranslation.fal, ball, Semiformula.fvar?_all, fvar?_imp]
    exact or_iff_right (not_fvar?_operator _ _ fun j => by cases j using Fin.cases <;> simp)
  | ∃¹ φ =>
    rw [DirectTranslation.translate_ex, Semiformula.fvar?_exs, ← fvar?_translate φ x]
    simp only [DirectTranslation.exs, bexs, Semiformula.fvar?_exs, Semiformula.fvar?_and]
    exact or_iff_right (not_fvar?_operator _ _ fun j => by cases j using Fin.cases <;> simp)

/-- 定理 0.1.7 第 2 条的证明用到：公式的译文与公式的自由变元相同。 -/
private lemma freeVariables_translate {n : ℕ} (φ : Semiformula L₂ ξ n) :
    (π.translate φ).freeVariables = φ.freeVariables :=
  Finset.ext fun x => fvar?_translate π φ x

end freeVariables

section translation

variable {S : Language.{u}}

/-- 定理 0.1.7 第 2 条的证明用到：`L.add S` 到 `L` 的译法，保留 `L` 的符号，把 `S` 的每个符号
换成给定的 `L` 的公式；函数符号的公式要由 `T` 证明定义了一个函数。论域是全体（`⊤`）。 -/
private def extTrln (T : Theory L) [𝗘𝗤 L ⪯ T]
    (relS : ∀ {k}, S.Rel k → Semiformula.Operator L k)
    (funcS : ∀ {k}, S.Func k → Semiformula.Operator L (k + 1))
    (hfunc : ∀ {k} (f : S.Func k) (M : Type u) [Nonempty M] [Tarski.Structure L M]
      [Tarski.Structure.Eq L M], M↓[L] ⊧* T → ∀ v : Fin k → M, ∃! y, (funcS f).val (y :> v)) :
    DirectTranslation T (L.add S) where
  domain := ⟨⊤⟩
  rel := fun r => match r with
    | Sum.inl r => ⟨Semiformula.rel r (#·)⟩
    | Sum.inr r => relS r
  func := fun f => match f with
    | Sum.inl f => ⟨“z. z = !!(Semiterm.func f (#·.succ))”⟩
    | Sum.inr f => funcS f
  domain_nonempty := by
    apply Theory.Proof.complete_on_eq_models.{_, 0}
    intro M _ _ _ _
    simp [models_iff, Semiformula.Operator.val]
  func_defined {k} f := by
    apply Theory.Proof.complete_on_eq_models.{_, 0}
    intro M _ _ _ hM
    match f with
    | Sum.inl f =>
      simp [models_iff, Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq,
        Matrix.comp_vecCons', Matrix.constant_eq_singleton, Function.comp_def]
    | Sum.inr f =>
      simp [models_iff, Semiformula.Operator.val, Matrix.constant_eq_singleton,
        Function.comp_def]
      exact hfunc f M hM
  preserve_eq := by
    apply Theory.Proof.complete_on_eq_models.{_, 0}
    intro M _ _ _ _
    simp [models_iff, Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq]

variable (T : Theory L) [𝗘𝗤 L ⪯ T]
    (relS : ∀ {k}, S.Rel k → Semiformula.Operator L k)
    (funcS : ∀ {k}, S.Func k → Semiformula.Operator L (k + 1))
    (hfunc : ∀ {k} (f : S.Func k) (M : Type u) [Nonempty M] [Tarski.Structure L M]
      [Tarski.Structure.Eq L M], M↓[L] ⊧* T → ∀ v : Fin k → M, ∃! y, (funcS f).val (y :> v))
    {N : Type*} [Nonempty N] [sL : Tarski.Structure L N] [sN : Tarski.Structure (L.add S) N]
    [Tarski.Structure.Eq L N] [Tarski.Structure.Eq (L.add S) N] [N↓[L] ⊧* T]

omit sN [Nonempty N] [Tarski.Structure.Eq L N] [Tarski.Structure.Eq (L.add S) N] [N↓[L] ⊧* T] in
/-- 定理 0.1.7 第 2 条的证明用到：每个元素都在译法 `extTrln` 的论域中。 -/
@[simp] private lemma extTrln_dom (x : N) : (extTrln T relS funcS hfunc).Dom x := by
  simp [DirectTranslation.dom_iff, extTrln, Semiformula.Operator.val]

open DirectTranslation in
/-- 定理 0.1.7 第 2 条的证明用到：设 `L.add S` 的结构 `N` 把 `S` 的每个函数符号解释为它的公式
所定义的函数，在 `L` 上的部分是 `sL`。项在 `N` 中的值等于它在译法由 `sL` 造出的结构中的值。 -/
private lemma extTrln_val_eq (hred : sN.lMap (Language.Hom.add₁ L S) = sL)
    (hF : ∀ {k} (f : S.Func k) (v : Fin k → N), (funcS f).val (sN.func (Sum.inr f) v :> v))
    {ξ : Type*} {n : ℕ} (e : Fin n → (extTrln T relS funcS hfunc).Model N)
    (ε : ξ → (extTrln T relS funcS hfunc).Model N) (t : Semiterm (L.add S) ξ n) :
    (t.val (M := (extTrln T relS funcS hfunc).Model N) e ε : N) =
      t.val (M := N) (fun x => e x) (fun x => ε x) := by
  match t with
  | #x => simp
  | &x => simp
  | .func (arity := k) f v =>
    have ih : ∀ i, ((v i).val (M := (extTrln T relS funcS hfunc).Model N) e ε : N) =
        (v i).val (M := N) (fun x => e x) (fun x => ε x) := fun i =>
      extTrln_val_eq hred hF e ε (v i)
    symm
    simp only [Semiterm.val_func]
    rw [Model.func_iff']
    refine ⟨by simp, ?_⟩
    simp only [Function.comp_def, ih]
    subst hred
    match f with
    | Sum.inl f =>
      simp [extTrln, Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq,
        Function.comp_def, Language.Hom.func_add₁]
    | Sum.inr f => exact hF f _

open DirectTranslation in
/-- 定理 0.1.7 第 2 条的证明用到：在 `extTrln_val_eq` 的假设下，如果 `N` 还把 `S` 的每个关系
符号解释为它的公式所定义的关系，那么公式在 `N` 中与在译法造出的结构中真假相同。 -/
private lemma extTrln_eval_iff (hred : sN.lMap (Language.Hom.add₁ L S) = sL)
    (hF : ∀ {k} (f : S.Func k) (v : Fin k → N), (funcS f).val (sN.func (Sum.inr f) v :> v))
    (hR : ∀ {k} (r : S.Rel k) (v : Fin k → N), sN.rel (Sum.inr r) v ↔ (relS r).val v)
    {ξ : Type*} {n : ℕ} (e : Fin n → (extTrln T relS funcS hfunc).Model N)
    (ε : ξ → (extTrln T relS funcS hfunc).Model N) (φ : Semiformula (L.add S) ξ n) :
    Semiformula.Eval (M := (extTrln T relS funcS hfunc).Model N) e ε φ ↔
      Semiformula.Eval (M := N) (fun x => e x) (fun x => ε x) φ := by
  match φ with
  | .rel R v =>
    simp only [Semiformula.eval_rel, Model.rel_iff, Function.comp_def,
      extTrln_val_eq T relS funcS hfunc hred hF]
    subst hred
    match R with
    | Sum.inl r => simp [extTrln, Semiformula.Operator.val, Function.comp_def]; rfl
    | Sum.inr r => exact (hR r _).symm
  | .nrel R v =>
    simp only [Semiformula.eval_nrel, Model.rel_iff, Function.comp_def,
      extTrln_val_eq T relS funcS hfunc hred hF]
    subst hred
    match R with
    | Sum.inl r => simp [extTrln, Semiformula.Operator.val, Function.comp_def]; rfl
    | Sum.inr r => exact not_congr (hR r _).symm
  | ⊤ => simp
  | ⊥ => simp
  | φ ⋏ ψ => simp [extTrln_eval_iff hred hF hR e ε φ, extTrln_eval_iff hred hF hR e ε ψ]
  | φ ⋎ ψ => simp [extTrln_eval_iff hred hF hR e ε φ, extTrln_eval_iff hred hF hR e ε ψ]
  | ∀¹ φ =>
    simp [extTrln_eval_iff hred hF hR _ ε φ, Model.forall_iff, Matrix.comp_vecCons']
  | ∃¹ φ =>
    simp [extTrln_eval_iff hred hF hR _ ε φ, Model.exists_iff, Matrix.comp_vecCons']

open DirectTranslation in
/-- 定理 0.1.7 第 2 条的证明用到：在 `extTrln_eval_iff` 的假设下，公式与它的译文在 `N` 中
对自由变元的每组取值都等价。 -/
private lemma extTrln_models_univCl (hred : sN.lMap (Language.Hom.add₁ L S) = sL)
    (hF : ∀ {k} (f : S.Func k) (v : Fin k → N), (funcS f).val (sN.func (Sum.inr f) v :> v))
    (hR : ∀ {k} (r : S.Rel k) (v : Fin k → N), sN.rel (Sum.inr r) v ↔ (relS r).val v)
    (φ' : Proposition (L.add S)) :
    N↓[L.add S] ⊧ (φ' 🡘 Semiformula.lMap (Language.Hom.add₁ L S)
      ((extTrln T relS funcS hfunc).translate φ')).univCl := by
  rw [models_iff, Semiformula.eval_univCl]
  intro f
  let ε : ℕ → (extTrln T relS funcS hfunc).Model N := fun x => ⟨f x, by simp⟩
  have h1 := Model.eval_translate_iff (M := N) (π := extTrln T relS funcS hfunc) (ε := ε)
    (e := ![]) (φ := φ')
  have h2 := extTrln_eval_iff T relS funcS hfunc hred hF hR ![] ε φ'
  have e0 : (fun i : Fin 0 => ((![] : Fin 0 → (extTrln T relS funcS hfunc).Model N) i : N)) =
      ![] := funext fun i => Fin.elim0 i
  rw [e0] at h1 h2
  simp only [LogicalConnective.HomClass.map_iff, Semiformula.eval_lMap,
    LogicalConnective.Prop.iff_eq]
  subst hred
  exact h2.symm.trans h1.symm

end translation

/-- 定理 0.1.7 第 2 条的证明用到：定义新关系符号的公式，写成相应元数的运算。 -/
private def relOp (n : ℕ) (φ : Semisentence L n) :
    ∀ {k}, (RelSymbol.{u} n).Rel k → Semiformula.Operator L k :=
  fun {k} r => match k, r with | _, ⟨⟨rfl⟩⟩ => ⟨φ⟩

/-- 定理 0.1.7 第 2 条的证明用到：定义新函数符号的公式，写成相应元数的运算。 -/
private def funcOp (n : ℕ) (ψ : Semisentence L (n + 1)) :
    ∀ {k}, (FuncSymbol.{u} n).Func k → Semiformula.Operator L (k + 1) :=
  fun {k} f => match k, f with | _, ⟨⟨rfl⟩⟩ => ⟨ψ⟩

/-- 定理 0.1.7（新的关系符号，两条合在一起）：定义公理是 `∀ x̄ (R x̄ ↔ φ x̄)`。
第 1 条用模型的扩张和定理 0.1.2，第 2 条用 Foundation 的 `DirectTranslation`、可靠性和完备性。 -/
private theorem definitional_relation [L.Encodable] (T : Theory L) [𝗘𝗤 L ⪯ T] (n : ℕ)
    (φ : Semisentence L n) :
    let ι := Language.Hom.add₁ L (RelSymbol.{u} n)
    let R : Semisentence (L.add (RelSymbol.{u} n)) n :=
      Semiformula.rel ((Language.Hom.add₂ L (RelSymbol.{u} n)).rel ⟨⟨rfl⟩⟩) (fun i => #i)
    let T' : Theory (L.add (RelSymbol.{u} n)) :=
      insert (∀¹* (R 🡘 Semiformula.lMap ι φ)) (T.lMap ι ∪ 𝗘𝗤 _)
    ((∀ σ : Sentence L, T' ⊢ Semiformula.lMap ι σ ↔ T ⊢ σ) ∧
      (Entailment.Consistent T' ↔ Entailment.Consistent T)) ∧
    ∀ φ' : Proposition (L.add (RelSymbol.{u} n)), ∃ φ₀ : Proposition L,
      φ₀.freeVariables = φ'.freeVariables ∧ T' ⊢ (φ' 🡘 Semiformula.lMap ι φ₀).univCl := by
  intro ι R T'
  have hsub : T.lMap ι ⊆ T' := fun _ hτ => Or.inr (Or.inl hτ)
  have : 𝗘𝗤 _ ⪯ T' := Theory.Proof.weakerThan_of_le fun _ hτ => Or.inr (Or.inr hτ)
  have hcons : ∀ σ : Sentence L, T' ⊢ Semiformula.lMap ι σ ↔ T ⊢ σ :=
    conservative_of_expansion T T' hsub fun M _ s _ hM =>
      ⟨expandRel n s φ, rfl, expandRel_eq n s φ, expandRel_models T n s φ hM⟩
  refine ⟨⟨hcons, consistent_iff_of_conservative hcons⟩, fun φ' => ?_⟩
  let π := extTrln T (relOp n φ) (fun f => PEmpty.elim f) (fun f => PEmpty.elim f)
  refine ⟨π.translate φ', freeVariables_translate π φ', ?_⟩
  refine provable_of_consequence T' _ fun N _ sN _ hN => ?_
  let _ : Tarski.Structure L N := sN.lMap ι
  have : Tarski.Structure.Eq L N := eq_lMap_add₁ sN
  have : N↓[L] ⊧* T := reduct_models T T' hsub sN hN
  -- 在 `N` 中，新符号的意思就是它的定义所说的。
  have hR : ∀ {k} (r : (RelSymbol.{u} n).Rel k) (v : Fin k → N),
      sN.rel (Sum.inr r) v ↔ (relOp n φ r).val v := by
    intro k r v
    obtain ⟨⟨h⟩⟩ := r
    subst h
    have hδ := hN.models_set (Set.mem_insert _ _)
    simp [models_iff, Semiformula.eval_lMap] at hδ
    exact hδ v
  exact extTrln_models_univCl T _ _ _ rfl (fun f => PEmpty.elim f) hR φ'

/-- 定理 0.1.7（新的函数符号，两条合在一起）：在 `T ⊢ ∀ x̄ ∃! y ψ(x̄, y)` 之下，
定义公理是 `∀ x̄ ψ(x̄, F x̄)`（`y` 是 `ψ` 的约束变元 `#0`）。
第 1 条用模型的扩张和定理 0.1.2，第 2 条用 Foundation 的 `DirectTranslation`、可靠性和完备性。 -/
private theorem definitional_function [L.Encodable] (T : Theory L) [𝗘𝗤 L ⪯ T] (n : ℕ)
    (ψ : Semisentence L (n + 1)) (hψ : T ⊢ ∀¹* (∃¹! ψ)) :
    let ι := Language.Hom.add₁ L (FuncSymbol.{u} n)
    let F : Semiterm (L.add (FuncSymbol.{u} n)) Empty n :=
      Semiterm.func ((Language.Hom.add₂ L (FuncSymbol.{u} n)).func ⟨⟨rfl⟩⟩) (fun i => #i)
    let T' : Theory (L.add (FuncSymbol.{u} n)) :=
      insert (∀¹* (Semiformula.lMap ι ψ).subst (F :> fun i => #i)) (T.lMap ι ∪ 𝗘𝗤 _)
    ((∀ σ : Sentence L, T' ⊢ Semiformula.lMap ι σ ↔ T ⊢ σ) ∧
      (Entailment.Consistent T' ↔ Entailment.Consistent T)) ∧
    ∀ φ' : Proposition (L.add (FuncSymbol.{u} n)), ∃ φ₀ : Proposition L,
      φ₀.freeVariables = φ'.freeVariables ∧ T' ⊢ (φ' 🡘 Semiformula.lMap ι φ₀).univCl := by
  intro ι F T'
  have hsub : T.lMap ι ⊆ T' := fun _ hτ => Or.inr (Or.inl hτ)
  have : 𝗘𝗤 _ ⪯ T' := Theory.Proof.weakerThan_of_le fun _ hτ => Or.inr (Or.inr hτ)
  have hcons : ∀ σ : Sentence L, T' ⊢ Semiformula.lMap ι σ ↔ T ⊢ σ :=
    conservative_of_expansion T T' hsub fun M _ s _ hM =>
      ⟨expandFunc n s ψ, rfl, expandFunc_eq n s ψ, expandFunc_models T n s ψ hψ hM⟩
  refine ⟨⟨hcons, consistent_iff_of_conservative hcons⟩, fun φ' => ?_⟩
  -- 在 `T` 的每个模型中，`ψ` 定义一个函数。
  have hfunc : ∀ {k} (f : (FuncSymbol.{u} n).Func k) (M : Type u) [Nonempty M]
      [Tarski.Structure L M] [Tarski.Structure.Eq L M], M↓[L] ⊧* T →
        ∀ v : Fin k → M, ∃! y, (funcOp n ψ f).val (y :> v) := by
    intro k f M _ _ _ hM v
    obtain ⟨⟨h⟩⟩ := f
    subst h
    have := soundness T _ hψ M hM
    simp [models_iff] at this
    exact this v
  let π := extTrln T (fun r => PEmpty.elim r) (funcOp n ψ) hfunc
  refine ⟨π.translate φ', freeVariables_translate π φ', ?_⟩
  refine provable_of_consequence T' _ fun N _ sN _ hN => ?_
  let _ : Tarski.Structure L N := sN.lMap ι
  have : Tarski.Structure.Eq L N := eq_lMap_add₁ sN
  have : N↓[L] ⊧* T := reduct_models T T' hsub sN hN
  -- 在 `N` 中，新符号取出 `ψ` 描述的那个元素。
  have hF : ∀ {k} (f : (FuncSymbol.{u} n).Func k) (v : Fin k → N),
      (funcOp n ψ f).val (sN.func (Sum.inr f) v :> v) := by
    intro k f v
    obtain ⟨⟨h⟩⟩ := f
    subst h
    have hδ := hN.models_set (Set.mem_insert _ _)
    simp [models_iff, Semiformula.eval_lMap, Function.comp_def] at hδ
    refine Semiformula.Eval.of_eq (hδ v) ?_ rfl
    funext x
    cases x using Fin.cases <;> rfl
  exact extTrln_models_univCl T _ _ hfunc rfl hF (fun r => PEmpty.elim r) φ'

/-- 定理 0.1.7 第 1 条（新的关系符号）：设 `T'` 由 `T` 加入 `n` 元关系符号 `R` 和定义公理
`∀ x̄ (R x̄ ↔ φ x̄)` 得到。`T'` 与 `T` 证明的 `L` 的句子相同，`T'` 相容当且仅当 `T` 相容。 -/
theorem conservative_relation [L.Encodable] (T : Theory L) [𝗘𝗤 L ⪯ T] (n : ℕ)
    (φ : Semisentence L n) :
    let ι := Language.Hom.add₁ L (RelSymbol.{u} n)
    let R : Semisentence (L.add (RelSymbol.{u} n)) n :=
      Semiformula.rel ((Language.Hom.add₂ L (RelSymbol.{u} n)).rel ⟨⟨rfl⟩⟩) (fun i => #i)
    let T' : Theory (L.add (RelSymbol.{u} n)) :=
      insert (∀¹* (R 🡘 Semiformula.lMap ι φ)) (T.lMap ι ∪ 𝗘𝗤 _)
    (∀ σ : Sentence L, T' ⊢ Semiformula.lMap ι σ ↔ T ⊢ σ) ∧
      (Entailment.Consistent T' ↔ Entailment.Consistent T) :=
  (definitional_relation T n φ).1

/-- 定理 0.1.7 第 2 条（新的关系符号）：对新语言的每个公式 `φ'`，有 `L` 的一个公式 `φ₀`，
两者的自由变元相同，并且 `T'` 证明 `φ'` 与 `φ₀` 等价（证明两者等价式的全称闭包）。 -/
theorem eliminable_relation [L.Encodable] (T : Theory L) [𝗘𝗤 L ⪯ T] (n : ℕ)
    (φ : Semisentence L n) :
    let ι := Language.Hom.add₁ L (RelSymbol.{u} n)
    let R : Semisentence (L.add (RelSymbol.{u} n)) n :=
      Semiformula.rel ((Language.Hom.add₂ L (RelSymbol.{u} n)).rel ⟨⟨rfl⟩⟩) (fun i => #i)
    let T' : Theory (L.add (RelSymbol.{u} n)) :=
      insert (∀¹* (R 🡘 Semiformula.lMap ι φ)) (T.lMap ι ∪ 𝗘𝗤 _)
    ∀ φ' : Proposition (L.add (RelSymbol.{u} n)), ∃ φ₀ : Proposition L,
      φ₀.freeVariables = φ'.freeVariables ∧ T' ⊢ (φ' 🡘 Semiformula.lMap ι φ₀).univCl :=
  (definitional_relation T n φ).2

/-- 定理 0.1.7 第 1 条（新的函数符号）：设 `T ⊢ ∀ x̄ ∃! y ψ(x̄, y)`，`T'` 由 `T` 加入 `n` 元函数
符号 `F` 和定义公理 `∀ x̄ ψ(x̄, F x̄)` 得到（`n = 0` 时 `F` 是常元）。`T'` 与 `T` 证明的 `L` 的
句子相同，`T'` 相容当且仅当 `T` 相容。 -/
theorem conservative_function [L.Encodable] (T : Theory L) [𝗘𝗤 L ⪯ T] (n : ℕ)
    (ψ : Semisentence L (n + 1)) (hψ : T ⊢ ∀¹* (∃¹! ψ)) :
    let ι := Language.Hom.add₁ L (FuncSymbol.{u} n)
    let F : Semiterm (L.add (FuncSymbol.{u} n)) Empty n :=
      Semiterm.func ((Language.Hom.add₂ L (FuncSymbol.{u} n)).func ⟨⟨rfl⟩⟩) (fun i => #i)
    let T' : Theory (L.add (FuncSymbol.{u} n)) :=
      insert (∀¹* (Semiformula.lMap ι ψ).subst (F :> fun i => #i)) (T.lMap ι ∪ 𝗘𝗤 _)
    (∀ σ : Sentence L, T' ⊢ Semiformula.lMap ι σ ↔ T ⊢ σ) ∧
      (Entailment.Consistent T' ↔ Entailment.Consistent T) :=
  (definitional_function T n ψ hψ).1

/-- 定理 0.1.7 第 2 条（新的函数符号）：对新语言的每个公式 `φ'`，有 `L` 的一个公式 `φ₀`，
两者的自由变元相同，并且 `T'` 证明 `φ'` 与 `φ₀` 等价（证明两者等价式的全称闭包）。 -/
theorem eliminable_function [L.Encodable] (T : Theory L) [𝗘𝗤 L ⪯ T] (n : ℕ)
    (ψ : Semisentence L (n + 1)) (hψ : T ⊢ ∀¹* (∃¹! ψ)) :
    let ι := Language.Hom.add₁ L (FuncSymbol.{u} n)
    let F : Semiterm (L.add (FuncSymbol.{u} n)) Empty n :=
      Semiterm.func ((Language.Hom.add₂ L (FuncSymbol.{u} n)).func ⟨⟨rfl⟩⟩) (fun i => #i)
    let T' : Theory (L.add (FuncSymbol.{u} n)) :=
      insert (∀¹* (Semiformula.lMap ι ψ).subst (F :> fun i => #i)) (T.lMap ι ∪ 𝗘𝗤 _)
    ∀ φ' : Proposition (L.add (FuncSymbol.{u} n)), ∃ φ₀ : Proposition L,
      φ₀.freeVariables = φ'.freeVariables ∧ T' ⊢ (φ' 🡘 Semiformula.lMap ι φ₀).univCl :=
  (definitional_function T n ψ hψ).2

end AC.Sec01
