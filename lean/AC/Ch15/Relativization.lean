import AC.Ch15.Absoluteness
import AC.Sec01

/-!
# 相对化与相对相容性（定义 15.1，引理 15.1 第 1 条，定理 15.1 第 1、2 条）

公式 `C(x)` 写成只有一个变元 `x` 的公式 `C : SetTheorySemisentence 1`，不带参数。`relativize C φ` 是
定义 15.1 的相对化 `φ^C`：原子公式和它们的否定不变，`∧`、`∨` 分别相对化，`∀ y ψ` 换成
`∀ y (C(y) → ψ^C)`，`∃ y ψ` 换成 `∃ y (C(y) ∧ ψ^C)`。Foundation 的公式把否定推到原子公式上，
`(¬φ)^C` 与 `¬(φ^C)` 因而是同一回事。`extension V C` 是 `C^M`，即 `V` 中满足 `C` 的元素组成的集合。
第 27 章的引理 27.1 重述引理 15.1 第 1 条，`AC.Ch27.eval_relativize` 引用这里的证明。

定理 15.1 用 Foundation 的可证性 `S ⊢ σ` 写出，正文的 `T` 是 `S`，`T'` 是 `T`，两者是任意的句子集合。
Foundation 的逻辑不含等号：`S` 证明等号的公理（见第 0.1 节），`T` 的证明写成 `T ∪ 𝗘𝗤 ℒₛₑₜ ⊢ φ`，即可以用
等号的公理。第 1 条照正文的证明经过可靠性定理、引理 15.1 第 1 条和完备性定理；第 2 条由第 1 条得到，它给出
相容性之间的蕴含，不给出定义 15.2 所说的对符号串的变换。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace AC.Ch15

variable {ξ : Type*}

/-- 定义 15.1：公式 `φ` 相对于 `C` 的相对化 `φ^C`。 -/
def relativize (C : SetTheorySemisentence 1) :
    {n : ℕ} → SetTheorySemiformula ξ n → SetTheorySemiformula ξ n
  | _, .rel r v => .rel r v
  | _, .nrel r v => .nrel r v
  | _, ⊤ => ⊤
  | _, ⊥ => ⊥
  | _, φ ⋏ ψ => relativize C φ ⋏ relativize C ψ
  | _, φ ⋎ ψ => relativize C φ ⋎ relativize C ψ
  | _, ∀¹ φ => ∀¹[Rew.embSubsts ![#0] ▹ C] relativize C φ
  | _, ∃¹ φ => ∃¹[Rew.embSubsts ![#0] ▹ C] relativize C φ

variable {V : Type*} [SetStructure V]

/-- 引理 15.1 所用：结构 `V` 中满足 `C` 的元素组成的集合 `C^M`。 -/
def extension (V : Type*) [SetStructure V] (C : SetTheorySemisentence 1) : Set V := {a | V ⊧/![a] C}

/-- 引理 15.1 第 1 条：对每个公式 `φ` 和 `C^M` 中的赋值，`φ` 在子结构 `C^M` 中成立当且仅当 `φ^C` 在 `V` 中
成立。对公式的构造归纳，与正文的证明相同；不需要 `C^M` 非空。 -/
theorem eval_relativize (C : SetTheorySemisentence 1) {n : ℕ} (φ : SetTheorySemiformula ξ n)
    (e : Fin n → extension V C) (ε : ξ → extension V C) :
    Semiformula.Eval e ε φ ↔
      Semiformula.Eval (Subtype.val ∘ e) (Subtype.val ∘ ε) (relativize C φ) := by
  induction φ using Semiformula.rec' with
  | hverum => simp [relativize]
  | hfalsum => simp [relativize]
  | hrel r v =>
    simpa [relativize] using Semiformula.eval_hom_iff_of_open (inclusion (extension V C))
      (φ := Semiformula.rel r v) (e₁ := e) (ε₁ := ε) (by simp)
  | hnrel r v =>
    simpa [relativize] using Semiformula.eval_hom_iff_of_open (inclusion (extension V C))
      (φ := Semiformula.nrel r v) (e₁ := e) (ε₁ := ε) (by simp)
  | hand φ ψ ihφ ihψ => simp [relativize, ihφ, ihψ]
  | hor φ ψ ihφ ihψ => simp [relativize, ihφ, ihψ]
  | hall φ ih =>
    have hC : ∀ x : V, (Semiterm.val (L := ℒₛₑₜ) (x :> Subtype.val ∘ e) (Subtype.val ∘ ε) ∘
        ![(#0 : SetTheorySemiterm ξ (_ + 1))]) = ![x] := by
      intro x; funext i; refine Fin.cases ?_ (fun j => j.elim0) i; simp
    simp only [relativize, Semiformula.eval_all, Semiformula.eval_ball,
      Semiformula.eval_embSubsts, hC]
    constructor
    · intro h x hx
      simpa [Matrix.comp_vecCons''] using (ih (⟨x, hx⟩ :> e)).1 (h ⟨x, hx⟩)
    · intro h x
      exact (ih (x :> e)).2 (by simpa [Matrix.comp_vecCons''] using h x.1 x.2)
  | hexs φ ih =>
    have hC : ∀ x : V, (Semiterm.val (L := ℒₛₑₜ) (x :> Subtype.val ∘ e) (Subtype.val ∘ ε) ∘
        ![(#0 : SetTheorySemiterm ξ (_ + 1))]) = ![x] := by
      intro x; funext i; refine Fin.cases ?_ (fun j => j.elim0) i; simp
    simp only [relativize, Semiformula.eval_ex, Semiformula.eval_bexs,
      Semiformula.eval_embSubsts, hC]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x.1, x.2, by simpa [Matrix.comp_vecCons''] using (ih (x :> e)).1 hx⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨⟨x, hx⟩, (ih (⟨x, hx⟩ :> e)).2 (by simpa [Matrix.comp_vecCons''] using h)⟩

/-- 定理 15.1 所用：引理 15.1 第 1 条用于句子。`C^M` 非空时，句子 `σ` 在子结构 `C^M` 中成立当且仅当
`σ^C` 在 `V` 中成立。 -/
lemma models_relativize_iff [Nonempty V] (C : SetTheorySemisentence 1) [Nonempty (extension V C)]
    (σ : SetTheorySentence) :
    (extension V C)↓[ℒₛₑₜ] ⊧ σ ↔ V↓[ℒₛₑₜ] ⊧ relativize C σ := by
  have h := eval_relativize (V := V) C σ ![] Empty.elim
  have h1 : (Subtype.val ∘ (![] : Fin 0 → extension V C)) = ![] := funext fun i => i.elim0
  have h2 : (Subtype.val ∘ (Empty.elim : Empty → extension V C)) = Empty.elim :=
    funext fun i => i.elim
  rw [h1, h2] at h
  simpa [models_iff, Semiformula.Realize] using h

/-- 定理 15.1 第 1 条：设 `S` 证明 `∃ x C(x)`，并对 `T` 的每条公理 `σ` 证明 `σ^C`。则 `T` 连同等号的公理
证明的每个句子 `φ`，`S` 都证明 `φ^C`。正文的 `{σ₁, …, σₖ}` 是 `T` 为有限集的情形；等号的公理 `𝗘𝗤 ℒₛₑₜ`
是正文的逻辑中关于等号的部分（第 0.1 节）。证明与正文相同：在 `S` 的任一模型 `V` 中，由可靠性定理
（定理 0.1.1）`C^V` 非空，由引理 15.1 第 1 条子结构 `C^V` 是 `T` 的模型，于是 `φ` 在其中成立，`φ^C` 在 `V`
中成立；再由完备性定理（Foundation 的 `SetTheory.complete`）。 -/
theorem provable_relativize (S T : SetTheory) [𝗘𝗤 ℒₛₑₜ ⪯ S] (C : SetTheorySemisentence 1)
    (hC : S ⊢ (“∃ x, !C x” : SetTheorySentence)) (hT : ∀ σ ∈ T, S ⊢ relativize C σ)
    (φ : SetTheorySentence) (hφ : T ∪ 𝗘𝗤 ℒₛₑₜ ⊢ φ) : S ⊢ relativize C φ := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ hS => ?_
  -- 由可靠性定理，`∃ x C(x)` 在 `V` 中成立，所以 `C^V` 非空。
  have hne : Nonempty (extension V C) := by
    have h := AC.Sec01.soundness S _ hC V hS
    simp [models_iff] at h
    obtain ⟨x, hx⟩ := h
    exact ⟨⟨x, by simpa [extension] using hx⟩⟩
  -- 由引理 15.1 第 1 条，子结构 `C^V` 是 `T` 的模型。
  have hN : (extension V C)↓[ℒₛₑₜ] ⊧* (T ∪ 𝗘𝗤 ℒₛₑₜ) := ⟨fun σ hσ => hσ.elim
    (fun hσT => (models_relativize_iff C σ).2 (AC.Sec01.soundness S _ (hT σ hσT) V hS))
    (fun hσE => (Tarski.Structure.Eq.models_eqAxiom' ℒₛₑₜ (extension V C)).models_set hσE)⟩
  -- 由可靠性定理，`φ` 在 `C^V` 中成立。
  exact (models_relativize_iff C φ).1 (AC.Sec01.soundness _ φ hφ (extension V C) hN)

/-- 定理 15.1 第 2 条：在第 1 条的前提下，如果 `S` 相容，那么 `T` 连同等号的公理相容。证明与正文相同：
由 `T` 推出矛盾 `⊥` 的证明，经第 1 条给出 `S` 中 `⊥^C` 的证明，而 `⊥^C` 就是 `⊥`。 -/
theorem consistent_of_relativize (S T : SetTheory) [𝗘𝗤 ℒₛₑₜ ⪯ S] (C : SetTheorySemisentence 1)
    (hC : S ⊢ (“∃ x, !C x” : SetTheorySentence)) (hT : ∀ σ ∈ T, S ⊢ relativize C σ) :
    Entailment.Consistent S → Entailment.Consistent (T ∪ 𝗘𝗤 ℒₛₑₜ) := by
  intro hS
  refine Entailment.consistent_iff_unprovable_bot.mpr fun h => ?_
  have h' : S ⊢ relativize C (⊥ : SetTheorySentence) := provable_relativize S T C hC hT ⊥ h
  exact Entailment.consistent_iff_unprovable_bot.mp hS h'

end AC.Ch15
