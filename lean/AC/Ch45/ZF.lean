import Foundation.FirstOrder.SetTheory.ZF.Basic
import AC.Ch45.Calculus

/-!
# 在 ZF 上添加 ε 项（推论 45.1）

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

集合论的语言 `setLang` 只有一个二元关系符号 `∈`（例 0.1.1），等号是逻辑符号。ZF 的公理取自
Foundation 的理论 `𝗭𝗙`，由 `trForm` 译成本章的语法：Foundation 的约束变元与本章一样按 de Bruijn
编号，它的等号是一个关系符号，译成本章的等号；它的公式只在原子公式前面有否定，`⊤`、`⊥` 译成
`∀x (x = x)` 和它的否定。`𝗭𝗙` 中还有 Foundation 为等号这个关系符号列出的等词公理，它们译成的句子在
一阶逻辑中可证，不改变可证的句子。

`ZFEps` 由译过来的 ZF 公理组成，它们都不含 ε 项，所以分离模式和替换模式只对不含 ε 项的公式成立。
推论 45.1 的 `ZFEps ⊢_ε σ` 是 `EpsProvable true ZFEps σ`，`ZF ⊢ σ` 是 `FOProvable ZFEps σ`，
即用第 1 至 3 类公理和三条推理规则由 ZF 的公理推出 `σ`。
-/

namespace AC.Ch45

open FirstOrder FirstOrder.Language

/-- 例 0.1.1：集合论的语言的关系符号，只有二元关系符号 `∈`。 -/
inductive SetRel : ℕ → Type
  | mem : SetRel 2

/-- 例 0.1.1：集合论的语言，没有函数符号，只有一个二元关系符号 `∈`。 -/
def setLang : Language.{0, 0} := ⟨fun _ => Empty, SetRel⟩

/-- 推论 45.1：把 Foundation 的集合论语言的项译成本章的项：约束变元 `#i` 译成变元 `i`。 -/
def trTerm {n : ℕ} : FFL.FirstOrder.Semiterm ℒₛₑₜ Empty n → ETerm setLang
  | .bvar i => .var i
  | .fvar x => x.elim
  | .func f _ => Empty.elim f

/-- 推论 45.1：把 Foundation 的集合论语言的公式译成本章的公式。 -/
def trForm : {n : ℕ} → FFL.FirstOrder.Semiformula ℒₛₑₜ Empty n → EFormula setLang
  | _, .verum => ∀ₑ (.var 0 =ₑ .var 0)
  | _, .falsum => ¬ₑ (∀ₑ (.var 0 =ₑ .var 0))
  | _, .rel .eq ts => trTerm (ts 0) =ₑ trTerm (ts 1)
  | _, .rel .mem ts => .rel (n := 2) (SetRel.mem : setLang.Relations 2) fun i => trTerm (ts i)
  | _, .nrel .eq ts => ¬ₑ (trTerm (ts 0) =ₑ trTerm (ts 1))
  | _, .nrel .mem ts => ¬ₑ (.rel (n := 2) (SetRel.mem : setLang.Relations 2) fun i => trTerm (ts i))
  | _, .and φ ψ => trForm φ ∧ₑ trForm ψ
  | _, .or φ ψ => trForm φ ∨ₑ trForm ψ
  | _, .all φ => ∀ₑ (trForm φ)
  | _, .exs φ => ∃ₑ (trForm φ)

/-- 推论 45.1 的证明所用：译过来的项不含 ε 项，自由变元都小于 `n`。 -/
theorem trTerm_epsFree_closedAt {n : ℕ} (t : FFL.FirstOrder.Semiterm ℒₛₑₜ Empty n) :
    (trTerm t).EpsFree ∧ (trTerm t).ClosedAt n := by
  cases t with
  | bvar i => exact ⟨trivial, i.isLt⟩
  | fvar x => exact x.elim
  | func f _ => exact Empty.elim f

/-- 推论 45.1 的证明所用：译过来的公式不含 ε 项，自由变元都小于 `n`。 -/
theorem trForm_epsFree_closedAt {n : ℕ} (φ : FFL.FirstOrder.Semiformula ℒₛₑₜ Empty n) :
    (trForm φ).EpsFree ∧ (trForm φ).ClosedAt n := by
  induction φ with
  | verum => exact ⟨⟨trivial, trivial⟩, ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩⟩
  | falsum => exact ⟨⟨trivial, trivial⟩, ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩⟩
  | rel r ts =>
    cases r with
    | eq => exact ⟨⟨(trTerm_epsFree_closedAt _).1, (trTerm_epsFree_closedAt _).1⟩,
        ⟨(trTerm_epsFree_closedAt _).2, (trTerm_epsFree_closedAt _).2⟩⟩
    | mem => exact ⟨fun i => (trTerm_epsFree_closedAt _).1, fun i => (trTerm_epsFree_closedAt _).2⟩
  | nrel r ts =>
    cases r with
    | eq => exact ⟨⟨(trTerm_epsFree_closedAt _).1, (trTerm_epsFree_closedAt _).1⟩,
        ⟨(trTerm_epsFree_closedAt _).2, (trTerm_epsFree_closedAt _).2⟩⟩
    | mem => exact ⟨fun i => (trTerm_epsFree_closedAt _).1, fun i => (trTerm_epsFree_closedAt _).2⟩
  | and φ ψ ihφ ihψ => exact ⟨⟨ihφ.1, ihψ.1⟩, ⟨ihφ.2, ihψ.2⟩⟩
  | or φ ψ ihφ ihψ => exact ⟨⟨ihφ.1, ihψ.1⟩, ⟨ihφ.2, ihψ.2⟩⟩
  | all φ ih => exact ih
  | exs φ ih => exact ih

/-- 推论 45.1：`ZF_ε` 的公理，即 ZF 的公理译成本章的语法，它们都不含 ε 项。 -/
def ZFEps : Set (EFormula setLang) := trForm '' 𝗭𝗙

/-- 推论 45.1 的证明所用：一阶逻辑中的形式证明也是 ε 演算中的形式证明，第 1 至 3 类公理和三条推理规则
都属于 ε 演算。 -/
theorem epsProvable_of_foProvable {L : Language} {ext : Bool} {Γ : Set (EFormula L)}
    {φ : EFormula L} (h : FOProvable Γ φ) : EpsProvable ext Γ φ := by
  induction h with
  | hyp hφ => exact .hyp hφ
  | ax hax =>
    rcases hax.2 with h | h | h
    · exact .ax (Or.inl h)
    · exact .ax (Or.inr (Or.inl h))
    · exact .ax (Or.inr (Or.inr (Or.inl h)))
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | exRule hq _ ih => exact .exRule hq ih
  | allRule hq _ ih => exact .allRule hq ih

/-- 推论 45.1（在 ZF 上添加 ε 项）：设第二 ε 定理（定理 45.7）成立。对集合论语言中不含 ε 项的每个句子 `σ`，
`ZF_ε ⊢_ε σ` 当且仅当 `ZF ⊢ σ`。"当"的方向因为一阶逻辑的证明也是 ε 演算的证明；另一方向是定理 45.7
取 `Γ` 为 ZF 的公理。 -/
theorem zfEps_provable_iff (h : SecondEpsilonTheorem.{0, 0}) (σ : EFormula setLang)
    (hσ : σ.IsSentence) (hσε : σ.EpsFree) : EpsProvable true ZFEps σ ↔ FOProvable ZFEps σ := by
  constructor
  · intro hε
    refine h setLang ZFEps σ ?_ hσ hσε hε
    rintro _ ⟨φ, -, rfl⟩
    exact ⟨(trForm_epsFree_closedAt φ).2, (trForm_epsFree_closedAt φ).1⟩
  · exact epsProvable_of_foProvable

end AC.Ch45
