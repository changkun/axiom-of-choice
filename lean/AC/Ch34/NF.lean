import Foundation.FirstOrder.SetTheory.ZF.ZF

/-!
# 分层公式与新基础系统（定义 34.1、34.2）

本文件在数理逻辑库 Foundation 上写出分层公式和理论 NF。Foundation 的公式
`SetTheorySemiformula ξ n` 只含 `∈` 和 `=`，否定已推到原子公式上（`nrel`），约束变元用 de Bruijn
指标 `#i` 表示，`#0` 是最内层的量词约束的变元，自由变元是 `&x`（`x : ξ`）。每个量词约束它自己的
变元，所以定义 34.1 的约定"不同的量词约束不同的变元"自动成立。

`Strat b f φ` 说：约束变元按 `b`、自由变元按 `f` 取层次时，`φ` 的每个原子公式都合乎定义 34.1，
`x ∈ y` 要求 `y` 的层次是 `x` 的加一，`x = y` 要求两者相同；遇到量词时，被约束的变元取某个层次
`k`。`Stratified φ` 说只有一个约束变元 `x`（即 `#0`）、参数为自由变元的公式 `φ(x, p₁, …)` 是分层的。

`NF` 是定义 34.2 的理论：外延公理和对每个分层公式的概括公理，参数加全称量词。Foundation 的形式
系统不把等号算作逻辑符号，所以与 Foundation 的 `𝗭𝗙` 一样，`NF` 另含等号的公理 `𝗘𝗤 ℒₛₑₜ`，
模型把等号解释为相等。`comprehension_eval` 和 `ext_eval` 说 `NF` 的每个模型满足这些公理。

例 34.3 的不分层的公式在这里有 Lean 证明（`not_stratified_mem_self` 等），它们说明 `Stratified`
不是一个过宽的条件。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch34

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-! ### 定义 34.1：分层公式 -/

/-- 定义 34.1：项的层次。约束变元 `#i` 取 `b i`，自由变元 `&x` 取 `f x`；集合论语言没有函数符号。 -/
def termLevel {ξ : Type*} {n : ℕ} (b : Fin n → ℕ) (f : ξ → ℕ) : SetTheorySemiterm ξ n → ℕ
  | .bvar i => b i
  | .fvar x => f x
  | .func g _ => (g : Empty).elim

/-- 定义 34.1：原子公式的条件。`s = t` 要求两边层次相同，`s ∈ t` 要求 `t` 比 `s` 高一层。 -/
def RelOK : {k : ℕ} → (ℒₛₑₜ).Rel k → (Fin k → ℕ) → Prop
  | _, .eq, l => l 0 = l 1
  | _, .mem, l => l 1 = l 0 + 1

/-- 定义 34.1：约束变元按 `b`、自由变元按 `f` 取层次时，`φ` 的每个原子公式（包括否定的原子公式）
都合乎条件；每个量词约束的变元取一个层次 `k`。 -/
def Strat {ξ : Type*} : {n : ℕ} → (Fin n → ℕ) → (ξ → ℕ) → SetTheorySemiformula ξ n → Prop
  | _, _, _, .verum => True
  | _, _, _, .falsum => True
  | _, b, f, .rel r v => RelOK r (fun i => termLevel b f (v i))
  | _, b, f, .nrel r v => RelOK r (fun i => termLevel b f (v i))
  | _, b, f, .and φ ψ => Strat b f φ ∧ Strat b f ψ
  | _, b, f, .or φ ψ => Strat b f φ ∧ Strat b f ψ
  | _, b, f, .all φ => ∃ k, Strat (k :> b) f φ
  | _, b, f, .exs φ => ∃ k, Strat (k :> b) f φ

/-- 定义 34.1：公式 `φ(x, p₁, …)` 是分层公式，`x` 是唯一的约束在外面的变元 `#0`，参数 `pᵢ` 是
自由变元 `&i`；`x` 取层次 `k`，参数按 `f` 取层次。 -/
def Stratified (φ : SetTheorySemiproposition 1) : Prop := ∃ k f, Strat ![k] f φ

section strat

variable {ξ : Type*} {n : ℕ} (b : Fin n → ℕ) (f : ξ → ℕ)

/-- 定义 34.1：约束变元的层次。 -/
@[simp] lemma termLevel_bvar (i : Fin n) : termLevel b f (#i : SetTheorySemiterm ξ n) = b i := rfl

/-- 定义 34.1：自由变元的层次。 -/
@[simp] lemma termLevel_fvar (x : ξ) : termLevel b f (&x : SetTheorySemiterm ξ n) = f x := rfl

/-- 定义 34.1：合取。 -/
@[simp] lemma strat_and (φ ψ : SetTheorySemiformula ξ n) :
    Strat b f (φ ⋏ ψ) ↔ Strat b f φ ∧ Strat b f ψ := Iff.rfl

/-- 定义 34.1：析取。 -/
@[simp] lemma strat_or (φ ψ : SetTheorySemiformula ξ n) :
    Strat b f (φ ⋎ ψ) ↔ Strat b f φ ∧ Strat b f ψ := Iff.rfl

/-- 定义 34.1：全称量词约束的变元取一个层次。 -/
@[simp] lemma strat_all (φ : SetTheorySemiformula ξ (n + 1)) :
    Strat b f (∀¹ φ) ↔ ∃ k, Strat (k :> b) f φ := Iff.rfl

/-- 定义 34.1：存在量词约束的变元取一个层次。 -/
@[simp] lemma strat_exs (φ : SetTheorySemiformula ξ (n + 1)) :
    Strat b f (∃¹ φ) ↔ ∃ k, Strat (k :> b) f φ := Iff.rfl

/-- 定义 34.1：否定不改变原子公式，所以不改变是否分层。 -/
lemma strat_neg_aux : ∀ {n : ℕ} (b : Fin n → ℕ) (φ : SetTheorySemiformula ξ n),
    Strat b f (∼φ) ↔ Strat b f φ
  | _, _, .verum => Iff.rfl
  | _, _, .falsum => Iff.rfl
  | _, _, .rel _ _ => Iff.rfl
  | _, _, .nrel _ _ => Iff.rfl
  | _, b, .and φ ψ => and_congr (strat_neg_aux b φ) (strat_neg_aux b ψ)
  | _, b, .or φ ψ => and_congr (strat_neg_aux b φ) (strat_neg_aux b ψ)
  | _, b, .all φ => exists_congr fun k => strat_neg_aux (k :> b) φ
  | _, b, .exs φ => exists_congr fun k => strat_neg_aux (k :> b) φ

/-- 定义 34.1：否定。 -/
@[simp] lemma strat_neg (φ : SetTheorySemiformula ξ n) : Strat b f (∼φ) ↔ Strat b f φ :=
  strat_neg_aux f b φ

/-- 定义 34.1：蕴含。 -/
@[simp] lemma strat_imp (φ ψ : SetTheorySemiformula ξ n) :
    Strat b f (φ 🡒 ψ) ↔ Strat b f φ ∧ Strat b f ψ := by
  rw [Semiformula.imp_eq]; simp

/-- 定义 34.1：等价。 -/
@[simp] lemma strat_iff (φ ψ : SetTheorySemiformula ξ n) :
    Strat b f (φ 🡘 ψ) ↔ Strat b f φ ∧ Strat b f ψ := by
  rw [Semiformula.iff_eq]; simp; tauto

/-- 定义 34.1：原子公式 `t = u`。 -/
@[simp] lemma strat_eq (t u : SetTheorySemiterm ξ n) :
    Strat b f (Semiformula.Operator.Eq.eq.operator ![t, u]) ↔
      termLevel b f t = termLevel b f u := by
  rw [Semiformula.Operator.eq_def]; rfl

/-- 定义 34.1：原子公式 `t ∈ u`。 -/
@[simp] lemma strat_mem (t u : SetTheorySemiterm ξ n) :
    Strat b f (Semiformula.Operator.Mem.mem.operator ![t, u]) ↔
      termLevel b f u = termLevel b f t + 1 := by
  rw [Semiformula.Operator.mem_def]; rfl

end strat

/-! ### 例 34.3：不分层的公式 -/

/-- 例 34.3 第 1 条：`x ∉ x` 不分层，它要求 `τ(x) = τ(x) + 1`。 -/
theorem not_stratified_not_mem_self : ¬Stratified (“x. x ∉ x” : SetTheorySemiproposition 1) := by
  rintro ⟨k, f, h⟩
  simp at h

/-- 例 34.3 第 2 条：`∃ y, x ∈ y ∧ y ∈ x` 不分层。 -/
theorem not_stratified_mem_cycle :
    ¬Stratified (“x. ∃ y, x ∈ y ∧ y ∈ x” : SetTheorySemiproposition 1) := by
  rintro ⟨k, f, h⟩
  simp at h
  omega

/-- 例 34.3 第 3 条：`∃ y z, x ∈ y ∧ y ∈ z ∧ x ∈ z` 不分层。 -/
theorem not_stratified_mem_triangle :
    ¬Stratified (“x. ∃ y z, x ∈ y ∧ y ∈ z ∧ x ∈ z” : SetTheorySemiproposition 1) := by
  rintro ⟨k, f, h⟩
  simp at h

/-- 例 34.3 第 4 条："`x` 是传递集"，`∀ y z, z ∈ y ∧ y ∈ x → z ∈ x`，不分层。 -/
theorem not_stratified_transitive :
    ¬Stratified (“x. ∀ y z, z ∈ y ∧ y ∈ x → z ∈ x” : SetTheorySemiproposition 1) := by
  rintro ⟨k, f, h⟩
  simp at h
  omega

/-- 例 34.3 第 5 条：`∀ z, z ∈ y ↔ z ∈ x ∨ z = x`，即 `y = x ∪ {x}`，不分层；`y` 是参数 `&0`。 -/
theorem not_stratified_succ :
    ¬Stratified (“x. ∀ z, z ∈ &0 ↔ z ∈ x ∨ z = x” : SetTheorySemiproposition 1) := by
  rintro ⟨k, f, h⟩
  simp at h

/-- 例 34.3 第 6 条：`(a, {a}) ∈ f` 不分层，`a` 是参数 `&0`，`f` 是 `x`。有序对 `(a, s)` 写成
`{{a}, {a, s}}`，`s = {a}`。 -/
theorem not_stratified_pair_singleton :
    ¬Stratified (“x. ∃ q, (∃ r, (∀ w, w ∈ r ↔ w = &0 ∨ w = &0) ∧
      (∃ s t, (∀ w, w ∈ s ↔ w = &0 ∨ w = &0) ∧ (∀ w, w ∈ t ↔ w = &0 ∨ w = r) ∧
        (∀ w, w ∈ q ↔ w = s ∨ w = t))) ∧ q ∈ x” : SetTheorySemiproposition 1) := by
  rintro ⟨k, f, h⟩
  simp at h

/-! ### 定义 34.2：新基础系统 -/

/-- 定义 34.2：公式 `φ(x, p₁, …)` 的概括公理 `∀ p₁ ⋯ ∃ y ∀ x (x ∈ y ↔ φ)`。 -/
def comprehensionSchema (φ : SetTheorySemiproposition 1) : SetTheorySentence :=
  .univCl “∃ y, ∀ x, x ∈ y ↔ !φ x”

/-- 定义 34.2：新基础系统 NF。公理依次是 Foundation 的等号公理、外延公理和分层概括模式。 -/
inductive NF : SetTheory
  | equality : ∀ φ ∈ 𝗘𝗤 ℒₛₑₜ, NF φ
  | extensionality : NF “∀ x y, (∀ z, z ∈ x ↔ z ∈ y) → x = y”
  | comprehension (φ : SetTheorySemiproposition 1) : Stratified φ → NF (comprehensionSchema φ)

/-- 定义 34.2：`NF` 含等号的公理。 -/
instance : 𝗘𝗤 ℒₛₑₜ ⪯ NF := Entailment.WeakerThan.ofSubset NF.equality

/-! ### `NF` 的模型 -/

section model

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* NF]

/-- 定义 34.2：`NF` 的模型满足外延公理。 -/
lemma ext_eval (x y : V) (h : ∀ z, z ∈ x ↔ z ∈ y) : x = y := by
  have hx := Theory.models V NF NF.extensionality
  simp [models_iff] at hx
  exact hx x y h

/-- 定义 34.2：`NF` 的模型满足分层概括模式：对分层公式 `φ` 和参数的每个取值 `ε`，有集合 `y`，
它的元素恰好是使 `φ` 成立的 `x`。 -/
lemma comprehension_eval (φ : SetTheorySemiproposition 1) (hφ : Stratified φ) (ε : ℕ → V) :
    ∃ y : V, ∀ x, x ∈ y ↔ Semiformula.Eval ![x] ε φ := by
  have h := Theory.models V NF (NF.comprehension φ hφ)
  simp [models_iff, comprehensionSchema, Semiformula.eval_univCl] at h
  exact h ε

end model

end AC.Ch34
