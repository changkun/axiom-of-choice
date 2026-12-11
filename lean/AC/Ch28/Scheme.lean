import Foundation.SecondOrder.Arithmetic.ACA0
import Foundation.SecondOrder.Tarski.Basic
import Foundation.FirstOrder.Arithmetic.Basic.Model
import AC.Defs
import AC.Sec05

/-!
# 第 28 章 二阶算术与选择模式

二阶算术的语言、公式和理论 `𝗭₂` 取自数理逻辑库 Foundation（`FFL.SecondOrder`）。
公式 `Semiformula ℒₒᵣ Ξ ξ N n` 的自由集合变元以 `Ξ` 为指标，自由数变元以 `ξ` 为指标，
另有 `N` 个约束的集合变元和 `n` 个约束的数变元。结构 `𝓢↓[ℒₒᵣ]` 的数的论域是 `ℕ`，
集合变元取遍 `𝓢 : Set (Set ℕ)`；`𝓢 = Set.univ` 时是标准结构。`Semiformula.Eval 𝓢 F f E e φ`
是 `φ` 在其中的真值，`F`、`f`、`E`、`e` 依次是自由集合变元、自由数变元、约束集合变元和约束数变元的值。

* 定义 28.1：`Z2`，即 Foundation 的 `𝗭₂` 加上 `memCongr`。
* 命题 28.1：`StandardStructureSound`（只有陈述）。
* 引理 28.1 第 1 条：`IsBounded`、`IsSigma01`、`Sigma01CA`、`ACA`、`Sigma01CAProvesACA`（只有陈述），写在
  Foundation 的 `TheoryRestrictedComprehension` 上：理论加上对概括规则的例证的限制。
* 例 28.1 第 2 条：`column`。
* 命题 28.2：`choiceScheme_of_countableChoice`。
-/

namespace AC.Ch28

open FFL FFL.SecondOrder

/-! ### 二阶算术 -/

/-- 定义 28.1：等号对属于关系的替换，相等的数属于同样的集合。Foundation 的等号是语言中的
一个关系符号，`𝗣𝗔⁻` 中的等号公理只涉及 `+`、`·`、`<` 和等号本身，这一条补上属于关系。 -/
def memCongr : Sentence ℒₒᵣ := S“∀² X, ∀ x y, x = y → x ∈ X → y ∈ X”

/-- 定义 28.1：二阶算术 `Z₂`。Foundation 的 `𝗭₂` 由 `𝗣𝗔⁻` 和归纳公理组成，概括模式是它的演算中
引入集合存在量词的规则，规则允许用任何公式 `ψ(n)` 定义的集合 `{n : ψ(n)}` 作为例证。 -/
def Z2 : Theory ℒₒᵣ := insert memCongr 𝗭₂

/-- 命题 28.1：`Z₂` 的每个定理在标准结构 `(ℕ, 𝒫(ℕ), +, ·, 0, 1, <)` 中成立。
标准结构是 `(Set.univ : Set (Set ℕ))↓[ℒₒᵣ]`：集合变元取遍 `ℕ` 的全部子集。 -/
def StandardStructureSound : Prop :=
  ∀ σ : Sentence ℒₒᵣ, Z2 ⊢ σ → (Set.univ : Set (Set ℕ))↓[ℒₒᵣ] ⊧ σ

/-! ### 引理 28.1 第 1 条 -/

/-- 28.2 节：有界量词公式，不含集合量词。原子公式和它们的否定、`⊤`、`⊥`、合取、析取，以及有界的
数量词 `∀ m < t, φ` 和 `∃ m < t, φ`，分别写成 `∀¹ (¬ #0 < t ⋎ φ)` 和 `∃¹ (#0 < t ⋏ φ)`，其中项 `t` 在
新的约束变元 `#0` 引入之前就已写出（`Rew.bShift t`），所以不含 `#0`。 -/
inductive IsBounded : {N n : ℕ} → Semiformula ℒₒᵣ ℕ ℕ N n → Prop
  | rel {N n k : ℕ} (R : FirstOrder.Language.Rel ℒₒᵣ k) (v : Fin k → FirstOrder.Semiterm ℒₒᵣ ℕ n) :
      IsBounded (Semiformula.rel (Ξ := ℕ) (N := N) R v)
  | nrel {N n k : ℕ} (R : FirstOrder.Language.Rel ℒₒᵣ k) (v : Fin k → FirstOrder.Semiterm ℒₒᵣ ℕ n) :
      IsBounded (Semiformula.nrel (Ξ := ℕ) (N := N) R v)
  | bvar {N n : ℕ} (X : Fin N) (t : FirstOrder.Semiterm ℒₒᵣ ℕ n) :
      IsBounded (Semiformula.bvar (L := ℒₒᵣ) (Ξ := ℕ) X t)
  | nbvar {N n : ℕ} (X : Fin N) (t : FirstOrder.Semiterm ℒₒᵣ ℕ n) :
      IsBounded (Semiformula.nbvar (L := ℒₒᵣ) (Ξ := ℕ) X t)
  | fvar {N n : ℕ} (X : ℕ) (t : FirstOrder.Semiterm ℒₒᵣ ℕ n) :
      IsBounded (Semiformula.fvar (L := ℒₒᵣ) (N := N) X t)
  | nfvar {N n : ℕ} (X : ℕ) (t : FirstOrder.Semiterm ℒₒᵣ ℕ n) :
      IsBounded (Semiformula.nfvar (L := ℒₒᵣ) (N := N) X t)
  | verum {N n : ℕ} : IsBounded (Semiformula.verum : Semiformula ℒₒᵣ ℕ ℕ N n)
  | falsum {N n : ℕ} : IsBounded (Semiformula.falsum : Semiformula ℒₒᵣ ℕ ℕ N n)
  | and {N n : ℕ} {φ ψ : Semiformula ℒₒᵣ ℕ ℕ N n} :
      IsBounded φ → IsBounded ψ → IsBounded (Semiformula.and φ ψ)
  | or {N n : ℕ} {φ ψ : Semiformula ℒₒᵣ ℕ ℕ N n} :
      IsBounded φ → IsBounded ψ → IsBounded (Semiformula.or φ ψ)
  | ball {N n : ℕ} (t : FirstOrder.Semiterm ℒₒᵣ ℕ n) {φ : Semiformula ℒₒᵣ ℕ ℕ N (n + 1)} :
      IsBounded φ → IsBounded (Semiformula.all₁ (Semiformula.or
        (Semiformula.nrel (FirstOrder.Language.ORing.Rel.lt : FirstOrder.Language.Rel ℒₒᵣ 2)
          ![FirstOrder.Semiterm.bvar 0, FirstOrder.Rew.bShift t]) φ))
  | bex {N n : ℕ} (t : FirstOrder.Semiterm ℒₒᵣ ℕ n) {φ : Semiformula ℒₒᵣ ℕ ℕ N (n + 1)} :
      IsBounded φ → IsBounded (Semiformula.exs₁ (Semiformula.and
        (Semiformula.rel (FirstOrder.Language.ORing.Rel.lt : FirstOrder.Language.Rel ℒₒᵣ 2)
          ![FirstOrder.Semiterm.bvar 0, FirstOrder.Rew.bShift t]) φ))

/-- 28.2 节：`Σ⁰₁` 公式，形如 `∃ m, θ`，`θ` 是有界量词公式；有界量词公式本身也算在内，它与在前面
添一个不起作用的 `∃ m` 等价。 -/
inductive IsSigma01 : {N n : ℕ} → Semiformula ℒₒᵣ ℕ ℕ N n → Prop
  | bounded {N n : ℕ} {φ : Semiformula ℒₒᵣ ℕ ℕ N n} : IsBounded φ → IsSigma01 φ
  | exs {N n : ℕ} {φ : Semiformula ℒₒᵣ ℕ ℕ N (n + 1)} :
      IsBounded φ → IsSigma01 (Semiformula.exs₁ φ)

/-- 引理 28.1 第 1 条：`Z2` 的公理（`𝗣𝗔⁻`、归纳公理和 `memCongr`）加上 `Σ⁰₁` 概括。概括写成 Foundation 的
`TheoryRestrictedComprehension`：演算中引入集合存在量词的规则只许用 `Σ⁰₁` 公式定义的集合作例证。 -/
def Sigma01CA : TheoryRestrictedComprehension ℒₒᵣ where
  theory := Z2
  comprehension := IsSigma01

/-- 定义 28.4 第 1 条：`ACA₀`，即 `Z2` 的公理加上算术概括：例证限于不含集合量词的公式。 -/
def ACA : TheoryRestrictedComprehension ℒₒᵣ where
  theory := Z2
  comprehension := Semiformula.IsSecondOrderQuantifierFree

/-- 引理 28.1 第 1 条：`Σ⁰₁` 概括推出算术概括，即 `ACA` 的每个定理都是 `Sigma01CA` 的定理。 -/
def Sigma01CAProvesACA : Prop := ∀ σ : Sentence ℒₒᵣ, ACA ⊢ σ → Sigma01CA ⊢ σ

/-! ### 选择模式 -/

/-- 例 28.1 第 2 条：集合 `Z` 的第 `n` 列 `(Z)ₙ = {m : J(m, n) ∈ Z}`，`J` 是例 0.5.2 的配对函数。 -/
def column (Z : Set ℕ) (n : ℕ) : Set ℕ := {m | AC.Sec05.J m n ∈ Z}

/-- 命题 28.2 的证明中的 `Z = {J(m, n) : m ∈ Yₙ}`：它的第 `n` 列是 `Yₙ`，因为 `J` 是单射。 -/
theorem column_pack (Y : ℕ → Set ℕ) (n : ℕ) :
    column {k | ∃ m n, k = AC.Sec05.J m n ∧ m ∈ Y n} n = Y n := by
  ext m
  constructor
  · rintro ⟨m', n', h, hm'⟩
    obtain ⟨rfl, rfl⟩ := AC.Sec05.J_injective h
    exact hm'
  · intro hm
    exact ⟨m, n, rfl, hm⟩

/-- 命题 28.2：设 `η(n, Y)` 是二阶算术的语言中的任意公式，约束数变元 `#0` 是 `n`，约束集合变元
`#0` 是 `Y`，其余的自由变元是参数，取值 `F`、`f`。在标准结构中，如果对每个 `n` 都有 `Y ⊆ ℕ` 使
`η(n, Y)`，那么有 `Z ⊆ ℕ` 使对每个 `n` 都有 `η(n, (Z)ₙ)`。可数选择公理是假设，证明照正文。 -/
theorem choiceScheme_of_countableChoice (hCC : CountableChoice.{0})
    (η : Semiformula ℒₒᵣ ℕ ℕ 1 1) (F : ℕ → Set ℕ) (f : ℕ → ℕ)
    (h : ∀ n, ∃ Y : Set ℕ, Semiformula.Eval Set.univ F f ![Y] ![n] η) :
    ∃ Z : Set ℕ, ∀ n, Semiformula.Eval Set.univ F f ![column Z n] ![n] η := by
  -- `A n = {Y ⊆ ℕ : η(n, Y)}` 非空；由可数选择公理取 `Yₙ ∈ A n`。
  obtain ⟨Y, hY⟩ := hCC (fun n => {Y : Set ℕ | Semiformula.Eval Set.univ F f ![Y] ![n] η}) h
  -- `Z = {J(m, n) : m ∈ Yₙ}` 的第 `n` 列就是 `Yₙ`。
  refine ⟨{k | ∃ m n, k = AC.Sec05.J m n ∧ m ∈ Y n}, fun n => ?_⟩
  rw [column_pack]
  exact hY n

end AC.Ch28
