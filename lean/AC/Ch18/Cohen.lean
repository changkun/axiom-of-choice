import AC.Ch18.Forcing
import AC.Ch16.GCH

/-!
# Cohen 实数与可数链条件（定理 18.4、18.5，推论 18.1）

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

例 18.1 的 `Fn I`、定义 18.7 的 `cohenReal` 和定义 18.8 的 `CCCIn` 在 `AC.Ch18.Forcing` 中。定理 18.4、
定理 18.5 的两条和推论 18.1 写成值为命题的定义，没有证明。连续统假设是第 16 章的句子 `Ch16.ch`，其中的
`ℝ` 换成 `𝒫(ω)`（定理 0.5.9），`Ch16.models_ch_iff` 说明它的意思；`κ = ω₂^M` 写成 `IsOmegaTwoIn M κ`。
-/

namespace AC.Ch18

universe u

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 定理 18.4：在定义 18.7 的情形下（`M` 是 ZF 的可数传递模型，`I ∈ M` 非空，`G` 是 `M` 上
`Fn(I × ω, 2)` 的脱殊滤子；按本章的约定，这个力迫偏序和它的序属于 `M`），`g = ⋃G` 是从 `I × ω` 到
`2` 的函数；每个 `c_a` 都不属于 `M`；`a ≠ b` 时 `c_a ≠ c_b`。只有陈述，没有证明。 -/
def CohenRealsNew : Prop :=
  ∀ (M I G : ZFSet.{u}), Ch15.IsCountableTransitiveModel 𝗭𝗙 M → I ∈ M → (∃ a, a ∈ I) →
    (Fn (I.prod ZFSet.omega)).carrier ∈ M → (Fn (I.prod ZFSet.omega)).le ∈ M →
    (Fn (I.prod ZFSet.omega)).IsGeneric M G →
      ZFSet.IsFunc (I.prod ZFSet.omega) two (ZFSet.sUnion G) ∧ (∀ a ∈ I, cohenReal G a ∉ M) ∧
        ∀ a ∈ I, ∀ b ∈ I, a ≠ b → cohenReal G a ≠ cohenReal G b

/-! ### 可数链条件 -/

/-- 定理 18.5 第 1 条：设 `M` 是 ZFC 的可数传递模型。对每个 `I ∈ M`，`Fn(I, 2)` 在 `M` 中满足可数链
条件。只有陈述，没有证明。 -/
def FnCCC : Prop :=
  ∀ M I : ZFSet.{u}, Ch15.IsCountableTransitiveModel 𝗭𝗙𝗖 M → I ∈ M → (Fn I).CCCIn M

/-- 定理 18.5 第 2 条：设 `M` 是 ZFC 的可数传递模型，`ℙ ∈ M`（它的序也属于 `M`）在 `M` 中满足可数链
条件，`G` 是 `M` 上的脱殊滤子。则 `M` 中的每个初始序数在 `M[G]` 中仍是初始序数。只有陈述，没有证明。 -/
def CCCPreservesCardinals : Prop :=
  ∀ (M : ZFSet.{u}) (ℙ : ForcingPoset.{u}) (G : ZFSet.{u}),
    Ch15.IsCountableTransitiveModel 𝗭𝗙𝗖 M →
    ℙ.carrier ∈ M → ℙ.le ∈ M → ℙ.CCCIn M → ℙ.IsGeneric M G →
      ∀ κ, IsInitialOrdinalIn M κ → IsInitialOrdinalIn (ℙ.ext M G) κ

/-! ### 连续统假设不成立的脱殊扩张 -/

/-- 推论 18.1 所用：`κ = ω₂^M`：`κ` 是 `M` 中的初始序数，`M` 中介于 `ω` 与 `κ` 之间的初始序数恰有一个，
即 `ω₁^M`。 -/
def IsOmegaTwoIn (M κ : ZFSet.{u}) : Prop :=
  IsInitialOrdinalIn M κ ∧ ∃ μ, (ZFSet.omega ∈ μ ∧ μ ∈ κ ∧ IsInitialOrdinalIn M μ) ∧
    ∀ ν, ZFSet.omega ∈ ν → ν ∈ κ → IsInitialOrdinalIn M ν → ν = μ

/-- 推论 18.1：设 `M` 是 ZFC 的可数传递模型，`κ = ω₂^M`，`G` 是 `M` 上 `Fn(κ × ω, 2)` 的脱殊滤子（这个
力迫偏序和它的序属于 `M`）。则 `M[G]` 非空，在 `M[G]` 中 ZFC 成立，`CH`（第 16 章的句子 `Ch16.ch`）不成立。
只有陈述，没有证明。 -/
def CohenNotCH : Prop :=
  ∀ (M κ G : ZFSet.{u}), Ch15.IsCountableTransitiveModel 𝗭𝗙𝗖 M → IsOmegaTwoIn M κ →
    (Fn (κ.prod ZFSet.omega)).carrier ∈ M → (Fn (κ.prod ZFSet.omega)).le ∈ M →
    (Fn (κ.prod ZFSet.omega)).IsGeneric M G →
      (∃ x, x ∈ (Fn (κ.prod ZFSet.omega)).ext M G) ∧
      ∀ [Nonempty ((Fn (κ.prod ZFSet.omega)).ext M G : Set ZFSet.{u})],
        ((Fn (κ.prod ZFSet.omega)).ext M G : Set ZFSet.{u})↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 ∧
          ¬((Fn (κ.prod ZFSet.omega)).ext M G : Set ZFSet.{u})↓[ℒₛₑₜ] ⊧ Ch16.ch

end AC.Ch18
