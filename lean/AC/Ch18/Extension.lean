import AC.Ch18.Forcing

/-!
# 力迫定理与脱殊扩张定理（定理 18.2、18.3，只有陈述）

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

定理 18.2 的两条和定理 18.3 写成值为命题的定义，没有证明。定理 18.2 第 2 条由右推左的一半直接由
定义 18.6 得到，`holds_of_forces` 证明它。
-/

namespace AC.Ch18

universe u

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 定理 18.2 第 1 条：对每个公式 `φ(x₁, …, xₙ)`，有一个只依赖于 `φ` 的公式 `ψ`，使得对 ZF 的每个可数
传递模型 `M`、每个属于 `M` 的力迫偏序 `ℙ`（它的序也属于 `M`）、每个 `p ∈ ℙ` 和 `M` 中的名称
`τ₁, …, τₙ`，`p ⊩ φ(τ₁, …, τₙ)` 当且仅当 `ψ(ℙ, ≤, p, τ₁, …, τₙ)` 在 `M` 中成立。`v` 是 `M` 的元素
`ℙ, ≤, p, τ₁, …, τₙ` 组成的赋值。只有陈述，没有证明。 -/
def ForcingDefinable : Prop :=
  ∀ (n : ℕ) (φ : SetTheorySemisentence n), ∃ ψ : SetTheorySemisentence (3 + n),
    ∀ (M : ZFSet.{u}) (ℙ : ForcingPoset.{u}), Ch15.IsCountableTransitiveModel 𝗭𝗙 M →
      ℙ.carrier ∈ M → ℙ.le ∈ M → ∀ p ∈ ℙ.carrier, ∀ τ : Fin n → ZFSet.{u},
        (∀ i, τ i ∈ M ∧ ℙ.IsName (τ i)) → ∀ v : Fin (3 + n) → (M : Set ZFSet.{u}),
          (fun i => (v i : ZFSet.{u})) = Fin.append ![ℙ.carrier, ℙ.le, p] τ →
            (ℙ.Forces M p φ τ ↔ (M : Set ZFSet.{u}) ⊧/v ψ)

/-- 定理 18.2 第 2 条：设 `M` 是 ZF 的可数传递模型，`ℙ ∈ M`，`τ₁, …, τₙ` 是 `M` 中的名称，`G` 是 `M` 上
的脱殊滤子。则 `φ((τ₁)_G, …, (τₙ)_G)` 在 `M[G]` 中成立，当且仅当有 `p ∈ G` 使 `p ⊩ φ(τ₁, …, τₙ)`。
只有陈述，没有证明。 -/
def ForcingTruth : Prop :=
  ∀ (M : ZFSet.{u}) (ℙ : ForcingPoset.{u}), Ch15.IsCountableTransitiveModel 𝗭𝗙 M →
    ℙ.carrier ∈ M → ℙ.le ∈ M → ∀ (n : ℕ) (φ : SetTheorySemisentence n) (τ : Fin n → ZFSet.{u}),
      (∀ i, τ i ∈ M ∧ ℙ.IsName (τ i)) → ∀ G, ℙ.IsGeneric M G →
        (ℙ.Holds M G φ τ ↔ ∃ p ∈ G, ℙ.Forces M p φ τ)

/-- 定理 18.2 第 2 条由右推左的一半：有 `p ∈ G` 使 `p ⊩ φ(τ₁, …, τₙ)` 时，`φ((τ₁)_G, …, (τₙ)_G)` 在
`M[G]` 中成立。这由定义 18.6 直接得到。 -/
theorem holds_of_forces {M G : ZFSet.{u}} (ℙ : ForcingPoset.{u}) (hG : ℙ.IsGeneric M G)
    {n : ℕ} {φ : SetTheorySemisentence n} {τ : Fin n → ZFSet.{u}}
    (h : ∃ p ∈ G, ℙ.Forces M p φ τ) : ℙ.Holds M G φ τ := by
  obtain ⟨p, hp, hpφ⟩ := h
  exact hpφ G hG hp

/-- 定理 18.3：设 `M` 是 ZFC 的可数传递模型，`ℙ ∈ M` 是力迫偏序（它的序也属于 `M`），`G` 是 `M` 上的
脱殊滤子。则 `M[G]` 是 ZFC 的可数传递模型，`M ⊆ M[G]`，`G ∈ M[G]`，`M[G]` 与 `M` 的序数相同；包含 `M`
并以 `G` 为元素的 ZF 的传递模型都包含 `M[G]`。只有陈述，没有证明。 -/
def GenericExtensionTheorem : Prop :=
  ∀ (M : ZFSet.{u}) (ℙ : ForcingPoset.{u}) (G : ZFSet.{u}),
    Ch15.IsCountableTransitiveModel 𝗭𝗙𝗖 M →
    ℙ.carrier ∈ M → ℙ.le ∈ M → ℙ.IsGeneric M G →
      Ch15.IsCountableTransitiveModel 𝗭𝗙𝗖 (ℙ.ext M G) ∧ M ⊆ ℙ.ext M G ∧ G ∈ ℙ.ext M G ∧
        (∀ α : ZFSet.{u}, α.IsOrdinal → (α ∈ M ↔ α ∈ ℙ.ext M G)) ∧
        ∀ N : ZFSet.{u}, Ch15.IsTransitiveModel 𝗭𝗙 N → M ⊆ N → G ∈ N → ℙ.ext M G ⊆ N

end AC.Ch18
