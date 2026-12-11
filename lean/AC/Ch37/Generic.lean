import AC.Ch18.Forcing
import AC.Ch18.Extension

/-!
# 脱殊多宇宙与小力迫（定义 37.1，命题 37.1，定理 37.3）

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

与第 18 章一样，集合是 Mathlib 的 `ZFSet` 的元素；可数传递模型是第 15 章的
`Ch15.IsCountableTransitiveModel`，力迫偏序、脱殊滤子和脱殊扩张 `ℙ.ext M G` 是第 18 章的定义，
"`ℙ ∈ M`"写成 `ℙ.carrier ∈ M` 和 `ℙ.le ∈ M`。

* 定义 37.1：`InGenericMultiverse M N`，`N ∈ 𝒱_M`，写成归纳定义的谓词，即满足两条的最小的谓词。
* 命题 37.1：`GenericMultiverseZFC`（只有陈述）；`genericMultiverseZFC_of_genericExtension` 照正文的证明
  由定理 18.3（第 18 章的 `GenericExtensionTheorem`，只有陈述，这里是假设）推出它。
* 定理 37.3：`IsMeasurableIn N κ` 是定义 23.2 在传递集 `N` 中的写法，"在 `N` 中"写成量词取遍 `N` 的元素，
  与第 18 章的 `IsInitialOrdinalIn` 相同；`SmallForcingPreservesMeasurable` 是定理的陈述（只有陈述）。
-/

namespace AC.Ch37

universe u

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-! ### 定义 37.1 和命题 37.1 -/

/-- 定义 37.1：由 `M` 生成的脱殊多宇宙 `𝒱_M`，`InGenericMultiverse M N` 读作 `N ∈ 𝒱_M`。它是满足两条的
最小的谓词：`M ∈ 𝒱_M`；`N` 是 ZFC 的可数传递模型，`ℙ ∈ N`，`G` 是 `N` 上的脱殊滤子时，`N` 与 `N[G]`
中有一个属于 `𝒱_M`，另一个也属于 `𝒱_M`。 -/
inductive InGenericMultiverse (M : ZFSet.{u}) : ZFSet.{u} → Prop
  /-- 定义 37.1 第 1 条：`M ∈ 𝒱_M`。 -/
  | base : InGenericMultiverse M M
  /-- 定义 37.1 第 2 条：`N ∈ 𝒱_M` 推出 `N[G] ∈ 𝒱_M`。 -/
  | up (N : ZFSet.{u}) (ℙ : Ch18.ForcingPoset.{u}) (G : ZFSet.{u}) :
      Ch15.IsCountableTransitiveModel 𝗭𝗙𝗖 N → ℙ.carrier ∈ N → ℙ.le ∈ N → ℙ.IsGeneric N G →
        InGenericMultiverse M N → InGenericMultiverse M (ℙ.ext N G)
  /-- 定义 37.1 第 2 条：`N[G] ∈ 𝒱_M` 推出 `N ∈ 𝒱_M`。 -/
  | down (N : ZFSet.{u}) (ℙ : Ch18.ForcingPoset.{u}) (G : ZFSet.{u}) :
      Ch15.IsCountableTransitiveModel 𝗭𝗙𝗖 N → ℙ.carrier ∈ N → ℙ.le ∈ N → ℙ.IsGeneric N G →
        InGenericMultiverse M (ℙ.ext N G) → InGenericMultiverse M N

/-- 命题 37.1 的陈述：设 `M` 是 ZFC 的可数传递模型。则 `𝒱_M` 的每个元素都是 ZFC 的可数传递模型；
特别地，选择公理（Foundation 的 `Axiom.choice`）在 `𝒱_M` 的每个宇宙中成立。只有陈述，没有证明。 -/
def GenericMultiverseZFC : Prop :=
  ∀ M : ZFSet.{u}, Ch15.IsCountableTransitiveModel 𝗭𝗙𝗖 M → ∀ N : ZFSet.{u},
    InGenericMultiverse M N → Ch15.IsCountableTransitiveModel 𝗭𝗙𝗖 N ∧
      ∀ [Nonempty (N : Set ZFSet.{u})], (N : Set ZFSet.{u})↓[ℒₛₑₜ] ⊧ Axiom.choice

/-- 命题 37.1 的证明：由定理 18.3 推出命题 37.1。对 `𝒱_M` 的归纳定义归纳：`M` 和第 2 条中的 `N` 按假设
是 ZFC 的可数传递模型，`N[G]` 由定理 18.3 也是。 -/
theorem genericMultiverseZFC_of_genericExtension (h183 : Ch18.GenericExtensionTheorem.{u}) :
    GenericMultiverseZFC.{u} := by
  intro M hM N hN
  have hctm : Ch15.IsCountableTransitiveModel 𝗭𝗙𝗖 N := by
    induction hN with
    | base => exact hM
    | up N ℙ G hN' hℙ hle hG _ _ => exact (h183 N ℙ G hN' hℙ hle hG).1
    | down N ℙ G hN' _ _ _ _ _ => exact hN'
  refine ⟨hctm, ?_⟩
  intro _
  -- 选择公理是 `𝗭𝗙𝗖` 的一条公理。
  have : (N : Set ZFSet.{u})↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := hctm.1.2.2
  exact Theory.models _ 𝗔𝗖 (Set.mem_singleton _)

/-! ### 定理 37.3 -/

/-- 定理 37.3 所用（定义 23.2 在 `N` 中）：在传递集 `N` 中 `κ` 是可测基数：`κ` 是 `N` 中的初始序数，
大于 `ω`；有 `U ∈ N`，`N` 认为它是 `κ` 上 κ 完备的非主超滤子：`U` 的成员是 `κ` 的子集，`∅ ∉ U`，
`U` 对两个成员的交封闭，`N` 中的每个 `X ⊆ κ` 与它的补集有一个属于 `U`，`N` 中包含 `U` 的成员的
`Y ⊆ κ` 属于 `U`，单元素集不属于 `U`，`N` 中由 `U` 的成员组成的序列 `(s ξ)_{ξ<γ}`（`0 < γ < κ`）的交
属于 `U`。 -/
def IsMeasurableIn (N κ : ZFSet.{u}) : Prop :=
  Ch18.IsInitialOrdinalIn N κ ∧ ZFSet.omega ∈ κ ∧ ∃ U ∈ N,
    (∀ X ∈ U, X ⊆ κ) ∧ ∅ ∉ U ∧ (∀ X ∈ U, ∀ Y ∈ U, X ∩ Y ∈ U) ∧
    (∀ X ∈ N, X ⊆ κ → X ∈ U ∨ κ \ X ∈ U) ∧
    (∀ X ∈ U, ∀ Y ∈ N, X ⊆ Y → Y ⊆ κ → Y ∈ U) ∧ (∀ a : ZFSet.{u}, {a} ∉ U) ∧
    ∀ γ ∈ κ, γ ≠ ∅ → ∀ s ∈ N, ZFSet.IsFunc γ U s →
      κ.sep (fun x => ∀ ξ X, ZFSet.pair ξ X ∈ s → x ∈ X) ∈ U

/-- 定理 37.3（Lévy、Solovay）的陈述：设 `M` 是 ZFC 的可数传递模型，在 `M` 中 `κ` 是可测基数，`ℙ ∈ M` 是
力迫偏序（它的序也属于 `M`），在 `M` 中 `ℙ` 的基数小于 `κ`（`M` 中有从 `ℙ` 到某个 `μ < κ` 的单射），
`G` 是 `M` 上的脱殊滤子。则在 `M[G]` 中 `κ` 仍是可测基数。只有陈述，没有证明。 -/
def SmallForcingPreservesMeasurable : Prop :=
  ∀ (M : ZFSet.{u}) (ℙ : Ch18.ForcingPoset.{u}) (G κ : ZFSet.{u}),
    Ch15.IsCountableTransitiveModel 𝗭𝗙𝗖 M → ℙ.carrier ∈ M → ℙ.le ∈ M → IsMeasurableIn M κ →
      (∃ μ ∈ κ, ∃ f ∈ M, Ch18.IsInjection ℙ.carrier μ f) → ℙ.IsGeneric M G →
        IsMeasurableIn (ℙ.ext M G) κ

end AC.Ch37
