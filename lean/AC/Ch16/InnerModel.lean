import AC.Ch16.WellOrder
import AC.Ch16.GCH
import AC.Ch16.Consistency
import AC.Ch23.Universe

/-!
# 可构造宇宙作为模型（引理 16.1，定理 16.2，定理 16.5 第 2 条，定理 16.6，定理 16.8 第 1 条）

本文件中正文的定理大多只写陈述；有证明的是定理 16.7"特别地"一句由三条陈述推出的 `relativeConsistencyGCH_of_models`
和定理 16.8 第 1 条的良序一句 `ltL_wellOrder_reals_of_VEqL`。与第 23 章一样，陈述在 Mathlib 的 `ZFSet` 中写出，说的是 Lean 中造出的
这一个集合论模型：结构 `(𝐋, ∈)` 是 `Constructible` 的元素组成的类型，属于关系是 `ZFSet` 的属于关系的限制。
正文的"`ZF ⊢ σ^𝐋`"在这里读作"`σ` 在 `(𝐋, ∈)` 中成立"（引理 15.1 第 1 条把两者连起来），`⊧*` 和 `⊧` 是
Foundation 的满足关系。

* 引理 16.1：`Reflection`，对 Foundation 的每个公式 `φ` 陈述。
* 定理 16.2：`ConstructibleInnerModel`，即第 23 章的 `AC.Ch23.IsInnerModel`（定义 15.7）用于 `𝐋`。
  其中传递和包含全部序数两条是定理 16.1 第 4 条（`constructible_transitive_ordinals`）。
* 定理 16.5 第 2 条：`ConstructibleChoice`，`(𝐋, ∈)` 满足 Foundation 的选择公理 `𝗔𝗖`。
* 定理 16.6：`VEqLImpliesGCH`（第 1 条）和 `ConstructibleGCH`（第 2 条，`(𝐋, ∈)` 满足句子 `gch`）。
* 定理 16.7 的"特别地"一句由上面三条陈述推出：`relativeConsistencyGCH_of_models`。`(𝐋, ∈)` 满足
  `𝗭𝗙`、`𝗔𝗖` 和 `gch` 时，它是 `𝗭𝗙𝗖` 加 `gch` 的模型，由可靠性定理（Foundation 的 `consistent_of_model`），
  这个理论相容。
* 定理 16.8 第 1 条：`ℕ^ℕ` 写成 `ZFSet` 中从 `ω` 到 `ω` 的函数组成的集合 `ZFSet.funs ZFSet.omega ZFSet.omega`。
  良序一句 `ltL_wellOrder_reals_of_VEqL` 由定理 16.5 第 1 条得到；可数性一句 `CountablePredecessorsOfVEqL`
  只有陈述，它要用凝聚引理。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Order Cardinal

namespace AC.Ch16

universe u

/-- 引理 16.1 的陈述（反射原理）：对每个公式 `φ(x₁, …, xₙ)` 和每个序数 `β`，有极限序数 `α > β`，使对 `L_α`
的任意元素 `a₁, …, aₙ`，`φ` 在 `(𝐋, ∈)` 中对它们成立当且仅当在 `(L_α, ∈)` 中成立。只有陈述，没有证明。 -/
def Reflection : Prop :=
  ∀ (n : ℕ) (φ : SetTheorySemisentence n) (β : Ordinal.{u}), ∃ α > β, IsSuccLimit α ∧
    ∀ a : Fin n → (L α : Set ZFSet.{u}),
      (Constructible.{u} ⊧/(fun i => (⟨a i, α, (a i).2⟩ : Constructible.{u})) φ ↔
        (L α : Set ZFSet.{u}) ⊧/a φ)

/-- 定理 16.2 的陈述：`𝐋` 是 ZF 的内模型：传递，包含全部序数，并且 `(𝐋, ∈)` 满足 ZF 的每条公理。
只有陈述，没有证明。 -/
def ConstructibleInnerModel : Prop := AC.Ch23.IsInnerModel Constructible.{u}

/-- 定理 16.5 第 2 条的陈述：`(𝐋, ∈)` 满足选择公理（Foundation 的 `𝗔𝗖`）。只有陈述，没有证明。 -/
def ConstructibleChoice : Prop := Constructible.{u}↓[ℒₛₑₜ] ⊧* 𝗔𝗖

/-- 定理 16.6 第 1 条的陈述：设每个集合都可构造。则对每个序数 `α`，`𝒫(ℵ_α) ⊆ L_{ℵ_{α+1}}`，
`2^{ℵ_α} = ℵ_{α+1}`，并且广义连续统假设成立：对每个无穷集 `X`，没有 `Y` 使 `|X| < |Y| < |𝒫(X)|`。
`ℵ_α` 作为集合是初始序数 `(ℵ_ α).ord.toZFSet`。只有陈述，没有证明。 -/
def VEqLImpliesGCH : Prop :=
  VEqL.{u} → ∀ o : Ordinal.{u},
    (∀ X : ZFSet.{u}, X ⊆ (ℵ_ o).ord.toZFSet → X ∈ L (ℵ_ (o + 1)).ord) ∧
      (2 : Cardinal.{u}) ^ ℵ_ o = ℵ_ (o + 1) ∧
      ∀ X : ZFSet.{u}, ℵ₀ ≤ X.card →
        ¬ ∃ Y : ZFSet.{u}, X.card < Y.card ∧ Y.card < (ZFSet.powerset X).card

/-- 定理 16.6 第 2 条的陈述：`(𝐋, ∈)` 满足广义连续统假设的句子 `gch`。只有陈述，没有证明。 -/
def ConstructibleGCH : Prop := Constructible.{u}↓[ℒₛₑₜ] ⊧ gch

/-- 定理 16.8 第 1 条的良序一句：设每个集合都可构造。则 `<_𝐋` 限制在 `ℕ^ℕ`（`ZFSet` 中从 `ω` 到 `ω` 的函数
组成的集合）上是良序。由定理 16.5 第 1 条，沿包含映射拉回。 -/
theorem ltL_wellOrder_reals_of_VEqL (h : VEqL.{u}) :
    IsWellOrder (ZFSet.funs ZFSet.omega ZFSet.omega : Set ZFSet.{u}) (fun x y => ltL x y) := by
  have := (ltL_wellOrder_of_VEqL h).1
  exact (RelEmbedding.preimage ⟨Subtype.val, Subtype.val_injective⟩ ltL).isWellOrder

/-- 定理 16.8 第 1 条的可数性一句的陈述：设每个集合都可构造。则 `ℕ^ℕ` 的每个元素在 `<_𝐋` 下前面只有可数多个
`ℕ^ℕ` 的元素。只有陈述，没有证明。 -/
def CountablePredecessorsOfVEqL : Prop :=
  VEqL.{u} → ∀ y ∈ ZFSet.funs ZFSet.omega.{u} ZFSet.omega,
    ((ZFSet.funs ZFSet.omega ZFSet.omega).sep fun x => ltL x y).card ≤ ℵ₀

/-- 定理 16.7"特别地"一句的证明，以定理 16.2、定理 16.5 第 2 条和定理 16.6 第 2 条的陈述为假设：
`(𝐋, ∈)` 满足 `𝗭𝗙`、`𝗔𝗖` 和 `gch`，所以它是 `𝗭𝗙𝗖` 加 `gch` 的模型，由可靠性定理这个理论相容。 -/
theorem relativeConsistencyGCH_of_models (h2 : ConstructibleInnerModel.{u})
    (h5 : ConstructibleChoice.{u}) (h6 : ConstructibleGCH.{u}) : RelativeConsistencyGCH := by
  intro _
  have : Constructible.{u}↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := h2.2.2
  have : Constructible.{u}↓[ℒₛₑₜ] ⊧* 𝗔𝗖 := h5
  have : Constructible.{u}↓[ℒₛₑₜ] ⊧* insert gch 𝗭𝗙𝗖 :=
    Semantics.ModelsSet.insert_iff.2 ⟨h6, inferInstance⟩
  exact consistent_of_model _ Constructible.{u}

end AC.Ch16
