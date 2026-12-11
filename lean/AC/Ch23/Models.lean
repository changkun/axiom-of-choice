import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.ModelTheory.ElementaryMaps
import Foundation.FirstOrder.SetTheory.ZF.ZF

/-!
# 累积层级的层作为结构（定理 23.6、定理 23.10 第 2 条）

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。两个定理只写陈述，不含证明。两个陈述说的是累积层级的一层 `V_α` 和属于关系组成的结构，
建立在 Mathlib 的 `ZFSet` 上：它是 Mathlib 在 Lean 中造出的 ZFC 的模型，`ZFSet.vonNeumann α` 是
其中的 `V_α`（第 5 章）。陈述说的是这一个模型中的层，不是 ZFC 的可证性。

* 定理 23.6：`InaccessibleModel`。"满足 ZFC 的全部公理"用数理逻辑库 Foundation 写出：
  `ℒₛₑₜ` 是集合论的语言，`𝗭𝗙𝗖` 是 Foundation 的理论 ZFC，`M↓[ℒₛₑₜ] ⊧* T` 说结构 `M` 是 `T` 的模型
  （第 0.1、0.2 节）。`V_κ` 的属于关系是 `ZFSet` 的属于关系在 `V_κ` 上的限制。
* 定理 23.10 第 2 条：`KunenInconsistencyStage`。初等嵌入是 Mathlib 的 `M ↪ₑ[L] N`（第 12 章），
  语言 `setLanguage` 只有一个二元关系符号，在 `V_α` 上解释为属于关系。
-/

namespace AC.Ch23

universe u

/-- 定理 23.6 和定理 23.10 所用：累积层级的第 `α` 层 `V_α`，作为 `ZFSet` 的子集。 -/
def VStage (α : Ordinal.{u}) : Set ZFSet.{u} := {x | x ∈ ZFSet.vonNeumann α}

/-- 定理 23.6 所用：`κ` 是不可达基数时 `V_κ` 非空，空集属于它；所以 `InaccessibleModel` 中方括号里的
条件总成立。 -/
theorem nonempty_vStage {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) : Nonempty (VStage κ.ord) :=
  ⟨⟨∅, by simp [VStage, ZFSet.mem_vonNeumann, pos_iff_ne_zero, hκ.ne_zero]⟩⟩

section Inaccessible

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 定理 23.6 的陈述：设 `κ` 是不可达基数（Mathlib 的 `Cardinal.IsInaccessible`），则 `(V_κ, ∈)` 满足
ZFC 的全部公理。`V_κ` 非空（`nonempty_vStage`），这是 Foundation 谈论模型的前提，写成方括号中的条件。
只有陈述，没有证明。 -/
def InaccessibleModel : Prop :=
  ∀ κ : Cardinal.{u}, κ.IsInaccessible → ∀ [Nonempty (VStage κ.ord)],
    (VStage κ.ord)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖

end Inaccessible

section Kunen

/-- 定理 23.10 所用：集合论语言的关系符号，只有一个二元的属于符号。 -/
inductive MemSymbol : ℕ → Type
  | mem : MemSymbol 2

/-- 定理 23.10 所用：集合论的语言（Mathlib 的写法）：没有函数符号，只有属于符号。 -/
def setLanguage : _root_.FirstOrder.Language := ⟨fun _ => Empty, MemSymbol⟩

/-- 定理 23.10 所用：`ZFSet` 的每个子集都是这个语言的结构，属于符号解释为 `ZFSet` 的属于关系。 -/
instance setLanguageStructure (S : Set ZFSet.{u}) : setLanguage.Structure S where
  funMap := fun f => Empty.elim f
  RelMap := fun r v => match r with
    | .mem => (v 0 : ZFSet) ∈ (v 1 : ZFSet)

open scoped _root_.FirstOrder

/-- 定理 23.10 第 2 条的陈述：对每个序数 `ℓ`，从 `(V_{ℓ+2}, ∈)` 到自身的初等嵌入 `j` 都是恒等映射，
即不存在非平凡的初等嵌入。只有陈述，没有证明。 -/
def KunenInconsistencyStage : Prop :=
  ∀ (ℓ : Ordinal.{u}) (j : VStage (ℓ + 2) ↪ₑ[setLanguage] VStage (ℓ + 2)) (x : VStage (ℓ + 2)),
    j x = x

end Kunen

end AC.Ch23
