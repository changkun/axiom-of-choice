import AC.Ch16.Hierarchy
import AC.Ch23.Universe

/-!
# 可构造宇宙与可测基数、HOD（定理 23.9、定理 23.12）

本文件中正文的定理只写陈述，不含证明。它建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。

与 `AC.Ch23.Universe` 一样，陈述在 Mathlib 的 `ZFSet` 中写出，说的是 Lean 中造出的这一个集合论模型，
不是 ZF 中的可证性。可构造宇宙 `𝐋` 和可构造性公理 `𝐕 = 𝐋` 是第 16 章的 `AC.Ch16.Constructible`
和 `AC.Ch16.VEqL`，后者是关于 `ZFSet` 的命题：每个集合都可构造。

* 定理 23.9：`ScottTheorem`。可测基数是定义 23.2 的 `IsMeasurable`。
* 定理 23.12：`HODInnerModel`，即 `IsInnerModel`（定义 15.7）用于 `HOD`，再加上 `𝐋 ⊆ HOD`。
  其中包含全部序数一条是 `isHOD_toZFSet`。
-/

namespace AC.Ch23

universe u

/-- 定理 23.9（Scott 定理）的陈述：如果存在可测基数（定义 23.2），那么 `𝐕 ≠ 𝐋`，即不是每个集合都可构造。
只有陈述，没有证明。 -/
def ScottTheorem : Prop :=
  (∃ κ : Cardinal.{u}, IsMeasurable κ) → ¬ AC.Ch16.VEqL.{u}

/-- 定理 23.12 的陈述：`HOD` 是内模型，即传递、包含全部序数并且满足 ZF（`IsInnerModel`），并且包含
`𝐋` 的全部元素。只有陈述，没有证明。 -/
def HODInnerModel : Prop :=
  IsInnerModel {x : ZFSet.{u} | IsHOD x} ∧ AC.Ch16.Constructible.{u} ⊆ {x : ZFSet.{u} | IsHOD x}

end AC.Ch23
