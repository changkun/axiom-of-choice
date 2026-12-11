import AC.Ch05.WellOrder
import AC.Ch05.Ordinals
import AC.Ch05.OrderType
import AC.Ch05.Recursion
import AC.Ch05.Hierarchy
import AC.Ch05.Cardinals
import AC.Ch05.Scott
import AC.Ch05.Exercises

/-!
# 第 5 章 序数、基数与超限递归

本章的定理用三种写法，每个定理取与正文的陈述最接近的一种。

* 关于传递集和属于关系的定理（定理 5.3、5.4、5.6）建立在数理逻辑库 Foundation 上，写成
  `𝗭𝗙 ⊢ σ`：Foundation 的理论 `𝗭𝗙` 证明句子 `σ`，与第 0.2 至 0.4 节相同。
* 关于良序集、序型、递归、Hartogs 数和基数的定理建立在 Mathlib 上：集合写成类型，序数是 Mathlib 的
  `Ordinal`，即良序的序型，基数用 Mathlib 的 `Cardinal`。
* 定理 5.5、5.10、5.11 说的是 von Neumann 序数和累积层级，定理 5.17 第 2 条说的是 Scott 技巧给出的基数，
  建立在 Mathlib 在 Lean 中造出的 ZFC 的模型 `ZFSet` 上。

* `AC.Ch05.WellOrder`：定理 5.1、5.2。
* `AC.Ch05.Ordinals`：定义 5.4、定理 5.3、5.4、5.6（Foundation）。
* `AC.Ch05.OrderType`：定理 5.5（`ZFSet`）。
* `AC.Ch05.Recursion`：定理 5.8、推论 5.1、定理 5.9。定理 5.7 就是第 6 章的引理 6.1，
  见 `AC.Ch06.transfinite_recursion`。
* `AC.Ch05.Hierarchy`：定义 5.7、5.8，定理 5.10、5.11（`ZFSet`）。
* `AC.Ch05.Cardinals`：定义 5.9 至 5.11，定理 5.12 至 5.17。
* `AC.Ch05.Scott`：定义 5.11 第 2 条，定理 5.17 第 1、2 条的互推（`ZFSet`）。
* `AC.Ch05.Exercises`：习题 5.8 的解答。

Foundation 和 Mathlib 的证明到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean 没有检查
选择公理的使用。写成 `𝗭𝗙 ⊢ σ` 的定理，陈述本身说的是在不含选择公理的理论中可证。
-/
