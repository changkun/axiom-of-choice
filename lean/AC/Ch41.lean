import AC.Ch41.Kolmogorov
import AC.Ch41.Coin
import AC.Ch41.Finite
import AC.Ch41.Control
import AC.Ch41.Hats
import AC.Ch41.Exercises

/-!
# 第 41 章 概率论与统计学

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。选择原理是显式的假设：定理 41.1 以
`AC.AxiomOfChoice` 为假设，定理 41.2、命题 41.1 和推论 41.2 以 `AC.CountableChoice` 为假设，定理 41.4 以
`AC.UltrafilterLemma` 为假设；标注为〔依赖选择〕的命题 41.2 第 1、3 条和定理 41.5 只有陈述，写成以
`AC.DependentChoice` 为前提的蕴含。测度论沿用第 0.6 节的 `AC.Sec06.IsSigmaAlgebra`、`AC.Sec06.IsMeasureOn`、
`AC.Sec06.IsLebesgueMeasurable` 和 `AC.Sec06.lebesgueOuter`。

* `AC.Ch41.Kolmogorov`：Kolmogorov 公理（定义 41.1），转盘的旋转，定理 41.1，Lebesgue 测度的旋转不变性，
  命题 41.1。
* `AC.Ch41.Coin`：二进制展开 `b`，定理 41.2，定理 41.3。
* `AC.Ch41.Finite`：有限可加的概率测度（定义 41.2），密度，沿超滤子的极限，定理 41.4，推论 41.1。
* `AC.Ch41.Control`：命题 41.2，定理 41.5 的陈述。
* `AC.Ch41.Hats`：定理 41.6，推论 41.2。
* `AC.Ch41.Exercises`：习题 41.9 的解答。
-/
