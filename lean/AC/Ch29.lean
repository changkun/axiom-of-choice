import AC.Ch29.Series
import AC.Ch29.Continuation
import AC.Ch29.Minimum
import AC.Ch29.Rectangles
import AC.Ch29.Lagarias
import AC.Ch29.Bounds
import AC.Ch29.Exercises

/-!
# 第 29 章 黎曼猜想在 ZFC 中的形式陈述

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，它的实数、复数和分析都是这样，所以这里 Lean 没有检查选择公理的使用，
本章标注〔ZF〕的定理，Lean 证实的是论证的每一步成立，不是它们在 ZF 中可证。

Mathlib 的实数是有理数的 Cauchy 序列的等价类，不是第 0.4 节的 Dedekind 分割；复数是实数的有序对，
`Complex.exp` 由幂级数定义，`Real.log` 是 `exp` 在正实数上的反函数，与定义 29.1 一致。
Mathlib 的 `riemannZeta` 由一个积分表示构造，在 `s = 1` 处取一个约定的值；
`riemannZeta_continuation` 说明它在 `ℂ ∖ {1}` 上全纯，在 `Re s > 1` 上等于定义 29.2 的级数，
并且每个有这两条性质的函数在 `ℂ ∖ {1}` 上都等于它，所以它就是定义 29.4 的 ζ 函数；
定理 29.4 的 `zeta_continuation` 由它得到。

* `AC.Ch29.Series`：定义 29.1、29.2，定理 29.1，定理 29.2 的三条，`η` 的定义。
* `AC.Ch29.Continuation`：定理 29.3、29.4，定义 29.4，定义 29.5 与 Mathlib 的 `RiemannHypothesis` 的等价，
  命题 29.1。
* `AC.Ch29.Minimum`：定理 29.5。
* `AC.Ch29.Rectangles`：定理 29.6 证明的第 1、2 步。
* `AC.Ch29.Lagarias`：定义 29.6，定理 29.7（只有陈述）。
* `AC.Ch29.Bounds`：命题 29.2 证明中的有理上界和等价。
* `AC.Ch29.Exercises`：习题 29.8 的解答。

定理 29.6、命题 29.2、推论 29.1、定理 29.8 和推论 29.2 说的是 ZF 的可证性和算术句子的形式，
没有 Lean 声明；`Rectangles` 和 `Bounds` 只是定理 29.6 和命题 29.2 的证明中关于实数和复数的部分。
-/
