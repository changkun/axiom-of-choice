import AC.Ch12.Ultrafilter
import AC.Ch12.Ultraproduct
import AC.Ch12.Hyperreal
import AC.Ch12.ModelTheory
import AC.Ch12.Saturation
import AC.Ch12.Exercises

/-!
# 第 12 章 超滤子、超积与非标准分析

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。标注为〔超滤子引理〕〔可数选择〕
〔选择公理〕而照正文证明的定理，所需的原理是显式假设（`AC.UltrafilterLemma`、
`AC.CountableChoice`、`AC.AxiomOfChoice`），证明用到这个假设。一阶逻辑用 Mathlib 的
`FirstOrder.Language`，它的超积 `Filter.Product` 就是定义 12.2 的商结构。

* `AC.Ch12.Ultrafilter`：定义 12.1，定理 12.1、12.2。
* `AC.Ch12.Ultraproduct`：定义 12.2，命题 12.1，Łoś 定理（定理 12.3、12.4），推论 12.1。
* `AC.Ch12.Hyperreal`：定义 12.4，命题 12.2，定理 12.5，命题 12.3。
* `AC.Ch12.ModelTheory`：定理 12.6，命题 12.4，定义 12.5，定理 12.7 的陈述。
* `AC.Ch12.Saturation`：定理 12.7 的证明，照正文的证明思路。
* `AC.Ch12.Exercises`：习题 12.8 的解答。
-/
