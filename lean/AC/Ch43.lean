import AC.Ch43.Computable
import AC.Ch43.Skolem
import AC.Ch43.Epsilon
import AC.Ch43.BarRecursion
import AC.Ch43.FixedPoint
import AC.Ch43.Exercises

/-!
# 第 43 章 计算机科学

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* `AC.Ch43.Computable`：例 43.1 的对角集合族，定理 43.1。
* `AC.Ch43.Skolem`：定义 43.1 的前束句子和 Skolem 化，定理 43.2，定理 43.3 和它的反方向。
* `AC.Ch43.Epsilon`：定理 43.4 证明中的普通数学。定理 43.4 本身只有数学陈述。
* `AC.Ch43.BarRecursion`：引理 43.1，定义 43.2，定理 43.5。
* `AC.Ch43.FixedPoint`：定理 43.6。
* `AC.Ch43.Exercises`：习题 43.8 的解答。
-/
