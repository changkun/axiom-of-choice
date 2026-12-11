import AC.Ch34.NF
import AC.Ch34.Sets
import AC.Ch34.Functions
import AC.Ch34.Formulas
import AC.Ch34.Cantor
import AC.Ch34.OperationT
import AC.Ch34.Specker
import AC.Ch34.Finite
import AC.Ch34.Models
import AC.Ch34.Exercises

/-!
# 第 34 章 新基础系统与正集合论

本章的定理都说某个形式系统能证明什么，Lean 中有两种写法，分在下面的文件里。

* `NF.lean`：分层公式 `Stratified`（定义 34.1）和理论 `NF`（定义 34.2），建立在 Foundation 的一阶逻辑上；
  例 34.3 的不分层的公式。
* `Sets.lean`：定理 34.1、34.2。两种写法：`NF ⊢ σ`，以及以外延公理和分层概括实例为假设、在任意
  结构 `(V, mem)` 中进行的论证。
* `Functions.lean`：单元素集、函数和等势，34.3 节所用。
* `Formulas.lean`：写句子所用的公式。
* `Cantor.lean`：定理 34.3 和推论 34.1，两种写法。
* `OperationT.lean`：引理 34.1，两种写法。
* `Specker.lean`：定理 34.4 和推论 34.2，只有陈述。
* `Finite.lean`：推论 34.2 的证明：有限集有良序，所以定理 34.4 第一句推出推论 34.2。
* `Models.lean`：以概括实例为假设的论证，假设可以同时成立的两个结构。
* `Exercises.lean`：习题 34.8 的解答。

这些文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。NF 是经典逻辑的理论，证明中用 Lean 的经典推理不改变所证的命题。
-/
