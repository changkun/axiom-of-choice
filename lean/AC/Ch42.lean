import AC.Ch42.Arrow
import AC.Ch42.Ultrafilter
import AC.Ch42.Computable
import AC.Ch42.Equity
import AC.Ch42.Equilibrium
import AC.Ch42.Exercises

/-!
# 第 42 章 经济学与社会选择理论

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。标注为〔超滤子引理〕的定理 42.4、42.5
以超滤子引理 `AC.UltrafilterLemma` 为显式假设，非主超滤子由第 12 章的定理 12.2 从它得到，证明不用
Mathlib 自己把滤子扩充成超滤子的 `Ultrafilter.of`。

* `AC.Ch42.Arrow`：定义 42.1 至 42.3，引理 42.1。
* `AC.Ch42.Ultrafilter`：定理 42.1 至 42.4，命题 42.1。
* `AC.Ch42.Computable`：命题 42.2，推论 42.1。
* `AC.Ch42.Equity`：定义 42.4，定理 42.5、42.6；定理 42.7 的三条只有陈述。
* `AC.Ch42.Equilibrium`：定义 42.5；定理 42.8 只有陈述，定理 42.9 以它为假设。
* `AC.Ch42.Exercises`：习题 42.9 的解答。
-/
