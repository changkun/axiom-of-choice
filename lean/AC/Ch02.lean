import AC.Ch02.Countable
import AC.Ch02.Sequences
import AC.Ch02.Dedekind
import AC.Ch02.Supremum
import AC.Ch02.Partition
import AC.Ch02.Exercises

/-!
# 第 2 章 选择公理的隐含使用（1874 至 1902）

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。标注为〔可数选择〕的定理把
可数选择公理 `AC.CountableChoice` 写成显式假设，证明中用到它的那一步有注释；
定理 2.10 把选择公理 `AC.AxiomOfChoice` 写成显式假设；标注为〔ZF〕的定理不带这样的假设。

* `AC.Ch02.Countable`：可数多个可数集的并集（定理 2.1），二元集的可数并（命题 2.1），
  实代数数可数（定理 2.2）。
* `AC.Ch02.Sequences`：在一点序列连续（定义 2.1），由区间中的点得到序列（定理 2.3），
  在一点连续与序列连续（定理 2.4、2.5），实数集上的可数选择的三种说法（定理 2.6）。
* `AC.Ch02.Dedekind`：Dedekind 无穷（定义 2.2），定理 2.7、2.8，引理 2.1，推论 2.1、2.2。
* `AC.Ch02.Supremum`：取上确界的规则（定理 2.9）。
* `AC.Ch02.Partition`：划分的块数不超过元素个数（定理 2.10）。
* `AC.Ch02.Exercises`：习题 2.8 的解答。
-/
