import AC.Sec06.Algebra
import AC.Sec06.Topology
import AC.Sec06.Measure
import AC.Sec06.Normed

/-!
# 第 0.6 节 后面各章用到的其他学科背景

本节的 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。只有定理 0.6.7 的标注是
〔可数选择〕，它的第 1、2 条以可数选择公理 `AC.CountableChoice` 为假设；其余定理都是〔ZF〕。

* `AC.Sec06.Algebra`：有限集张成的向量空间有基（定理 0.6.1）、自由群（定理 0.6.2）、
  极大理想是素理想（定理 0.6.3）。
* `AC.Sec06.Topology`：闭区间是紧的（定理 0.6.4）、可分完备度量空间的 Baire 纲定理（定理 0.6.5），
  以及贫集、Baire 性质和完全集的定义，第 10、22、24、25 章用的都是这些定义。
* `AC.Sec06.Measure`：Lebesgue 外测度的初等性质（定理 0.6.6）、Lebesgue 测度（定理 0.6.7）。
* `AC.Sec06.Normed`：有界与连续（定理 0.6.8）。

可计算性与算术层级一段没有编号的定理，这里没有声明。
-/
