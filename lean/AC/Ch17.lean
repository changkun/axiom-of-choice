import AC.Ch17.Universe
import AC.Ch17.Sets
import AC.Ch17.Rigid
import AC.Ch17.Pure
import AC.Ch17.Symmetric
import AC.Ch17.Formulas
import AC.Ch17.Axioms
import AC.Ch17.AtomSets
import AC.Ch17.Fraenkel
import AC.Ch17.Socks
import AC.Ch17.Mostowski
import AC.Ch17.MostowskiCount
import AC.Ch17.Exercises

/-!
# 第 17 章 置换模型

本章的 Lean 代码在 Lean 中造出带原子的集合论的一个模型 `Obj A`（原子组成的集合是类型 `A`），
再在其中定义置换的作用、正规滤子和置换模型，证明三个具体模型中的不存在性定理。定理说的是这个在
Lean 中造出的模型，与 Mathlib 的 `ZFSet` 一样，不是关于 `ZFA` 中可证性的定理。

本章的文件建立在 Mathlib 上，有几个还用到 Foundation。它们到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。

* `AC.Ch17.Universe`：带原子的宇宙 `Obj A`，属于关系，外延公理，`∈` 归纳，置换的作用（定义 17.1、17.3）。
* `AC.Ch17.Sets`：有序对、自然数、分离、幂集、函数和线序，引理 17.1 第 1 至 4 条，纯集合。
* `AC.Ch17.Rigid`：命题 17.1。
* `AC.Ch17.Pure`：定义 17.2 的层，命题 17.2。
* `AC.Ch17.Symmetric`：定义 17.4、17.5，引理 17.2、17.3，定理 17.1 第 1、2 条。
* `AC.Ch17.Formulas`：引理 17.1 第 5 条，以及它在置换模型中的形式。
* `AC.Ch17.Axioms`：定理 17.1 第 3 条。
* `AC.Ch17.AtomSets`：由原子组成的集合，原子之间的关系。
* `AC.Ch17.Fraenkel`：基本 Fraenkel 模型，引理 17.4，定理 17.2。
* `AC.Ch17.Socks`：第二 Fraenkel 模型，定理 17.3。
* `AC.Ch17.Mostowski`、`AC.Ch17.MostowskiCount`：Mostowski 有序模型，例 17.4，引理 17.5，定理 17.4。
* `AC.Ch17.Exercises`：习题 17.8 的解答。
-/
