import AC.Ch22.Nested
import AC.Ch22.Hilbert
import AC.Ch22.Polish
import AC.Ch22.Dependent
import AC.Ch22.Baire
import AC.Ch22.Additive
import AC.Ch22.Dual
import AC.Ch22.Exercises

/-!
# 第 22 章 依赖选择公理下的分析

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。标注为〔可数选择〕或〔依赖选择〕的
定理以 `AC.CountableChoice` 或 `AC.DependentChoice` 为显式假设；标注为〔ZF〕的定理没有假设。
完备度量空间按第 0.6 节写成 `IsSeqComplete`（每个 Cauchy 序列都收敛），不用 Mathlib 的
`CompleteSpace`，因为后者在 ZF 中更强。例外是以选择原理为假设的定理 22.3 第 1、4 条、定理 22.5
和推论 22.1 第 3 条中商空间的完备性：它们沿用第 7 章和第 9 章的 `CompleteSpace`，有可数选择公理时
两者一致。

* `AC.Ch22.Nested`：引理 22.1，命题 22.1。
* `AC.Ch22.Hilbert`：定理 22.1，定理 22.3 第 5 条。
* `AC.Ch22.Polish`：引理 22.2，定理 22.2。
* `AC.Ch22.Dependent`：定理 22.3 第 2 至 4 条（第 1 条是第 7 章的 `AC.Ch07.baire_of_dependentChoice`）。
* `AC.Ch22.Baire`：22.5 节的条件 `CantorBaire`，定理 22.5；贫集和 Baire 性质是第 0.6 节的
  `AC.Sec06.IsMeagerSet` 和 `AC.Sec06.HasBaireProperty`。
* `AC.Ch22.Additive`：定理 22.4，包括它的证明思路中的"第二个事实"。
* `AC.Ch22.Dual`：推论 22.1，以及在 `AC` 中 22.5 节的条件不成立（`not_cantorBaire`）。
* `AC.Ch22.Exercises`：习题 22.9 的解答。
-/
