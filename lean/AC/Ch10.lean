import AC.Ch10.MeasureProblem
import AC.Ch10.Vitali
import AC.Ch10.Bernstein
import AC.Ch10.Baire
import AC.Ch10.Exercises

/-!
# 第 10 章 不可测集

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。标注为〔选择公理〕的定理以
`AC.AxiomOfChoice.{0}` 为假设，标注为〔可数选择〕的以 `AC.CountableChoice.{0}` 为假设；
Lebesgue 外测度和 Lebesgue 可测集是第 0.6 节的 `AC.Sec06.lebesgueOuter` 和
`AC.Sec06.IsLebesgueMeasurable`。完全集、贫集和 Baire 性质是第 0.6 节的 `AC.Sec06.IsPerfectSet`、
`AC.Sec06.IsMeagerSet` 和 `AC.Sec06.HasBaireProperty`，本章用于 `ℝ`。

* `AC.Ch10.MeasureProblem`：测度问题（定义 10.1）、引理 10.1、命题 10.2，以及
  Lebesgue 测度解决了测度问题（`lebesgue_solvesMeasureProblem`）。
* `AC.Ch10.Vitali`：引理 10.2、Vitali 集（定义 10.2）、定理 10.1、引理 10.3、定理 10.2、
  推论 10.1、命题 10.1、定理 10.3。
* `AC.Ch10.Bernstein`：引理 10.4、Bernstein 集（定义 10.3）、定理 10.4、定理 10.5。
* `AC.Ch10.Baire`：命题 10.3。
* `AC.Ch10.Exercises`：习题 10.10 的解答。
-/
