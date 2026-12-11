import AC.Ch26.Uniformization
import AC.Ch26.Descriptive
import AC.Ch26.Constructible
import AC.Ch26.Selection
import AC.Ch26.Applications
import AC.Ch26.Exercises

/-!
# 第 26 章 一致化与可测选择定理

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。标注为〔依赖选择〕的定理只有陈述，写成以
`AC.DependentChoice` 为前提的蕴含；标注为〔可数选择〕的引理 26.1 和命题 26.3 以
`AC.CountableChoice` 为假设。解析集、射影层级和射影决定性是第 25 章的 `AC.Ch25.IsAnalytic`、
`AC.Ch25.IsSigma1`、`AC.Ch25.IsPi1` 和 `AC.Ch25.ProjectiveDeterminacy`。

* `AC.Ch26.Uniformization`：截线、投影和一致化（定义 26.1），Borel 一致化，命题 26.1。
* `AC.Ch26.Descriptive`：定理 26.1 至 26.4、26.6 的陈述，定理 26.1 的"特别地"。
* `AC.Ch26.Constructible`：定理 26.5 的陈述，以第 16 章的可构造性公理 `AC.Ch16.VEqL` 为前提。
* `AC.Ch26.Selection`：集值映射的可测性（定义 26.2），定理 26.7。
* `AC.Ch26.Applications`：Lebesgue 可测集与 Mathlib 的 `volume`，引理 26.1，命题 26.2 的陈述，普遍可测和
  决策规则，Aumann 积分（定义 26.3），命题 26.3。
* `AC.Ch26.Exercises`：习题 26.9 的解答。
-/
