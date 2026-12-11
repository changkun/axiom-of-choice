import AC.Ch44.Defs
import AC.Ch44.Threshold
import AC.Ch44.Segments
import AC.Ch44.EMX
import AC.Ch44.Compression
import AC.Ch44.Continuum
import AC.Ch44.Exercises

/-!
# 第 44 章 人工智能与机器学习

本章的声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* `AC.Ch44.Defs`：定义 44.1 至 44.4，相符的学习规则和普遍可分；`Shatters`、`HasVCDim` 与 Mathlib 的
  `Finset.Shatters`、`Finset.vcDim` 的关系。
* `AC.Ch44.Threshold`：命题 44.1（照正文证明），定理 44.1（只有陈述）。
* `AC.Ch44.Segments`：命题 44.2 的四条（照正文证明，良序是假设）。
* `AC.Ch44.EMX`：命题 44.3（照正文证明）。
* `AC.Ch44.Compression`：命题 44.4 的三条（照正文证明）。
* `AC.Ch44.Continuum`：定理 44.2 第 1 条的两半（照所引文章的论证证明），第 2 条（只有陈述）。
* `AC.Ch44.Exercises`：习题 44.8 的解答。

推论 44.1 是关于 ZFC 中的可证性的命题，没有 Lean 声明。
-/
