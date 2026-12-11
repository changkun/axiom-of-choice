import AC.Ch24.OpenGames
import AC.Ch24.Choice
import AC.Ch24.Regularity
import AC.Ch24.BanachMazur
import AC.Ch24.LargeCardinals
import AC.Ch24.Exercises

/-!
# 第 24 章 决定性公理

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上，定理 24.9 的陈述经由第 23 章还用到 Foundation。
Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean 没有检查选择公理的使用。博弈、策略和决定的博弈沿用第 14 章的
`AC.Ch14.Games`，决定性公理是第 21 章的 `AC.Ch21.Determinacy`。

* `AC.Ch24.OpenGames`：基本开集，开集与 Mathlib 的乘积拓扑，定理 24.1。
* `AC.Ch24.Choice`：`ℝ ≈ ℕ^ℕ`，例 24.4，定理 24.2，推论 24.3，定理 24.4，定理 21.3 第 2 条。
* `AC.Ch24.Regularity`：完全集性质（定义 24.2），定理 24.5、24.6 和 24.8 的陈述，推论 24.7，
  定理 21.3 第 1、3 条如何由定理 24.6 得到；贫集、Baire 性质和完全集是第 0.6 节的
  `AC.Sec06.IsMeagerSet`、`AC.Sec06.HasBaireProperty` 和 `AC.Sec06.IsPerfectSet`。
* `AC.Ch24.BanachMazur`：定理 24.5 两条的证明。
* `AC.Ch24.LargeCardinals`：定理 24.9 的陈述，用第 23 章的 Woodin 基数、可测基数和内模型在 `ZFSet` 中
  写出；`L(ℝ)` 写成包含全体实数的最小的内模型。
* `AC.Ch24.Exercises`：习题 24.8 的解答。
-/
