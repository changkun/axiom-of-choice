import AC.Ch39.Pathology
import AC.Ch39.Ultrafilter
import AC.Ch39.Transfer
import AC.Ch39.Corollary
import AC.Ch39.Arithmetic
import AC.Ch39.Exercises

/-!
# 第 39 章 选择原理的比较

本模块建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* `AC.Ch39.Pathology`：定理 39.1 第 1、2 条，定理 39.2（第 1 条只有陈述，第 2 条以第 11 章只有陈述的
  Pawlikowski 的一步为假设）；另有五个说明性的声明（`…_builtin`），表明这些只有陈述的命题在 `AC` 中
  由 Lean 内置的选择公理立即可证，表中各行不用它们。
* `AC.Ch39.Ultrafilter`：定理 39.1 第 3 条，由定理 12.2 和第 38 章的命题 38.3（`AC.Ch38.not_hasBaireProperty_ultrafilter`）。
* `AC.Ch39.Transfer`：每个实数集都有 Baire 性质推出 `{0,1}^ℕ` 的每个子集都有 Baire 性质（推论 39.1 所用）。
* `AC.Ch39.Corollary`：推论 39.1 的四条，以及可加函数的连续性（第 2 条所用）。
* `AC.Ch39.Arithmetic`：依赖选择公理写成集合论的句子 `dc`，`𝗭𝗙𝗖 ⊢ dc`，定理 39.4 对算术句子的形式。
* `AC.Ch39.Exercises`：习题 39.8 的解答。

定理 39.3、定理 39.5，以及定理 39.4 中关于 `Σ¹₂`、`Π¹₂` 句子和第二种取舍的部分没有 Lean 声明。
-/
