import AC.Ch14.Games
import AC.Ch14.Recursion
import AC.Ch14.Hats
import AC.Ch14.Exercises

/-!
# 第 14 章 超限递归构造与代表元的选取

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。本章的引理、定理和命题都标注为〔ZF〕：
定理 14.1 和引理 14.3 以"集合可以良序化"为假设，定理 14.2 以"`E₀` 的商集有截面"为假设；
由选择公理得到这两个假设的是 `exists_neither_winning` 和 `hatPuzzleSolvable_of_ac`。

* `AC.Ch14.Games`：无穷博弈、策略、必胜策略、决定的博弈（定义 14.1、14.2，第 24 章沿用），
  对局 `σ * y` 和 `x * τ`，引理 14.1、引理 14.2。
* `AC.Ch14.Recursion`：与 `X` 等势的最小的序数，引理 14.3，定理 14.1。
* `AC.Ch14.Hats`：猜法、只差有限项、截面（定义 14.3、14.4），定理 14.2，命题 14.1、14.2。
* `AC.Ch14.Exercises`：习题 14.8 的解答。
-/
