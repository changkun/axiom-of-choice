import AC.Ch45.ChoiceFunctions
import AC.Ch45.Syntax
import AC.Ch45.Calculus
import AC.Ch45.ZF
import AC.Ch45.Exercises

/-!
# 第 45 章 语言学与语言哲学

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上，推论 45.1 还用到 Foundation 的理论 `𝗭𝗙`。
Mathlib 和 Foundation 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean 没有检查选择公理的使用。

* `AC.Ch45.ChoiceFunctions`：外延选择函数 `CF`（定义 45.3），定理 45.5 和它的反方向，命题 45.1，
  定理 45.8，命题 45.2。
* `AC.Ch45.Syntax`：`L_ε` 的项和公式、ε 演算及其变体（定义 45.1），ε 翻译（定义 45.2），
  ε 结构中的值（定义 45.3）。
* `AC.Ch45.Calculus`：代入引理，定理 45.1 和定理 45.3 的证明，定理 45.2、45.4、45.6、45.7 的陈述
  （只有陈述）。
* `AC.Ch45.ZF`：集合论的语言，ZF 的公理译成本章的语法，推论 45.1 由第二 ε 定理推出。
* `AC.Ch45.Exercises`：习题 45.8 的解答。
-/
