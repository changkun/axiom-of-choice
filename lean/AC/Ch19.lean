import AC.Ch19.Cofinality
import AC.Ch19.OmegaOne
import AC.Ch19.Reals
import AC.Ch19.Vitali
import AC.Ch19.Inaccessible
import AC.Ch19.Exercises

/-!
# 第 19 章 选择公理不成立的模型

本章的声明都在建立在 Mathlib 上的库 `AC` 中。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* `AC.Ch19.Cofinality`：定义 19.1、19.2 不用选择公理的写法（`HasCofinalOfType`、`IsCof`、`IsRegular`、
  `IsSingular`），引理 19.1（证明）。
* `AC.Ch19.OmegaOne`：定理 19.1、19.2，推论 19.1，命题 19.3 第 1、2 条（证明）。
* `AC.Ch19.Reals`：命题 19.1（证明）。
* `AC.Ch19.Vitali`：命题 19.2（证明）。
* `AC.Ch19.Inaccessible`：定义 19.3，"在 `𝐋` 中"的说法，定理 19.3、19.4 和推论 19.2 后一半（只有陈述），
  推论 19.2 前一半和命题 19.3 第 3 条（证明）。
* `AC.Ch19.Exercises`：习题 19.9 的解答。

定理 19.5 说的是 ZF 及其扩张的相对相容性，没有 Lean 声明。
-/
