import AC.Ch21.Formulations
import AC.Ch21.Sierpinski
import AC.Ch21.Exercises

/-!
# 第 21 章 连续统假设与选择公理

本章的 Lean 文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里
Lean 没有检查选择公理的使用。集合写成类型，`X ≈ Y` 写成 `Nonempty (X ≃ Y)`，`|X| ≤ |Y|` 写成
`Nonempty (X ↪ Y)`，与第 0.5 节相同。

* `AC.Ch21.Formulations`：定义 21.1，定理 21.1、引理 21.1、定理 21.2、推论 21.1，定理 21.3 的陈述。
* `AC.Ch21.Sierpinski`：`GCH`，引理 21.2、21.3，定理 21.4、21.5。
* `AC.Ch21.Exercises`：习题 21.8 的解答。

21.5 节说的模型和相容性不是编号的定理，这里没有声明。
-/
