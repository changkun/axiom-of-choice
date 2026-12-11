import AC.Ch23.Ulam
import AC.Ch23.Measurable
import AC.Ch23.Models
import AC.Ch23.Universe
import AC.Ch23.Constructible
import AC.Ch23.Exercises

/-!
# 第 23 章 大基数与选择公理

本章关于测度和超滤子的定理在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的
选择公理 `Classical.choice`，它的基数理论也随处用到选择公理，所以这里 Lean 没有检查选择公理的使用。
基数和序数是 Mathlib 的 `Cardinal` 和 `Ordinal`，正则基数和不可达基数是 Mathlib 的
`Cardinal.IsRegular` 和 `Cardinal.IsInaccessible`，超滤子是 Mathlib 的 `Ultrafilter`。

* `AC.Ch23.Ulam`：条件 (M1)(M2)，定理 23.1（证明），定理 23.2（只有陈述）。
* `AC.Ch23.Measurable`：定义 23.1、23.2，命题 23.1，定理 23.3、23.4，推论 23.1（证明），
  定理 23.7（只有陈述）。
* `AC.Ch23.Models`：定理 23.6 和定理 23.10 第 2 条（只有陈述），建立在 Mathlib 的 `ZFSet` 上。
* `AC.Ch23.Universe`：定理 23.5、23.8、23.10 第 1 条、23.11、定理 23.13 第 1、3 条和定理 23.14（只有陈述），
  也建立在 `ZFSet` 上：类是 `ZFSet` 的子集，类函数是 Lean 的函数。
* `AC.Ch23.Constructible`：定理 23.9 和定理 23.12（只有陈述），用第 16 章在 `ZFSet` 中定义的
  `AC.Ch16.Constructible` 和 `AC.Ch16.VEqL` 写出。
* `AC.Ch23.Exercises`：习题 23.8 的解答。

推论 23.2 和定理 23.13 第 2 条在满足选择公理的 `ZFSet` 中平凡地成立，没有 Lean 声明。
-/
