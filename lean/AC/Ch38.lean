import AC.Ch38.Countable
import AC.Ch38.Ultrafilter
import AC.Ch38.WellOrder
import AC.Ch38.Fubini
import AC.Ch38.Sizes
import AC.Ch38.Exercises

/-!
# 第 38 章 不可数集合与正则性质

本章的 Lean 代码分在 `lean/AC/Ch38/` 下的六个文件里，都建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的
选择公理 `Classical.choice`，所以这里 Lean 没有检查选择公理的使用。

* `AC.Ch38.Countable`：命题 38.1、38.2。
* `AC.Ch38.Ultrafilter`：命题 38.3。
* `AC.Ch38.WellOrder`：定理 38.1、38.2。
* `AC.Ch38.Fubini`：定理 38.3、38.4，平面上的测度用 Mathlib 的 `volume`。
* `AC.Ch38.Sizes`：命题 38.4、38.5。
* `AC.Ch38.Exercises`：习题 38.8（Lean 题）的解答。
-/
