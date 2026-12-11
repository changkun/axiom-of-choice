import AC.Ch07.Principles
import AC.Ch07.Countable
import AC.Ch07.Dependent
import AC.Ch07.Baire
import AC.Ch07.Ultrafilter
import AC.Ch07.PrimeIdeal
import AC.Ch07.Logic
import AC.Ch07.Consequences
import AC.Ch07.Ordering
import AC.Ch07.Finite
import AC.Ch07.Exercises

/-!
# 第 7 章 弱选择原理

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上（定理 7.11、7.12、7.17 的一阶逻辑建立在
Foundation 上）。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean
没有检查选择公理的使用。可数选择公理、依赖选择公理和超滤子引理是 `AC.Defs` 中的
`AC.CountableChoice`、`AC.DependentChoice`、`AC.UltrafilterLemma`；本章的其他原理在
`AC.Ch07.Principles` 中。每个"原理 A 推出原理 B"的定理是 `A → B`，证明按正文的论证写，
注释标出 A 用在哪一步；"由原理 A 推出的定理"把 A 写成显式假设。

* `AC.Ch07.Principles`：本章的原理和命题（定义 7.3 至 7.9 等）。
* `AC.Ch07.Countable`：定理 7.1、7.2。
* `AC.Ch07.Dependent`：定理 7.3 至 7.5。
* `AC.Ch07.Baire`：定理 7.6、7.7。
* `AC.Ch07.Ultrafilter`：定理 7.8、7.9。
* `AC.Ch07.PrimeIdeal`：定理 7.10、7.13。
* `AC.Ch07.Logic`：定理 7.11（只有陈述）、7.12、定理 7.17 第一句。
* `AC.Ch07.Consequences`：定理 7.14（陈述；证明在 `AC.Ch09.hahnBanach_of_ultrafilterLemma`）、7.15（只有陈述）、7.16（反方向只有陈述）。
* `AC.Ch07.Ordering`：定理 7.17 第二句。
* `AC.Ch07.Finite`：定理 7.18、7.19，命题 7.1。
* `AC.Ch07.Exercises`：习题 7.9 的解答。
-/
