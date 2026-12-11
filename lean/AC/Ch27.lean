import AC.Ch27.Absoluteness
import AC.Ch27.Relativization
import AC.Ch27.Arithmetic
import AC.Ch27.Consistency
import AC.Ch27.Conservativity
import AC.Ch27.Constructible
import AC.Ch27.Exercises

/-!
# 第 27 章 绝对性定理与保守性

本章的 Lean 声明建立在数理逻辑库 Foundation 上：集合论的语言 `ℒₛₑₜ`，理论 `𝗭𝗙`、`𝗭𝗙𝗖`，可证性
`T ⊢ σ`，集合论语言的结构 `SetStructure V`，有界公式 `ℬ[∈, ℒₛₑₜ].Closure`；`AC.Ch27.Constructible` 还用 Mathlib 的 `ZFSet`。Foundation 和 Mathlib
到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean 没有检查选择公理的使用。

* `AC.Ch27.Absoluteness`：引理 27.2，即引理 15.2，一行引用第 15 章的 `AC.Ch15.bounded_absolute`
  （它引用 Foundation 的 `Bounding.bounded_absolute`）。
* `AC.Ch27.Relativization`：引理 27.1，即引理 15.1 第 1 条，一行引用第 15 章的 `AC.Ch15.eval_relativize`；
  相对化 `AC.Ch15.relativize`（定义 15.1）和 `AC.Ch15.extension` 也在第 15 章。
* `AC.Ch27.Arithmetic`：`θ_ℕ`、`θ_+`、`θ_×` 和引理 27.3 的两条（证明，第 2 条写成 `𝗭𝗙 ⊢ σ`）。
* `AC.Ch27.Consistency`：推论 27.2，即定理 16.7 的"特别地"一句。它的陈述 `AC.Ch16.RelativeConsistencyGCH`
  和广义连续统假设的句子 `AC.Ch16.gch` 在第 16 章，本文件让本章中的 `gch` 指向后者。
* `AC.Ch27.Conservativity`：定理 27.3 第 1、2 句和定理 27.5 第 2 句（只有陈述，对任意有界公式陈述，比正文
  更一般）：`ConservativeArithmetic`，以及用 `sigma12Sentence`、`pi12Sentence` 写出的 `ConservativeSigma12`。
* `AC.Ch27.Constructible`：本章几个定理在 Lean 的模型 `ZFSet` 中的读法，用第 16 章在 `ZFSet` 中定义的
  `AC.Ch16.Constructible` 和 `AC.Ch16.VEqL`：定理 27.2 在 `ZFSet` 中的特殊情形 `ConstructibleArithAbsolute`、
  定理 27.4 的 `ShoenfieldAbsoluteness`（`Σ¹₂` 公式是定义 27.2 的 `IsSigma12`）和定理 27.6 第 1 条的
  `WhiteheadFreeOfVEqL`（Whitehead 群是定义 27.4 的 `IsWhitehead`）只有陈述；定理 27.7 第 3 条关于 CH 的一句
  `consistent_ch_of_relativeConsistencyGCH` 以推论 27.2 的陈述为假设证明。第 16 章定理 16.8 第 2 条的陈述
  `LtLSigma12OfVEqL` 要用 `IsSigma12` 和第 24 章的 `seqCode`，也写在这个文件中。
* `AC.Ch27.Exercises`：习题 27.8 的解答。

定理 27.1 在 `ZFSet` 中的读法由第 16 章的声明给出：`AC.Ch16.ConstructibleInnerModel`、
`AC.Ch16.ConstructibleChoice`、`AC.Ch16.ConstructibleGCH`（只有陈述）和 `AC.Ch16.constructible_transitive_ordinals`
（证明）。第 16 章只在 `ZFSet` 中定义 `𝐋`：`𝐋` 不是 `ℒₛₑₜ` 的公式，`𝐕 = 𝐋` 是关于 `ZFSet` 的命题，不是
`ℒₛₑₜ` 的句子。下面这些没有 Lean 声明。定理 27.1 第 1 条中 `𝐕 = 𝐋` 在 `𝐋` 中成立的一句、推论 27.1、
定理 27.2 对 ZF 的任意模型的情形、定理 27.3 的第 3 句、定理 27.4 的"等价地"一句和定理 27.5 的第 1 句要用
写成 `ℒₛₑₜ` 公式的 `𝐋`，由它才有 ZF 的任意模型 `M` 中的 `𝐋^M` 和句子 `𝐕 = 𝐋`；推论 27.3 要用把算术句子
译成 `ℒₛₑₜ` 句子的翻译；定理 27.6 第 2 条要把 Whitehead 群写成集合论的句子；定理 27.7 第 1、2 条要用
Calkin 代数，Mathlib 没有它；定理 27.7 第 3 条关于 TA 的一句要把 TA 写成集合论的句子；命题 27.1 要把两个
问题写成集合论的句子。
-/
