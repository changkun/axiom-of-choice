import AC.Ch16.Definable
import AC.Ch16.Hierarchy
import AC.Ch16.WellOrder
import AC.Ch16.GCH
import AC.Ch16.InnerModel
import AC.Ch16.Consistency
import AC.Ch16.Exercises

/-!
# 第 16 章 可构造宇宙

本章的定义和关于集合的定理建立在 Mathlib 的 `ZFSet` 上，与第 5、15、23、37 章一样，说的是 Lean 中造出的
这一个集合论模型，不是 ZF 中的可证性。公式和满足关系用数理逻辑库 Foundation 的：`SetTheorySemisentence`、
`⊧/`、`⊧*`。关于可证性和相容性的定理用 Foundation 的 `𝗭𝗙`、`𝗭𝗙𝗖`、`T ⊢ σ` 和 `Entailment.Consistent`。

* `AC.Ch16.Definable`：定义 16.1 的 `IsDefinable` 和 `Def`，以及检验它们的引理。
* `AC.Ch16.Hierarchy`：定义 16.2 的 `L` 和 `Constructible`，定义 16.3 的 `VEqL`，定理 16.1（证明），
  例 16.2 的 `L_omega_add_one`，引理 16.3（证明）。
* `AC.Ch16.WellOrder`：引理 16.2、定理 16.4 和定理 16.5 第 1 条（证明）；`<_𝐋` 是 `ltL`。
* `AC.Ch16.GCH`：定义 16.4 的句子 `gch` 和连续统假设的句子 `ch`；在 `𝗭𝗙` 的模型中 `ω` 不是有限集，`gch`
  推出 `ch`。第 27 章用这里的 `gch`。
* `AC.Ch16.InnerModel`：引理 16.1、定理 16.2、定理 16.5 第 2 条、定理 16.6 和定理 16.8 第 1 条的可数性一句
  （只有陈述）；定理 16.8 第 1 条的良序一句（证明），定理 16.7 的"特别地"一句由三条陈述推出（证明）。
* `AC.Ch16.Consistency`：定理 16.7 的"特别地"一句（只有陈述）；推论 16.1（证明，关于 GCH 和 CH 的两句以
  定理 16.7 的"特别地"一句为假设）。
* `AC.Ch16.Exercises`：习题 16.9 的解答。

定理 16.3、命题 16.1、引理 16.4 和定理 16.7 的其余部分没有 Lean 声明：它们要把公式"`x ∈ L_α`"或
可构造性公理写成集合论语言的公式，这要在集合论内部给公式编码并定义满足关系。定理 16.8 第 2 条在 `ZFSet`
中的读法是第 27 章的 `AC.Ch27.LtLSigma12OfVEqL`（只有陈述），不带参数的 `Σ¹₂` 公式用第 27 章的
`AC.Ch27.IsSigma12`。

Foundation 和 Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean 没有检查选择公理的使用。
-/
