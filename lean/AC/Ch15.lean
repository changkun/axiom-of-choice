import AC.Ch15.Absoluteness
import AC.Ch15.Relativization
import AC.Ch15.Transitive
import AC.Ch15.Ordinals
import AC.Ch15.Regularity
import AC.Ch15.WellFounded
import AC.Ch15.Skolem
import AC.Ch15.Collapse
import AC.Ch15.Exercises

/-!
# 第 15 章 集合论的模型与相对相容性

本章的 Lean 声明有两种设定。关于公式、可证性和任意结构的定理建立在数理逻辑库 Foundation 上：集合论的
语言 `ℒₛₑₜ`，理论 `𝗭𝗙`，可证性 `T ⊢ σ`，集合论语言的结构 `SetStructure V`（一个类型和其上的属于关系，
等号是相等），有界公式 `ℬ[∈, ℒₛₑₜ].Closure`。定理 15.6 和定义 15.3、15.8 建立在 Mathlib 的 `ZFSet` 上，
说的是 Lean 中造出的这一个集合论模型。Foundation 和 Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。

* `AC.Ch15.Absoluteness`：包含映射和引理 15.2（证明，引用 Foundation 的 `Bounding.bounded_absolute`）。
* `AC.Ch15.Relativization`：定义 15.1 的相对化，引理 15.1 第 1 条，定理 15.1 第 1、2 条（证明）。
* `AC.Ch15.Transitive`：定理 15.2 和命题 15.1 第 1 条（证明）。
* `AC.Ch15.Ordinals`：命题 15.1 第 2 条（证明，等价写成 `𝗭𝗙 ⊢ σ`）。
* `AC.Ch15.Regularity`：去掉正则公理的 `ZF⁻`，以及定理 15.1 第 1 条用于 `ZF⁻` 和 ZF 的情形
  `zf_relativize_of_zfMinus`，它用于 `wfF` 时就是推论 15.1 之后的那句话。
* `AC.Ch15.WellFounded`：定义 5.7 的累积层级和定义 15.6 的 `WF` 写成公式，在 `𝗭𝗙` 的模型中检验
  （唯一性，以及由 Foundation 的超限递归得到的存在性）；定义 15.7 照字面的写法；引理 15.3 的三条和
  定理 15.3（只有陈述）。
* `AC.Ch15.Skolem`：定理 15.4 和定理 15.5（证明）。
* `AC.Ch15.Collapse`：定理 15.6（证明，沿良基关系递归），定义 15.3 和 15.8。
* `AC.Ch15.Exercises`：习题 15.8 的解答。

引理 15.1 第 2 条和定理 15.1 第 3 条要把满足关系或 `Con(T)` 写成 ZF 中的句子，推论 15.1 写成相容性的蕴含
没有内容；它们没有 Lean 声明。引理 15.3 和定理 15.3 只有陈述：证明要在 `ZF⁻` 的模型中发展序数和超限递归，
Foundation 只在满足含正则公理的理论的模型中发展它们。定义 15.7 照字面写成 `AC.Ch15.IsInnerModelIn`；
`ZFSet` 中的写法是第 23 章的 `AC.Ch23.IsInnerModel`。第 27 章的引理 27.1、27.2 重述引理 15.1 第 1 条和引理 15.2，那里的
`AC.Ch27.eval_relativize`、`AC.Ch27.bounded_absolute` 引用本章的证明。
-/
