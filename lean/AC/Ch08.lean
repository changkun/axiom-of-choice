import AC.Ch08.Basis
import AC.Ch08.Additive
import AC.Ch08.FreeGroup
import AC.Ch08.Injective
import AC.Ch08.AlgClosure
import AC.Ch08.MaximalIdeal
import AC.Ch08.Exercises

/-!
# 第 8 章 代数中的推论

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。推论 8.3 的 `exists_hamelBasis_of_ac`
把选择公理 `AC.AxiomOfChoice` 写成显式假设，命题 8.10 以 Nielsen–Schreier 定理为假设、以二元集的
选择公理为结论；标注为〔ZF〕的定理不带选择原理的假设。定理 8.17 的标注是超滤子引理，有证明的陈述
没有这个假设，证明引用 Mathlib；以超滤子引理为假设的形式与定理 7.15 是同一个命题，即第 7 章的
`AC.Ch07.UltrafilterImpliesAlgebraicClosure`。

* `AC.Ch08.Basis`：沿良序挑出基（命题 8.1），Hamel 基（定义 8.2、定理 8.2、推论 8.3）。
* `AC.Ch08.Additive`：可加函数（定义 8.3、命题 8.4、定理 8.5、定理 8.6、推论 8.7）。
* `AC.Ch08.FreeGroup`：自由群的子群（定理 8.8、命题 8.9、命题 8.10）。
* `AC.Ch08.Injective`：可除群与内射阿贝尔群（定义 8.4、8.5，命题 8.11、8.12，引理 8.13，定理 8.14）。
* `AC.Ch08.AlgClosure`：代数闭包（定理 8.15、8.16、8.17）。
* `AC.Ch08.MaximalIdeal`：可数环的极大理想（定理 8.18）。
* `AC.Ch08.Exercises`：习题 8.9 的解答。
-/
