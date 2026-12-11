import AC.Ch20.Hartogs
import AC.Ch20.Dedekind
import AC.Ch20.Surjection
import AC.Ch20.Partition
import AC.Ch20.Relations
import AC.Ch20.Analysis
import AC.Ch20.Exercises

/-!
# 第 20 章 ZF 中的基数理论

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。

集合写成类型，`|X| ≤ |Y|` 写成 `Nonempty (X ↪ Y)`，`X ≈ Y` 写成 `Nonempty (X ≃ Y)`，`|X| < |Y|`
按第 0.5 节写成 `|X| ≤ |Y|` 并且 `X` 与 `Y` 不等势。本章的 ZF 定理不用 Mathlib 的基数 `Cardinal`
比较集合的大小，它的理论建立在选择公理上；只在第 0.5 节和第 5 章已有的声明中经过它，例如
`ℝ ≈ 𝒫(ℕ)`（`AC.Sec05.real_equiv_set_nat`）和 Hartogs 数（`AC.Ch05.hartogs`）。

标注为〔可数选择〕的定理 20.3 以 `AC.CountableChoice` 为假设；标注为〔选择公理〕的定理 20.8 以
`AC.AxiomOfChoice` 为假设；定理 20.7 的两个方向以各自的命题为假设。在 Lean 中每个类型都可以良序化，
可数选择公理成立，所以"`X` 不能良序化""Dedekind 有限的无穷集""`ℝ` 是可数多个可数集的并集"
"`ω₁` 不能单射进 `ℝ`"这几种假设对任何类型都不成立，以它们为假设的声明只证实写出的论证。

* `AC.Ch20.Hartogs`：定理 20.1。
* `AC.Ch20.Dedekind`：定理 20.2 至 20.4，推论 20.1。
* `AC.Ch20.Surjection`：定义 20.1，定理 20.5、20.7。
* `AC.Ch20.Partition`：定义 20.2，定理 20.9；定理 20.8 是 `AC.Ch02.partition_embedding`。
* `AC.Ch20.Relations`：定理 20.6、20.10、20.11，例 20.4。
* `AC.Ch20.Analysis`：定理 20.12、20.14；定理 20.13 是 `AC.Sec06.lebesgueOuter_iUnion_le`。
* `AC.Ch20.Exercises`：习题 20.9 的解答。
-/
