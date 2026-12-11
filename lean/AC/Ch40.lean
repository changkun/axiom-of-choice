import AC.Ch40.Hilbert
import AC.Ch40.Operators
import AC.Ch40.Sectors
import AC.Ch40.Spin
import AC.Ch40.Bell
import AC.Ch40.Pitowsky
import AC.Ch40.Exercises

/-!
# 第 40 章 物理学

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。本章的定理都标注为〔ZF〕，没有以
选择原理为假设的声明。完备的 Hilbert 空间照第 22 章写成 `IsSeqComplete`（每个 Cauchy 序列都收敛）；只有伴随算子
一行以 Mathlib 的 `CompleteSpace` 为假设，Mathlib 的伴随只对这样的空间有定义；
`ℓ²(ℕ, ℂ)` 是 Mathlib 的 `lp (fun _ : ℕ => ℂ) 2`。Mathlib 的内积对第二个变元线性，正文的
`⟨x, y⟩` 是 Lean 的 `inner 𝕜 y x`。

* `AC.Ch40.Hilbert`：定理 40.1，证明照正文（Gram–Schmidt 沿稠密序列，部分和是 Cauchy 序列）。
* `AC.Ch40.Operators`：命题 40.1（Mathlib 的部分线性映射、伴随和 `IsSelfAdjoint`），
  定理 40.2（经过定理 9.5 的 `AC.Ch09.uniformBoundedness`）。
* `AC.Ch40.Sectors`：命题 40.2 证明中的"因此"一步，命题 40.3 证明的第二段。Mathlib 没有
  无穷张量积，命题 40.2 本身没有 Lean 声明。
* `AC.Ch40.Spin`：命题 40.3，两个扇区照正文写成基的指标集上的 `ℓ²`，`σ^z_n` 按系数作用。
* `AC.Ch40.Bell`：命题 40.4（CHSH 不等式），定义 40.3 用于单态，推论 40.1。
* `AC.Ch40.Pitowsky`：定义 40.4，定理 40.3 第 1 条在 Lean 中的读法（只有陈述）。
* `AC.Ch40.Exercises`：习题 40.9 的解答。
-/
