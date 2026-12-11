import AC.Ch11.Basic
import AC.Ch11.FreeGroup
import AC.Ch11.Plane
import AC.Ch11.Rotations
import AC.Ch11.BanachTarski
import AC.Ch11.Hausdorff
import AC.Ch11.Ball
import AC.Ch11.Absorb
import AC.Ch11.Line
import AC.Ch11.Amenable
import AC.Ch11.Exercises

/-!
# 第 11 章 悖论分解与 Banach–Tarski 定理

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。定理 11.3 的证明中唯一的选取，
即从每条轨道中取一个点，写成显式假设：选择公理 `AC.AxiomOfChoice`，经过第 1 章的定理 1.4
（`AC.Ch01.transversal_of_ac`）得到截面。

* `AC.Ch11.Basic`：定义 11.1 至 11.3，命题 11.1。
* `AC.Ch11.FreeGroup`：两个生成元的自由群 `F₂`，定理 11.1，引理 11.2，定理 11.3。
* `AC.Ch11.Plane`：Sierpiński–Mazurkiewicz 集（定理 11.2）。
* `AC.Ch11.Rotations`：`ℝ³`、`SO(3)` 和它在 `ℝ³` 上的作用，两个旋转 `σ`、`τ`（引理 11.1）。
* `AC.Ch11.BanachTarski`：Hausdorff 悖论（定理 11.4），引理 11.3，Banach–Tarski 定理
  （定理 11.5）和它的强形式（推论 11.1）的陈述；推论 11.1 只有陈述。
* `AC.Ch11.Hausdorff`：定理 11.4 以选择公理为假设的证明。
* `AC.Ch11.Ball`：以选择公理和引理 11.3 为假设，按正文由定理 11.4 推出定理 11.5。
* `AC.Ch11.Absorb`：引理 11.3 的两条，定理 11.5 以选择公理为假设的证明。
* `AC.Ch11.Line`：直线上没有悖论分解（定理 11.6）。
* `AC.Ch11.Amenable`：可均群（定义 11.4），定理 11.7，推论 11.2，Banach 的测度（定理 11.8）。
* `AC.Ch11.Exercises`：习题 11.8 的解答。

本章定义的局部实例 `AC.Ch11.isometryAction`（等距变换群作用在空间上）在打开命名空间
`AC.Ch11` 时生效。`SO(3)` 在 `ℝ³` 上的作用是 Mathlib 的作用，即矩阵乘向量。
-/
