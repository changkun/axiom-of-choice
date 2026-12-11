import AC.Ch06.Lemmas
import AC.Ch06.WellOrdering
import AC.Ch06.Zorn
import AC.Ch06.Comparability
import AC.Ch06.Square
import AC.Ch06.Tarski
import AC.Ch06.Hausdorff
import AC.Ch06.Tukey
import AC.Ch06.Basis
import AC.Ch06.MaximalIdeal
import AC.Ch06.Tychonoff
import AC.Ch06.Kelley
import AC.Ch06.Exercises

/-!
# 第 6 章 选择公理的等价命题

本章的大部分 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的
选择公理 `Classical.choice`，所以这里 Lean 没有检查选择公理的使用。良序定理推出选择公理、
Zorn 引理推出选择公理、选择公理与"每个满射有右逆"等价，这三条的严格检查在库 `ACStrict` 中
（`ACStrict.WellOrder`、`ACStrict.Zorn`、`ACStrict.Surjection`）。

* `AC.Ch06.Lemmas`：引理 6.1 至 6.3。
* `AC.Ch06.WellOrdering`：良序定理（定理 6.1），按正文的证明，也引用 Mathlib。
* `AC.Ch06.Zorn`：良序定理推出 Zorn 引理（定理 6.2）。
* `AC.Ch06.Comparability`：良序定理推出基数可比较，基数可比较推出良序定理（定理 6.4）。
* `AC.Ch06.Square`：无穷集与自身的乘积等势（定理 6.5）。
* `AC.Ch06.Tarski`：无穷集与自身的乘积等势推出良序定理（定理 6.5 反方向）。
* `AC.Ch06.Hausdorff`：Zorn 引理与 Hausdorff 极大原理互相推出（定理 6.6）。
* `AC.Ch06.Tukey`：Zorn 引理推出 Tukey 引理，Tukey 引理推出选择公理（定理 6.7）。
* `AC.Ch06.Basis`：每个向量空间有基（定理 6.8）。
* `AC.Ch06.MaximalIdeal`：每个含单位元的交换环有极大理想（定理 6.9）。
* `AC.Ch06.Tychonoff`：Tychonoff 定理（定理 6.10）。
* `AC.Ch06.Kelley`：Tychonoff 定理推出选择公理（定理 6.10 反方向）。
* `AC.Ch06.Exercises`：习题 6.8 的解答。
-/
