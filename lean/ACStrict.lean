import ACStrict.Basic
import ACStrict.Finite
import ACStrict.Product
import ACStrict.Surjection
import ACStrict.WellOrder
import ACStrict.Zorn
import ACStrict.Cantor
import ACStrict.CantorBernstein
import ACStrict.Diaconescu

/-!
# 严格检查库 `ACStrict`

本库只依赖 Lean 核心，不导入任何外部库。其中每个定理后面都用 `#guard_msgs` 固定了
`#print axioms` 的输出，输出中没有 Lean 内置的选择公理。排中律在需要它的定理中是假设
`em`，不是全局公理；Diaconescu 定理以选择公理为假设，排中律是它的结论。

* `ACStrict.Basic`：函数图像、选择函数、选择公理。
* `ACStrict.Finite`：有限次选择（定理 1.1）。
* `ACStrict.Product`：选择公理与"非空集合的乘积非空"等价（定理 1.3）。
* `ACStrict.Surjection`：选择公理与"每个满射有右逆"等价（定理 6.3）。
* `ACStrict.WellOrder`：良序定理推出选择公理（定理 6.1 的反方向）。
* `ACStrict.Zorn`：Zorn 引理推出选择公理（定理 6.2 的反方向）。
* `ACStrict.Cantor`：Cantor 定理（定理 0.5.7）。
* `ACStrict.CantorBernstein`：Cantor–Bernstein 定理（定理 0.5.8）。
* `ACStrict.Diaconescu`：Diaconescu 定理（定理 30.1）。
-/
