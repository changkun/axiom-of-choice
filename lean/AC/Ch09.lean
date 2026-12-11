import AC.Ch09.Compact
import AC.Ch09.StoneCech
import AC.Ch09.HahnBanach
import AC.Ch09.BanachLimit
import AC.Ch09.BanachSpace
import AC.Ch09.ClosedGraph
import AC.Ch09.Exercises

/-!
# 第 9 章 拓扑与泛函分析中的推论

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。标注为〔超滤子引理〕或
〔可数选择〕的定理，所需的原理是显式假设（`AC.UltrafilterLemma`、`AC.CountableChoice`），
证明用到这个假设；推论 9.1 和定理 9.4 还有以 Hahn–Banach 定理（第 7 章的
`AC.Ch07.HahnBanach`）为假设的形式。

* `AC.Ch09.Compact`：命题 9.1，定义 9.1，引理 9.1 至 9.3，定理 9.1。
* `AC.Ch09.StoneCech`：Stone–Čech 紧化的存在（定理 9.2）。
* `AC.Ch09.HahnBanach`：定义 9.2，引理 9.4，Hahn–Banach 定理（定理 9.3），推论 9.1，命题 9.2。
* `AC.Ch09.BanachLimit`：定义 9.3，命题 9.3，Banach 极限的存在（定理 9.4）。
* `AC.Ch09.BanachSpace`：一致有界原理（定理 9.5）。
* `AC.Ch09.ClosedGraph`：闭图像定理（定理 9.7）按正文的第二个证明，开映射定理（定理 9.6）由它得到。
* `AC.Ch09.Exercises`：习题 9.9 的解答。
-/
