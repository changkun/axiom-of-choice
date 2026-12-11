import AC.Ch13.Trees
import AC.Ch13.Konig
import AC.Ch13.Ramsey
import AC.Ch13.Coloring
import AC.Ch13.Logic
import AC.Ch13.Hall
import AC.Ch13.SpanningTree
import AC.Ch13.Exercises

/-!
# 第 13 章 组合学与图论中的推论

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。图是 Mathlib 的 `SimpleGraph`，
着色是 `SimpleGraph.Coloring`，树是 `SimpleGraph.IsTree`。标注为〔可数选择〕〔超滤子引理〕
的定理把所需的原理写成显式假设（`AC.CountableChoice`、`AC.UltrafilterLemma`，定理 13.7 的
正文证明另以紧致性定理 `AC.Ch07.CompactnessTheorem` 为假设），证明用到它；定理 13.11 的正方向
以 Zorn 引理 `AC.ZornLemma` 为假设；"组合命题推出选择原理"的定理以组合命题为假设。

* `AC.Ch13.Trees`：定义 13.1 至 13.4，引理 13.1、13.2。
* `AC.Ch13.Konig`：定理 13.1、13.2，定义 13.5，命题 13.1。
* `AC.Ch13.Ramsey`：定义 13.6，定理 13.3 至 13.5，命题 13.2。
* `AC.Ch13.Coloring`：定义 13.7，定理 13.6、13.7，定理 13.8（只有陈述）。
* `AC.Ch13.Logic`：定理 13.7 照正文用紧致性定理的证明。
* `AC.Ch13.Hall`：定义 13.8，定理 13.9、13.10。
* `AC.Ch13.SpanningTree`：定义 13.9，定理 13.11 的两个方向。
* `AC.Ch13.Exercises`：习题 13.8 的解答。
-/
