import AC.Ch25.Borel
import AC.Ch25.Analytic
import AC.Ch25.Suslin
import AC.Ch25.Projective
import AC.Ch25.Constructible
import AC.Ch25.Rotation
import AC.Ch25.Exercises

/-!
# 第 25 章 描述集合论

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。标注为〔可数选择〕而证明照正文写出的
定理，在正文用可数选择的地方以 `AC.CountableChoice` 为假设；定理 25.2 和命题 25.3 例外，它们用到选择的
一步引用 Mathlib 的定理（命题 25.2 第 4 条），没有假设。标注为〔超滤子引理〕的以 `AC.UltrafilterLemma`
为假设。
贫集和 Baire 性质是第 0.6 节的 `AC.Sec06.IsMeagerSet` 和 `AC.Sec06.HasBaireProperty`，完全集性质是
第 24 章的 `AC.Ch24.HasPerfectSetProperty`（定义 24.2）。

* `AC.Ch25.Borel`：Borel 层级（定义 25.1）、命题 25.1、定理 25.1 的陈述。
* `AC.Ch25.Analytic`：解析集（定义 25.2）、命题 25.2、定理 25.3、定理 25.4 的陈述。
* `AC.Ch25.Suslin`：定理 25.2、命题 25.3。
* `AC.Ch25.Projective`：射影层级（定义 25.3）、定理 25.5 的陈述、射影决定性（定义 25.4）、
  定理 25.7 和定理 25.8 的陈述。
* `AC.Ch25.Constructible`：定理 25.6 和推论 25.1 的陈述，以第 16 章的可构造性公理 `AC.Ch16.VEqL` 为前提。
* `AC.Ch25.Rotation`：Borel 图与 Borel 着色（定义 25.5）、例 25.4、命题 25.4、定理 25.9。
* `AC.Ch25.Exercises`：习题 25.8 的解答。
-/
