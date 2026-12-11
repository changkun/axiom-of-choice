import AC.Ch18.Forcing
import AC.Ch18.Generic
import AC.Ch18.Extension
import AC.Ch18.Cohen
import AC.Ch18.Symmetric
import AC.Ch18.Independence
import AC.Ch18.CohenModel
import AC.Ch18.Model
import AC.Ch18.Exercises

/-!
# 第 18 章 力迫法与对称扩张

本章的 Lean 声明建立在 Mathlib 的 `ZFSet` 和数理逻辑库 Foundation 上：集合是 `ZFSet` 的元素，模型满足
一个理论用 Foundation 的 `⊧*` 写出，可证性是 Foundation 的 `𝗭𝗙 ⊢ σ`。Mathlib 和 Foundation 到处使用
Lean 内置的选择公理 `Classical.choice`，所以这里 Lean 没有检查选择公理的使用。

* `AC.Ch18.Forcing`：定义 18.1 至 18.8，传递模型用第 15 章的 `Ch15.IsCountableTransitiveModel`；例 18.1 的
  `Fn(I, 2)`；检验这些定义的小引理：标准名称的值、`Γ` 的值、`M[G]` 是可数传递集、力迫关系对变强封闭。
* `AC.Ch18.Generic`：定理 18.1（证明，照正文）。
* `AC.Ch18.Extension`：定理 18.2 的两条和定理 18.3（只有陈述）。
* `AC.Ch18.Cohen`：定理 18.4、定理 18.5 的两条、推论 18.1（只有陈述）；连续统假设是第 16 章的句子
  `Ch16.ch`。
* `AC.Ch18.Symmetric`：自同构在名称上的作用，定义 18.9；引理 18.1 和定理 18.6（只有陈述）。
* `AC.Ch18.Independence`：定理 18.8 的两句和推论 18.3 中关于 `CH` 的一句（只有陈述）。
* `AC.Ch18.CohenModel`：定义 18.10；定理 18.7、推论 18.2 的四条（只有陈述）。
* `AC.Ch18.Model`：`ZFSet` 中有 ZFC 的可数传递模型（证明，经过 Foundation 的 `Universe`、它的可数
  Skolem 闭包和第 15 章的 Mostowski 坍塌）。
* `AC.Ch18.Exercises`：习题 18.8 的解答。

推论 18.3 的第一句和第二句中关于可构造性的部分没有 Lean 声明：它们要用集合论语言的句子"每个自然数集合
都可构造"。第 16 章在 `ZFSet` 中定义了 `𝐋`，但没有把"`x` 可构造"写成集合论语言的公式。
-/
