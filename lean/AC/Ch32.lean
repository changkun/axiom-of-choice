import AC.Ch32.Basic
import AC.Ch32.Sets
import AC.Ch32.Equivalence
import AC.Ch32.Topos
import AC.Ch32.GSet
import AC.Ch32.ClassTheory
import AC.Ch32.Bourbaki
import AC.Ch32.Exercises

/-!
# 第 32 章 范畴论与 topos 理论

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 的范畴论上。Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。与选择公理等价的定理 32.1、32.3、32.5
两个方向都写成蕴含，以 `AC.AxiomOfChoice` 为假设或结论。集合范畴是 Mathlib 的 `Type u`，
`G`-集合范畴是 Mathlib 的 `Action (Type u) G`。

* `AC.Ch32.Basic`：外部选择公理 `ExternalChoice`，拟逆 `HasQuasiInverse`，定理 6.3 和定理 1.3 在库
  `AC` 中的写法。
* `AC.Ch32.Sets`：命题 32.1，定理 32.1。
* `AC.Ch32.Equivalence`：定理 32.2，定理 32.3。
* `AC.Ch32.Topos`：指数对象、初等 topos、补、布尔 topos、内部选择公理（定义 32.8 至 32.11），
  定理 32.4 的陈述 `ToposChoiceBoolean`（只有陈述）。
* `AC.Ch32.GSet`：命题 32.2，定理 32.5。
* `AC.Ch32.ClassTheory`：定理 32.6 的陈述 `LimitationOfSizeGlobalChoice`（只有陈述，写在 Foundation 的
  二阶逻辑上），以及它的证明中的普通数学（不是定理 32.6 本身）。
* `AC.Ch32.Bourbaki`：定理 32.7 证明中的普通数学（不是定理 32.7 本身）。
* `AC.Ch32.Exercises`：习题 32.8 的解答。

定理 32.7 说的是 Bourbaki 的形式系统能证明什么。Foundation 的项没有约束变元的造项算子 `τ`，
所以它只有数学陈述。
-/
