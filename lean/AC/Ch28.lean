import AC.Ch28.Scheme
import AC.Ch28.Trees
import AC.Ch28.Computable
import AC.Ch28.Weihrauch
import AC.Ch28.Exercises

/-!
# 第 28 章 反推数学

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上，二阶算术的语言和理论取自 Foundation。
Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean 没有检查选择公理的使用。

本章的大部分定理说的是 `RCA₀`、`WKL₀`、`ATR₀`、`Π¹₁-CA₀` 这些二阶算术的子系统证明什么。Foundation
有 `𝗭₂`，并有一种限制概括的写法 `TheoryRestrictedComprehension`：引入集合存在量词的规则只许用某一类
公式定义的集合作例证，它的 `𝗔𝗖𝗔₀` 就这样写成。引理 28.1 第 1 条在这种写法上陈述，`Σ⁰₁` 公式在这里定义。
其余的定理需要 Foundation 没有的东西：基础系统的 `Δ⁰₁` 概括是带条件的公理模式，不是对例证的限制，
写成句子要对集合参数取全称闭包，Foundation 的二阶语法没有对集合变元的全称闭包；可数的对象、树和 Kőnig 引理要先编码，
写成二阶算术的句子；选择模式中的 `(Z)ₙ` 用到外面的量词约束的 `n`，而 Foundation 用公式代入集合变元时，
代入的公式只有一个约束数变元，即它的自变元，所以不能直接写出。这些定理因此没有 Lean 声明。这里另外写出
正文中能在普通数学里陈述的部分。

* `AC.Ch28.Scheme`：定义 28.1，命题 28.1（只有陈述），`Σ⁰₁` 公式和引理 28.1 第 1 条（只有陈述），
  例 28.1 第 2 条，命题 28.2。
* `AC.Ch28.Trees`：树、枝、二叉树；定理 28.3 证明中的两个构造；弱 Kőnig 引理作为普通数学的命题
  成立（正文说它在 ZF 中成立，Lean 不检查这一点）。
* `AC.Ch28.Computable`：例 28.3，没有可计算枝的可计算二叉树（定理 28.1 的证明思路引用它）。
* `AC.Ch28.Weihrauch`：定义 28.7、28.8，定理 28.6，定理 28.7 的三条（只有陈述）。
* `AC.Ch28.Exercises`：习题 28.8 的解答。
-/
