import AC.Ch33.Basic
import AC.Ch33.ProductFrame
import AC.Ch33.Product
import AC.Ch33.Ideal
import AC.Ch33.Spatial
import AC.Ch33.HahnBanach
import AC.Ch33.Exercises

/-!
# 第 33 章 无点拓扑与不依赖选择公理的表述

本章的 Lean 声明在库 `AC` 中，建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。框架是 Mathlib 的 `Order.Frame`，
框架同态是 `FrameHom`，locale 的点是 `Locale.PT`（到 `Prop` 的框架同态）。超滤子引理是
`AC.UltrafilterLemma`，素理想是第 7 章的 `AC.Ch07.IsPrimeIdeal`。

* `AC.Ch33.Basic`：`WellInside`、`IsRegular`、`IsSpatial`、乘积框架的性质 `IsFrameCoproduct`。
* `AC.Ch33.ProductFrame`：乘积框架的构造（定义 33.5），它具有乘积框架的性质；定理 33.2 的证明。
* `AC.Ch33.Product`：定理 33.1（只有陈述）、命题 33.1、定理 33.2。
* `AC.Ch33.Ideal`：`Idl(B)` 的框架结构，定理 33.3。
* `AC.Ch33.Spatial`：定理 33.4 的四个蕴含。
* `AC.Ch33.HahnBanach`：定理 33.6（只有陈述）、推论 33.1。
* `AC.Ch33.Exercises`：习题 33.8 的解答。
-/
