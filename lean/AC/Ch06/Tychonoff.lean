import Mathlib.Topology.Compactness.Compact
import AC.Defs

/-!
# Tychonoff 定理（定理 6.10）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

本文件只有正方向，引用 Mathlib 的 `Pi.compactSpace`（它由 `isCompact_univ_pi` 得到）。
指标的类型 `ι` 和各个空间 `X i` 可以在不同的层；`AC.TychonoffTheorem.{u}` 是两者都在
`Type u` 中的情形。反方向（Kelley 1950）另有文件。
-/

namespace AC.Ch06

universe u v

/-- 定理 6.10：一族紧拓扑空间的乘积在乘积拓扑下是紧空间。 -/
theorem tychonoff (ι : Type u) (X : ι → Type v) [∀ i, TopologicalSpace (X i)]
    (h : ∀ i, CompactSpace (X i)) : CompactSpace (∀ i, X i) :=
  @Pi.compactSpace ι X _ h

end AC.Ch06
