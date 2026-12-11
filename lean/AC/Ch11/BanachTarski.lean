import Mathlib.Topology.MetricSpace.Bounded
import AC.Ch11.Rotations

/-!
# Hausdorff 悖论与 Banach–Tarski 定理（定理 11.4、引理 11.3、定理 11.5、推论 11.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

`SO(3)` 按 Mathlib 的作用作用在整个 `ℝ³` 上，`ℝ³` 的等距变换群是 `E3 ≃ᵢ E3`。
`S²` 的子集在 `SO(3)` 作用于 `S²` 时分解等价，与作用于 `ℝ³` 时分解等价是一回事，
因为各块都在 `S²` 中。本文件只写出陈述：定理 11.4 的证明在 `AC.Ch11.Hausdorff` 中，
引理 11.3 和定理 11.5 的证明在 `AC.Ch11.Absorb` 中，推论 11.1 没有证明。
-/

namespace AC.Ch11

open Set Pointwise

/-- 定理 11.4（Hausdorff 悖论）：有可数集 `D ⊆ S²`，使 `S² \ D` 有 `SO(3)`-悖论分解。 -/
def HausdorffParadox : Prop :=
  ∃ D : Set E3, D ⊆ sphere2 ∧ D.Countable ∧ HasParadoxicalDecomp SO3 (sphere2 \ D)

/-- 引理 11.3 第 1 条：`D ⊆ S²` 可数，则 `S² ∼_{SO(3)} S² \ D`。 -/
def AbsorbCountable : Prop :=
  ∀ D : Set E3, D ⊆ sphere2 → D.Countable → Equidecomposable SO3 sphere2 (sphere2 \ D)

/-- 引理 11.3 第 2 条：闭单位球 `B` 与 `B \ {0}` 在等距变换群下分解等价。 -/
def AbsorbCenter : Prop := Equidecomposable (E3 ≃ᵢ E3) ball3 (ball3 \ {0})

/-- 定理 11.5（Banach–Tarski 定理）：闭单位球 `B` 有 `ℝ³` 的等距变换群下的悖论分解。 -/
def BanachTarski : Prop := HasParadoxicalDecomp (E3 ≃ᵢ E3) ball3

/-- 推论 11.1（Banach–Tarski 定理的强形式）：`ℝ³` 中任意两个内部非空的有界集合分解等价；
特别地，`B` 与两个不相交的闭单位球之并分解等价。 -/
def BanachTarskiStrong : Prop :=
  (∀ P Q : Set E3, Bornology.IsBounded P → (interior P).Nonempty → Bornology.IsBounded Q →
    (interior Q).Nonempty → Equidecomposable (E3 ≃ᵢ E3) P Q) ∧
  ∀ v w : E3, 2 < dist v w →
    Equidecomposable (E3 ≃ᵢ E3) ball3 (Metric.closedBall v 1 ∪ Metric.closedBall w 1)

end AC.Ch11
