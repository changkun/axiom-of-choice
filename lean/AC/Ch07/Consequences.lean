import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import AC.Defs
import AC.Ch07.Principles
import AC.Ch07.Ultrafilter

/-!
# 超滤子引理的推论：Hahn–Banach 定理、代数闭包、Krein–Milman 定理（定理 7.14 至 7.16）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

正文只给出这三个定理的证明思路。在 Lean 中，定理 7.14、7.15 的结论和定理 7.16 反方向的
结论（选择公理）本身都可以证明，不用假设，所以一个不用假设的证明说明不了蕴含。
这里的做法与第 6 章的反方向一样：

* 定理 7.14、7.15 和定理 7.16 的反方向在这里只写陈述（`def … : Prop`）：
  `UltrafilterImpliesHahnBanach`、`UltrafilterImpliesAlgebraicClosure`、
  `KreinMilmanUltrafilterImpliesChoice`。其中定理 7.14 的陈述在第 9 章的文件中有证明：
  `AC.Ch09.hahnBanach_of_ultrafilterLemma`，照定理 9.3 的论证写出。
* 定理 7.14、7.15 的结论各有一个引用 Mathlib 的证明：`hahnBanach`
  （`exists_extension_of_le_sublinear`），`algebraicClosureExistsUnique`
  （`AlgebraicClosure`、`IsAlgClosure.equiv`）。它们说明这两个结论在 `AC` 中成立，
  与 Mathlib 的定理一致；它们不说明蕴含，陈述是否写对要对照正文。
* 定理 7.16 的正方向 `kreinMilman_and_ultrafilter_of_ac`：超滤子引理部分是定理 7.8，
  用到假设；Krein–Milman 定理部分是 `kreinMilman`，引用 Mathlib 的
  `IsCompact.extremePoints_nonempty`，不用假设，用的是 Lean 内置的选择公理，
  它与假设是同一个原理。
-/

namespace AC.Ch07

universe u

/-- 定理 7.14 的陈述：在 ZF 中，超滤子引理推出 Hahn–Banach 定理。 -/
def UltrafilterImpliesHahnBanach : Prop := UltrafilterLemma.{u} → HahnBanach.{u}

/-- 定理 7.14 的结论 `HahnBanach` 本身，引用 Mathlib 的 `exists_extension_of_le_sublinear`
（Mathlib 用 Zorn 引理证明它）。 -/
theorem hahnBanach : HahnBanach.{u} := by
  intro L _ _ p hadd hhom M f hf
  exact exists_extension_of_le_sublinear ⟨M, f⟩ p (fun c hc x => hhom c hc.le x) hadd hf

/-- 定理 7.15 的陈述：在 ZF 中，超滤子引理推出每个域都有代数闭包，并且代数闭包在 `K` 上
同构。 -/
def UltrafilterImpliesAlgebraicClosure : Prop :=
  UltrafilterLemma.{u} → AlgebraicClosureExistsUnique.{u}

/-- 定理 7.15 的结论 `AlgebraicClosureExistsUnique` 本身，引用 Mathlib 的 `AlgebraicClosure`
和 `IsAlgClosure.equiv`。 -/
theorem algebraicClosureExistsUnique : AlgebraicClosureExistsUnique.{u} := by
  intro K _
  refine ⟨⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance⟩, ?_⟩
  intro L₁ L₂ _ _ _ _ h₁ h₂
  exact ⟨IsAlgClosure.equiv K L₁ L₂⟩

/-- 定义 7.7 的 Krein–Milman 定理，引用 Mathlib 的 `IsCompact.extremePoints_nonempty`。
Mathlib 的端点用开线段定义：`e` 在 `x`、`y` 之间的开线段上就推出 `x = y = e`。
中点在开线段上，所以 Mathlib 的端点满足定义 7.7。 -/
theorem kreinMilman : KreinMilman.{u} := by
  intro E _ _ _ _ _ _ _ C hne hC _
  -- 加法和数乘连续，所以取负 `x ↦ (-1) • x` 也连续。
  have : IsTopologicalAddGroup E :=
    { continuous_neg := by
        simpa using (continuous_const_smul (-1 : ℝ) : Continuous fun x : E => (-1 : ℝ) • x) }
  obtain ⟨e, he⟩ := hC.extremePoints_nonempty hne
  rw [mem_extremePoints] at he
  refine ⟨e, he.1, fun x hx y hy hxy => he.2 x hx y hy ⟨1 / 2, 1 / 2, by norm_num, by norm_num,
    by norm_num, ?_⟩⟩
  rw [hxy, smul_add]

/-- 定理 7.16：在 ZF 中，选择公理推出 Krein–Milman 定理和超滤子引理。超滤子引理部分是
定理 7.8，用到假设 `h`；Krein–Milman 定理部分引用 Mathlib（`kreinMilman`），不用 `h`，
用的是 Lean 内置的选择公理，它与假设是同一个原理。正文对这一部分也只引用标准结果。 -/
theorem kreinMilman_and_ultrafilter_of_ac :
    AxiomOfChoice.{u} → KreinMilman.{u} ∧ UltrafilterLemma.{u} :=
  fun h => ⟨kreinMilman, ultrafilter_of_ac h⟩

/-- 定理 7.16 反方向的陈述（Bell 和 Fremlin 1972）：Krein–Milman 定理和超滤子引理都成立，
则选择公理成立。 -/
def KreinMilmanUltrafilterImpliesChoice : Prop :=
  KreinMilman.{u} ∧ UltrafilterLemma.{u} → AxiomOfChoice.{u}

end AC.Ch07
