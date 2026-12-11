import AC.Ch06.Basis
import AC.Ch06.MaximalIdeal
import AC.Ch06.Kelley
import AC.Ch07.Dependent
import AC.Ch10.Baire
import AC.Ch10.Exercises
import AC.Ch11.Absorb

/-!
# 一般定理推出病态的点集（定理 39.1 第 1、2 条，定理 39.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

各条都把正文的原理写成假设，照正文的证明把前面各章的声明接起来，不另外陈述那些原理：
Lebesgue 可测和 Baire 性质是第 0.6 节的 `AC.Sec06.IsLebesgueMeasurable`、`AC.Sec06.HasBaireProperty`，
Vitali 集是第 10 章的 `AC.Ch10.IsVitali`，Hahn–Banach 定理是第 7 章的 `AC.Ch07.HahnBanach`，
Banach–Tarski 定理的结论是第 11 章的 `AC.Ch11.BanachTarski`。

* 定理 39.1 第 1 条：定理 10.1（`AC.Ch10.exists_vitali`）、命题 10.3、定理 7.3 和 7.4、推论 10.1。
* 定理 39.1 第 2 条：三个反方向，再用第 1 条。定理 6.8 和 6.9 的反方向在第 6 章只有陈述
  （`AC.Ch06.BasisImpliesChoice`、`AC.Ch06.MaximalIdealImpliesChoice`），这里是显式的假设；
  定理 6.10 的反方向是 `AC.Ch06.ac_of_tychonoff`。
* 定理 39.2 第 1 条（Foreman 和 Wehrung）只有陈述 `HahnBanachImpliesNonMeasurable`。
* 定理 39.2 第 2 条以第 11 章只有陈述的 `AC.Ch11.HahnBanachImpliesFreeParadox`（Pawlikowski 的一步）
  为假设，照定理 11.4、11.5 的证明推出 Banach–Tarski 定理，只是把那里定理 11.3 的一步换成这个假设。
* 最后五个声明（`axiomOfChoice_builtin` 等）说明定理 39.2 第 1 条的命题和上面三个只有陈述的假设在 `AC` 中
  由 Lean 内置的选择公理立即可证；以这些假设为前提的各条因此在 Lean 中不靠假设也成立，它们证实的是
  在所引的一步成立的前提下正文其余的论证正确。各条的证明不用这五个声明。
-/

namespace AC.Ch39

open Set Pointwise Function
open AC.Sec06 (IsLebesgueMeasurable HasBaireProperty)
open AC.Ch10 (IsVitali)

/-- 定理 39.1 第 1 条的结论：存在不是 Lebesgue 可测集的实数集，也存在没有 Baire 性质的实数集。 -/
def PathologicalReals : Prop :=
  (∃ A : Set ℝ, ¬ IsLebesgueMeasurable A) ∧ ∃ B : Set ℝ, ¬ HasBaireProperty B

/-- 定理 39.1 第 1 条：选择公理推出存在不可测的实数集和没有 Baire 性质的实数集。由定理 10.1 取
Vitali 集；由命题 10.3 它没有 Baire 性质；由定理 7.3、7.4 得到可数选择公理，由推论 10.1 它不可测。 -/
theorem pathologicalReals_of_ac (hAC : AxiomOfChoice.{0}) : PathologicalReals := by
  obtain ⟨V, hV⟩ := Ch10.exists_vitali hAC
  have hCC : CountableChoice.{0} :=
    Ch07.countableChoice_of_dependentChoice (Ch07.dependentChoice_of_ac hAC)
  exact ⟨⟨V, hV.not_lebesgueMeasurable hCC⟩, ⟨V, hV.not_hasBaireProperty⟩⟩

/-- 定理 39.1 第 2 条（向量空间有基）：设定理 6.8 的反方向成立，则"每个向量空间都有基"推出第 1 条的
结论。反方向在第 6 章只有陈述，这里是假设 `hB`。 -/
theorem pathologicalReals_of_basis (hB : Ch06.BasisImpliesChoice.{0})
    (h : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V],
      ∃ s : Set V, LinearIndepOn K id s ∧ Submodule.span K s = ⊤) : PathologicalReals :=
  pathologicalReals_of_ac (hB h)

/-- 定理 39.1 第 2 条（极大理想）：设定理 6.9 的反方向成立，则"每个含单位元、`1 ≠ 0` 的交换环都有
极大理想"推出第 1 条的结论。反方向在第 6 章只有陈述，这里是假设 `hM`。 -/
theorem pathologicalReals_of_maximalIdeal (hM : Ch06.MaximalIdealImpliesChoice.{0})
    (h : ∀ (R : Type) [CommRing R] [Nontrivial R], ∃ M : Ideal R, M.IsMaximal) :
    PathologicalReals :=
  pathologicalReals_of_ac (hM h)

/-- 定理 39.1 第 2 条（Tychonoff 定理）：Tychonoff 定理推出第 1 条的结论，经过定理 6.10 的反方向。 -/
theorem pathologicalReals_of_tychonoff (hT : TychonoffTheorem.{0}) : PathologicalReals :=
  pathologicalReals_of_ac (Ch06.ac_of_tychonoff hT)

/-! ## 定理 39.2 -/

/-- 定理 39.2 第 1 条（Foreman 和 Wehrung）：Hahn–Banach 定理推出存在不是 Lebesgue 可测集的实数集。
只有陈述，没有证明。 -/
def HahnBanachImpliesNonMeasurable : Prop :=
  Ch07.HahnBanach.{0} → ∃ A : Set ℝ, ¬ IsLebesgueMeasurable A

section BanachTarski

open AC.Ch11

/-- 定理 39.2 第 2 条的证明：设 Pawlikowski 的一步成立，即 Hahn–Banach 定理推出 `F₂` 的每个自由作用
都有悖论分解，则 Hahn–Banach 定理推出 Hausdorff 悖论。照定理 11.4 的证明，只把定理 11.3 换成假设。 -/
theorem hausdorffParadox_of_hahnBanach (hP : HahnBanachImpliesFreeParadox.{0})
    (hHB : Ch07.HahnBanach.{0}) : HausdorffParadox := by
  refine ⟨fixedSet, fun x hx => hx.1, fixedSet_countable, ?_⟩
  let _ := sphereAction
  have : Nonempty ↥(sphere2 \ fixedSet) := (sphere2_diff_nonempty fixedSet_countable).to_subtype
  -- 去掉 `D` 以后作用是自由的。
  have hfree : IsFreeAction F₂ ↥(sphere2 \ fixedSet) := by
    intro g y hy
    by_contra hg
    apply y.2.2
    refine ⟨y.2.1, rotHom g, ⟨g, rfl⟩, fun h1 => hg ?_, congrArg Subtype.val hy⟩
    exact twoRotationsFree.2.1 (h1.trans (map_one rotHom).symm)
  -- 定理 11.3 的一步换成假设：Hahn–Banach 定理给出 `F₂`-悖论分解，再搬到 `SO(3)` 的作用上。
  obtain ⟨A, A', hA⟩ := hP hHB _ this hfree
  have h := hA.image rotHom Subtype.val Subtype.val_injective (fun _ _ => rfl)
  rw [image_univ, Subtype.range_coe] at h
  exact ⟨_, _, h⟩

/-- 定理 39.2 第 2 条：设 Pawlikowski 的一步（`AC.Ch11.HahnBanachImpliesFreeParadox`）成立，则
Hahn–Banach 定理推出定理 11.5 的结论，闭单位球有悖论分解。照定理 11.5 的证明，由上面的 Hausdorff
悖论、引理 11.3 的两条（`AC.Ch11.absorbCountable`、`AC.Ch11.absorbCenter`）和命题 11.1 第 3 条。 -/
theorem banachTarski_of_hahnBanach (hP : HahnBanachImpliesFreeParadox.{0})
    (hHB : Ch07.HahnBanach.{0}) : BanachTarski := by
  -- `S²` 有 `SO(3)`-悖论分解：Hausdorff 悖论、引理 11.3 第 1 条、命题 11.1 第 3 条。
  obtain ⟨D, hDS, hDc, hD⟩ := hausdorffParadox_of_hahnBanach hP hHB
  have hS : HasParadoxicalDecomp SO3 sphere2 :=
    hD.of_equidecomposable (absorbCountable D hDS hDc).symm
  obtain ⟨A₀, A₀', hne, hA₀, hA₀', hdisj, hA₀S, hA₀'S⟩ := hS
  -- 沿半径延伸成 `B \ {0}` 的悖论分解。
  have hball : IsParadoxicalDecomp SO3 (ball3 \ {0}) (radial A₀) (radial A₀') := by
    rw [← radial_sphere2]
    obtain ⟨x, hx⟩ := hne
    refine ⟨⟨x, x, hx, 1, one_pos, le_rfl, (one_smul ℝ x).symm⟩, ?_, ?_,
      radial_disjoint hA₀ hA₀' hdisj, hA₀S.radial hA₀ le_rfl, hA₀'S.radial hA₀' le_rfl⟩
    · rintro _ ⟨y, hy, t, ht⟩
      exact ⟨y, hA₀ hy, t, ht⟩
    · rintro _ ⟨y, hy, t, ht⟩
      exact ⟨y, hA₀' hy, t, ht⟩
  -- 每个旋转是等距变换，再补回球心：引理 11.3 第 2 条、命题 11.1 第 3 条。
  have hiso := hball.image SO3.toIsom id injective_id (fun _ _ => rfl)
  simp only [image_id] at hiso
  exact HasParadoxicalDecomp.of_equidecomposable absorbCenter.symm ⟨_, _, hiso⟩

end BanachTarski

/-! ## 在 `AC` 中立即可证的命题

下面五个声明说明：定理 39.2 第 1 条的命题，以及定理 39.1 第 2 条、定理 39.2 第 2 条所用的三个只有陈述的
命题，在 `AC` 中由 Lean 内置的选择公理立即可证，证明不用 Hahn–Banach 定理，也不用基、极大理想或
Pawlikowski 的论证。本章表中的各行都不用它们。 -/

/-- 定理 39.1 第 2 条和定理 39.2 的说明：在 `AC` 中选择公理由 Lean 内置的选择公理立即可证
（`Set.Nonempty.some`）。本章的各行不用它。 -/
theorem axiomOfChoice_builtin : AxiomOfChoice.{0} :=
  fun _ hS => ⟨fun i => (hS i).some, fun i => (hS i).some_mem⟩

/-- 定理 39.1 第 2 条的说明：定理 6.8 的反方向 `AC.Ch06.BasisImpliesChoice` 在 `AC` 中不用前提就成立。 -/
theorem basisImpliesChoice_builtin : Ch06.BasisImpliesChoice.{0} :=
  fun _ => axiomOfChoice_builtin

/-- 定理 39.1 第 2 条的说明：定理 6.9 的反方向 `AC.Ch06.MaximalIdealImpliesChoice` 在 `AC` 中不用前提就成立。 -/
theorem maximalIdealImpliesChoice_builtin : Ch06.MaximalIdealImpliesChoice.{0} :=
  fun _ => axiomOfChoice_builtin

/-- 定理 39.2 第 1 条的说明：`HahnBanachImpliesNonMeasurable` 在 `AC` 中可证，结论由 Lean 内置的选择公理和
定理 39.1 第 1 条得到，不用 Hahn–Banach 定理。 -/
theorem hahnBanachImpliesNonMeasurable_builtin : HahnBanachImpliesNonMeasurable :=
  fun _ => (pathologicalReals_of_ac axiomOfChoice_builtin).1

/-- 定理 39.2 第 2 条的说明：Pawlikowski 的一步 `AC.Ch11.HahnBanachImpliesFreeParadox` 在 `AC` 中可证，
结论由 Lean 内置的选择公理和定理 11.3 得到，不用 Hahn–Banach 定理。 -/
theorem hahnBanachImpliesFreeParadox_builtin : Ch11.HahnBanachImpliesFreeParadox.{0} :=
  fun _ _ _ hX hfree => by
    have := hX
    exact Ch11.hasParadoxicalDecomp_of_free_of_ac axiomOfChoice_builtin hfree

end AC.Ch39
