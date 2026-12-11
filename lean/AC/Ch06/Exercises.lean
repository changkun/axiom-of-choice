import ACStrict.Surjection
import ACStrict.WellOrder
import ACStrict.Zorn

/-!
# 第 6 章的 Lean 题（习题 6.8）的解答

两个命题都由本章已有的定理组合得到，不展开任何定义。这个文件只导入库 `ACStrict`，
证明也不经过 Mathlib，所以公理报告与 `ACStrict` 中的一样有意义。两份报告不同：
经过良序定理的证明不依赖任何公理；经过 Zorn 引理的证明带有 `propext` 和 `Quot.sound`，
它们来自 `ACStrict.ac_of_zorn`，即部分选择函数的包含关系的反对称性。
-/

namespace AC.Ch06.Exercises

universe u

/-- 习题 6.8：在 `ACStrict` 中，良序定理推出每个满射有右逆。 -/
theorem rightInverse_of_wellOrdering :
    ACStrict.WellOrderingTheorem.{u} → ACStrict.RightInverse.{u} :=
  fun h => ACStrict.rightInverse_of_ac (ACStrict.ac_of_wellOrdering h)

/-- info: 'AC.Ch06.Exercises.rightInverse_of_wellOrdering' does not depend on any axioms -/
#guard_msgs in #print axioms rightInverse_of_wellOrdering

/-- 习题 6.8：在 `ACStrict` 中，设排中律成立，则 Zorn 引理推出每个满射有右逆。 -/
theorem rightInverse_of_zorn (em : ∀ p : Prop, p ∨ ¬p) :
    ACStrict.ZornLemma.{u} → ACStrict.RightInverse.{u} :=
  fun h => ACStrict.rightInverse_of_ac (ACStrict.ac_of_zorn em h)

/-- info: 'AC.Ch06.Exercises.rightInverse_of_zorn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rightInverse_of_zorn

end AC.Ch06.Exercises
