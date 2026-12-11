import AC.Ch16.Hierarchy
import AC.Ch25.Projective

/-!
# 可构造宇宙中的实数（定理 25.6，推论 25.1）

本文件中正文的定理只写陈述，不含证明。它建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。

* 前提 `𝐕 = 𝐋` 是第 16 章的 `AC.Ch16.VEqL.{0}`：Mathlib 的 `ZFSet.{0}` 的每个集合都可构造。它是关于
  `ZFSet` 这一个模型的命题，不是 ZF 中的可证性。结论说的是 Lean 的类型 `ℕ → ℕ` 和 `ℝ` 的子集，射影层级
  只在类型上定义。前提和结论说的是同一批 `ℕ → ℕ` 的元素：第 24 章的 `AC.Ch24.seqCode_bijective_funs`
  证明，`AC.Ch24.seqCode` 把 `ℕ → ℕ` 一一对应到 `ZFSet` 中从 `ω` 到 `ω` 的函数组成的集合；`ℕ^ℕ` 的子集
  经 `AC.Ch24.setCode` 写成 `ZFSet` 的元素。`ℝ` 没有编码。
* 定理 25.6：`ConstructibleRealsWellOrder`，照正文只说有这样的良序。`r` 是 `⪯` 的严格部分。
* 推论 25.1：`ConstructibleIrregularSets`。Lebesgue 可测和 Baire 性质是第 0.6 节的
  `AC.Sec06.IsLebesgueMeasurable` 和 `AC.Sec06.HasBaireProperty`；完全集性质是第 24 章的
  `AC.Ch24.HasPerfectSetProperty`（定义 24.2），它不成立就是集合不可数并且不包含非空的完全集。
-/

namespace AC.Ch25

open AC.Sec06 (HasBaireProperty)
open AC.Ch24 (HasPerfectSetProperty)

/-- 定理 25.6（Gödel）的陈述：设每个集合都可构造。则 `ℕ^ℕ` 有一个良序 `⪯`（`r` 是它的严格部分），集合
`{(x, y) : x ⪯ y}` 是 `Δ¹_2` 集，并且每个元素前面只有可数多个元素。只有陈述，没有证明。 -/
def ConstructibleRealsWellOrder : Prop :=
  AC.Ch16.VEqL.{0} →
    ∃ r : (ℕ → ℕ) → (ℕ → ℕ) → Prop, IsWellOrder (ℕ → ℕ) r ∧
      IsDelta1 2 {p : (ℕ → ℕ) × (ℕ → ℕ) | r p.1 p.2 ∨ p.1 = p.2} ∧
      ∀ y : ℕ → ℕ, AC.Sec05.IsCountable {x : ℕ → ℕ | r x y}

/-- 推论 25.1 的陈述：设每个集合都可构造。则 `ℝ` 有不是 Lebesgue 可测集的 `Δ¹_2` 子集，也有没有 Baire
性质的 `Δ¹_2` 子集；`ℝ` 和 `ℕ^ℕ` 各有一个不可数的 `Π¹_1` 子集，它不包含非空的完全集，即没有完全集性质
（定义 24.2）。只有陈述，没有证明。 -/
def ConstructibleIrregularSets : Prop :=
  AC.Ch16.VEqL.{0} →
    (∃ A : Set ℝ, IsDelta1 2 A ∧ ¬ AC.Sec06.IsLebesgueMeasurable A) ∧
    (∃ A : Set ℝ, IsDelta1 2 A ∧ ¬ HasBaireProperty A) ∧
    (∃ A : Set ℝ, IsPi1 1 A ∧ ¬ HasPerfectSetProperty A) ∧
    (∃ A : Set (ℕ → ℕ), IsPi1 1 A ∧ ¬ HasPerfectSetProperty A)

end AC.Ch25
