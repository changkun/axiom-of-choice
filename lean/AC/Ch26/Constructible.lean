import AC.Ch16.Hierarchy
import AC.Ch25.Projective
import AC.Ch26.Uniformization

/-!
# 可构造宇宙中的一致化（定理 26.5）

本文件中正文的定理只写陈述，不含证明。它建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。

* 前提 `𝐕 = 𝐋` 是第 16 章的 `AC.Ch16.VEqL.{u}`：Mathlib 的 `ZFSet.{u}` 的每个集合都可构造。它是关于
  `ZFSet` 这一个模型的命题，不是 ZF 中的可证性。结论说的是 Lean 的类型 `X`、`Y` 和第 25 章只在类型上定义的
  射影层级；陈述不把 `X`、`Y` 编码进 `ZFSet`。取一个从 `X` 到 `ZFSet.{u}` 的单射，`X` 的点和子集就是
  `ZFSet.{u}` 中一个集合的元素和子集，这个集合的每个子集也都来自 `X` 的子集；这一点 Lean 中没有写出。
* 空间取在与 `ZFSet.{u}` 同一层的 `Type u` 中。波兰空间至多有连续统那么多个点，与 `Type 0` 中的一个空间
  同胚，`Σ¹_n` 在同胚下不变，所以 `u = 0` 的情形已经说到全部波兰空间，陈述不因取哪一层而少说什么。
* 一致化写成图像（`IsUniformization`），`Σ¹_n` 是第 25 章的 `AC.Ch25.IsSigma1`。
-/

namespace AC.Ch26

universe u

open AC.Ch25 (IsSigma1)

/-- 定理 26.5（可构造宇宙中的一致化）的陈述：设每个集合都可构造，`X`、`Y` 是波兰空间。则对每个 `n ≥ 2`，
每个 `Σ¹_n` 集 `P ⊆ X × Y` 都有一个一致化，它的图像是 `Σ¹_n` 集。只有陈述，没有证明。 -/
def ConstructibleUniformization : Prop :=
  AC.Ch16.VEqL.{u} →
    ∀ (X Y : Type u) [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
      (n : ℕ), 2 ≤ n → ∀ P : Set (X × Y), IsSigma1 n P → ∃ G, IsUniformization P G ∧ IsSigma1 n G

end AC.Ch26
