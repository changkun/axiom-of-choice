import AC.Ch06.Lemmas

/-!
# 基数可比较与良序定理等价（定理 6.4）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。两个方向都把所用的原理写成显式假设，
证明按书中的论证写。

* 良序定理推出基数可比较：把两个集合良序化，由引理 6.2，一个良序同构于另一个的前段，
  这给出一个单射。
* 基数可比较推出良序定理（Hartogs 1915）：由引理 6.3，有一个序数 `o` 不能单射进 `α`。
  由可比较性，`α` 单射进 `o`，把 `o` 的顺序拉回到 `α` 上。
-/

namespace AC.Ch06

universe u

/-- 定理 6.4：设良序定理成立，则任意两个集合 `α`、`β` 之间，总有一个能单射进另一个。 -/
theorem comparability_of_wellOrdering : WellOrderingTheorem.{u} → CardinalComparability.{u} := by
  intro hW α β
  obtain ⟨r, hr⟩ := hW α
  obtain ⟨s, hs⟩ := hW β
  exact @wellOrder_embedding α β r s hr hs

/-- 定理 6.4 反方向（Hartogs 1915）：设任意两个集合可比较，则每个集合 `α` 上都有良序。 -/
theorem wellOrdering_of_comparability : CardinalComparability.{u} → WellOrderingTheorem.{u} := by
  intro hC α
  -- 引理 6.3：序数 `o` 不能单射进 `α`。`o.ToType` 是与 `o` 序同构的良序集。
  obtain ⟨o, ho⟩ := hartogs_toType α
  rcases hC α o.ToType with hf | hg
  · -- `α` 单射进 `o.ToType`：把 `o.ToType` 上的良序 `<` 沿单射拉回到 `α` 上。
    obtain ⟨f⟩ := hf
    exact ⟨_, (RelEmbedding.preimage f (· < ·)).isWellOrder⟩
  · -- `o.ToType` 单射进 `α`：与引理 6.3 矛盾。
    obtain ⟨g⟩ := hg
    exact (ho.false g).elim

end AC.Ch06
