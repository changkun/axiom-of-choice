import AC.Ch23.Measurable

/-!
# 第 23 章的 Lean 题（习题 23.8）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

习题 23.8 是习题 23.6 的 Lean 写法，只要求 `κ` 无穷：`κ` 上 κ 完备的非主超滤子的成员都在 `κ` 中
无界；对每个序数 `γ < κ`，`κ` 不是 `γ` 个有界集的并。证明用定理 23.4 的引理 `notMem_of_mk_lt` 和
`mk_Iic_lt`。
-/

namespace AC.Ch23.Exercises

universe u

open Cardinal AC.Ch12
open Set Filter Ordinal

/-- 习题 23.8 第 1 题（习题 23.6 的第一句）：`𝓤` 的每个成员 `A` 在 `κ` 中无界：每个 `β` 之后都有
`A` 的元素。否则 `A ⊆ β + 1`，而 `β + 1` 的元素少于 `κ` 个，不属于 `𝓤`。 -/
theorem unbounded_of_mem {κ : Cardinal.{u}} {𝓤 : Ultrafilter κ.ord.ToType} (hκ : ℵ₀ ≤ κ)
    (hnp : ¬ IsPrincipal 𝓤) (hc : IsComplete κ 𝓤) {A : Set κ.ord.ToType} (hA : A ∈ 𝓤)
    (β : κ.ord.ToType) : ∃ α ∈ A, β < α := by
  by_contra h
  push Not at h
  have hsub : A ⊆ Iic β := fun α hα => h α hα
  exact notMem_of_mk_lt hc hnp (mk_Iic_lt hκ β) (mem_of_superset hA hsub)

/-- 习题 23.8 第 2 题（习题 23.6 的第二句）：设 `γ < κ`，`(B ξ)_{ξ<γ}` 中每个 `B ξ` 都在 `κ` 中有界，
则它们的并不是 `κ`。每个 `B ξ` 的补集属于 `𝓤`，由 κ 完备，它们的交属于 `𝓤`，所以不是空集。 -/
theorem iUnion_ne_univ_of_bddAbove {κ : Cardinal.{u}} {𝓤 : Ultrafilter κ.ord.ToType}
    (hκ : ℵ₀ ≤ κ) (hnp : ¬ IsPrincipal 𝓤) (hc : IsComplete κ 𝓤) {γ : Ordinal.{u}}
    (hγ : γ < κ.ord) (B : γ.ToType → Set κ.ord.ToType) (hB : ∀ ξ, BddAbove (B ξ)) :
    (⋃ ξ, B ξ) ≠ Set.univ := by
  intro hU
  have := isComplete_iff_cardinalInterFilter.1 hc
  -- 每个 `B ξ` 包含于某个 `β + 1`，所以不属于 `𝓤`，它的补集属于 `𝓤`。
  have hcompl : ∀ ξ, (B ξ)ᶜ ∈ 𝓤 := by
    intro ξ
    obtain ⟨β, hβ⟩ := hB ξ
    refine Ultrafilter.compl_mem_iff_notMem.2 fun hmem => ?_
    exact notMem_of_mk_lt hc hnp (mk_Iic_lt hκ β) (mem_of_superset hmem fun α hα => hβ hα)
  have hγ' : #γ.ToType < κ := by
    rw [mk_toType]
    exact lt_ord.1 hγ
  have hI := (cardinal_iInter_mem (l := (𝓤 : Filter κ.ord.ToType)) hγ').2 hcompl
  rw [← compl_iUnion, hU, compl_univ] at hI
  exact Ultrafilter.empty_notMem hI

end AC.Ch23.Exercises
