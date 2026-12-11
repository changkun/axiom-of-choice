import Mathlib.RingTheory.Ideal.Maximal
import AC.Defs

/-!
# 每个含单位元的交换环有极大理想（定理 6.9）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

Mathlib 的 `CommRing R` 是含单位元的交换环，`Nontrivial R` 说 `1 ≠ 0`。
`M.IsMaximal` 说 `M` 不是整个环，并且比 `M` 大的理想只有整个环。

* `exists_maximal_ideal` 引用 Mathlib 的 `Ideal.exists_maximal`。
* `maximalIdeal_of_zorn` 按正文的证明：对全体真理想用 Zorn 引理（定理 6.2）。
* 反方向（Hodges 1979，正文按 Erné 1995 的论证写出证明思路）只写陈述
  `MaximalIdealImpliesChoice`。
-/

namespace AC.Ch06

universe u

/-- 定理 6.9：设 `R` 是含单位元的交换环，`1 ≠ 0`，则 `R` 有极大理想。 -/
theorem exists_maximal_ideal (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ M : Ideal R, M.IsMaximal :=
  Ideal.exists_maximal R

/-- 定理 6.9（正文的证明）：设 Zorn 引理成立，则每个满足 `1 ≠ 0` 的含单位元的交换环 `R` 有极大理想。 -/
theorem maximalIdeal_of_zorn : ZornLemma.{u} →
    ∀ (R : Type u) [CommRing R] [Nontrivial R], ∃ M : Ideal R, M.IsMaximal := by
  intro hZ R _ _
  -- `P` 是 `R` 的全体真理想，即不含 `1` 的理想，按包含关系排序。
  let P := {J : Ideal R // (1 : R) ∉ J}
  have hbound : ∀ c : Set P, IsChain (· ≤ ·) c → BddAbove c := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | hne
    · -- 空链：`1 ≠ 0`，所以零理想是真理想，它是空链的上界。
      refine ⟨⟨⊥, ?_⟩, fun _ h => h.elim⟩
      rw [Submodule.mem_bot]
      exact one_ne_zero
    · -- 非空链：上界是链中各理想的并 `U`。它是理想，并且不含 `1`。
      let D : Set (Ideal R) := Subtype.val '' c
      have hD : D.Nonempty := hne.image _
      have hdir : DirectedOn (· ≤ ·) D :=
        (hc.image_of_map_rel _ _ Subtype.val fun _ _ h => h).directedOn
      have h1 : (1 : R) ∉ sSup D := by
        rw [Submodule.mem_sSup_of_directed hD hdir]
        rintro ⟨J, ⟨K, -, rfl⟩, hJ⟩
        exact K.2 hJ
      exact ⟨⟨sSup D, h1⟩, fun K hK => (le_sSup (Set.mem_image_of_mem Subtype.val hK) : K.1 ≤ sSup D)⟩
  -- 由 Zorn 引理，`P` 有极大元 `m`，它就是极大理想。
  obtain ⟨m, hm⟩ := hZ P hbound
  refine ⟨m.1, Ideal.isMaximal_iff.2 ⟨m.2, fun J x hmJ hxm hxJ => ?_⟩⟩
  by_contra h1
  have hJm : (⟨J, h1⟩ : P) = m := hm ⟨J, h1⟩ hmJ
  exact hxm (congrArg Subtype.val hJm ▸ hxJ)

/-- 定理 6.9 反方向（Hodges 1979）的陈述：若每个满足 `1 ≠ 0` 的含单位元的交换环都有极大理想，则选择公理成立。 -/
def MaximalIdealImpliesChoice : Prop :=
  (∀ (R : Type u) [CommRing R] [Nontrivial R], ∃ M : Ideal R, M.IsMaximal) →
    AxiomOfChoice.{u}

end AC.Ch06
