import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Order.Lex
import AC.Sec05

/-!
# 代数闭包（定理 8.15、定理 8.16、定理 8.17）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

`IsAlgClosure K L` 是 Mathlib 的"`L` 是 `K` 的代数闭包"：`L` 是代数闭域，并且 `L` 的每个元素都是
`K` 上的代数元，`K` 经由 `Algebra K L` 看作 `L` 的子域，这是第 0.6 节的定义。`algebraicClosure ℚ ℂ`
是 `ℂ` 中 `ℚ` 上的代数元组成的子域，即 `\overline{ℚ}`。定理 8.16 的可数是第 0.5 节的
`AC.Sec05.IsCountable`，定理 8.15 的可数是 Mathlib 的 `Set.Countable`（第 0.6 节），两者一致。
`L₁ ≃ₐ[K] L₂` 是保持 `K` 中每个元素不动的域同构。

* 定理 8.15：域和代数闭引用 Mathlib 的 `algebraicClosure.isAlgClosure`（其中用到代数基本定理
  `Complex.isAlgClosed`）；可数按正文的证明，`z ↦ (p_z, k_z)` 是单射。
* 定理 8.16 第 1 条引用 Mathlib 的 `AlgebraicClosure` 和 `Algebra.IsAlgebraic.cardinalMk_le_max`，
  第 2 条引用 `IsAlgClosure.equiv`。两者都没有沿枚举构造，第 2 条没有用到可数的假设。
* 定理 8.17 的存在引用 Mathlib 的 `AlgebraicClosure`，唯一引用 `IsAlgClosure.equiv`，没有以超滤子
  引理为假设。以超滤子引理为假设的形式与第 7 章的定理 7.15 是同一个命题，只写陈述，
  见 `AC.Ch07.UltrafilterImpliesAlgebraicClosure`。
-/

namespace AC.Ch08

universe u v w

open Polynomial

/-- 第 0.5 节的可数与 Mathlib 的 `Countable` 一致（定理 8.16 的证明所用）。 -/
theorem isCountable_iff_countable (X : Type u) : Sec05.IsCountable X ↔ Countable X := by
  rw [Sec05.isCountable_iff_embedding, countable_iff_nonempty_embedding]

/-- 定理 8.15：复数中全体代数数组成的集合 `algebraicClosure ℚ ℂ`（它的元素恰是满足 `IsAlgebraic ℚ z`
的复数 `z`）是 `ℚ` 的代数闭包，并且是可数集。 -/
theorem algebraicNumbers_isAlgClosure :
    (∀ z : ℂ, z ∈ algebraicClosure ℚ ℂ ↔ IsAlgebraic ℚ z) ∧
      IsAlgClosure ℚ (algebraicClosure ℚ ℂ) ∧ Set.Countable {z : ℂ | IsAlgebraic ℚ z} := by
  refine ⟨fun z => mem_algebraicClosure_iff, inferInstance, ?_⟩
  classical
  -- 复数先按实部、再按虚部比较。
  let key : ℂ → ℝ ×ₗ ℝ := fun z => toLex (z.re, z.im)
  have hkey : Function.Injective key := fun z w h => by
    have h' : (z.re, z.im) = (w.re, w.im) := toLex.injective h
    simp only [Prod.mk.injEq] at h'
    exact Complex.ext h'.1 h'.2
  -- `p_z` 是 `z` 在 `ℚ` 上的极小多项式，`k_z` 是它的根中排在 `z` 前面的个数，即 `z` 的位置。
  let k : ℂ → ℕ := fun z =>
    (((minpoly ℚ z).aroots ℂ).toFinset.filter (fun w => key w < key z)).card
  -- 同一个有限集 `R` 中，排在前面的元素，位置也在前面。
  have hlt : ∀ (R : Finset ℂ) (a b : ℂ), a ∈ R → key a < key b →
      (R.filter (fun w => key w < key a)).card < (R.filter (fun w => key w < key b)).card := by
    intro R a b ha hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, Finset.mem_filter.2 ⟨ha, hab⟩, fun h => lt_irrefl _ (Finset.mem_filter.1 h).2⟩
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans hab⟩
  -- `z ↦ (p_z, k_z)` 是从代数数到可数集 `ℚ[x] × ℕ` 的单射。多项式写成它的系数 `toFinsupp`。
  refine Set.MapsTo.countable_of_injOn (f := fun z => ((minpoly ℚ z).toFinsupp, k z))
    (Set.mapsTo_univ _ _) ?_ Set.countable_univ
  intro z hz w hw hzw
  simp only [Prod.mk.injEq] at hzw
  have hp : minpoly ℚ z = minpoly ℚ w := Polynomial.toFinsupp_injective hzw.1
  have hz0 : minpoly ℚ z ≠ 0 := minpoly.ne_zero (IsAlgebraic.isIntegral hz)
  have hzR : z ∈ ((minpoly ℚ z).aroots ℂ).toFinset :=
    Multiset.mem_toFinset.2 (mem_aroots.2 ⟨hz0, minpoly.aeval ℚ z⟩)
  have hwR : w ∈ ((minpoly ℚ z).aroots ℂ).toFinset :=
    Multiset.mem_toFinset.2 (mem_aroots.2 ⟨hz0, hp ▸ minpoly.aeval ℚ w⟩)
  have hk : k z = k w := hzw.2
  simp only [k, ← hp] at hk
  rcases lt_trichotomy (key z) (key w) with h | h | h
  · exact absurd hk (hlt _ z w hzR h).ne
  · exact hkey h
  · exact absurd hk (hlt _ w z hwR h).ne'

/-- 定理 8.16 第 1 条：可数域 `K` 有可数的代数闭包。 -/
theorem exists_countable_algClosure (K : Type u) [Field K] (hK : Sec05.IsCountable K) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), IsAlgClosure K L ∧ Sec05.IsCountable L := by
  refine ⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [isCountable_iff_countable] at hK ⊢
  -- `K` 上的代数元组成的域，大小不超过 `max |K| ℵ₀ = ℵ₀`。
  rw [← Cardinal.mk_le_aleph0_iff]
  exact (Algebra.IsAlgebraic.cardinalMk_le_max K (AlgebraicClosure K)).trans
    (max_le (Cardinal.mk_le_aleph0_iff.2 hK) le_rfl)

-- Lean 的证明引用 Mathlib 的一般定理，不用三个可数的假设。
set_option linter.unusedVariables false in
/-- 定理 8.16 第 2 条：可数域 `K` 的任意两个可数的代数闭包 `L₁`、`L₂` 在 `K` 上同构。 -/
theorem algClosure_equiv_of_countable (K : Type u) [Field K] (hK : Sec05.IsCountable K)
    (L₁ : Type v) (L₂ : Type w) [Field L₁] [Field L₂] [Algebra K L₁] [Algebra K L₂]
    [IsAlgClosure K L₁] [IsAlgClosure K L₂]
    (h₁ : Sec05.IsCountable L₁) (h₂ : Sec05.IsCountable L₂) : Nonempty (L₁ ≃ₐ[K] L₂) :=
  ⟨IsAlgClosure.equiv K L₁ L₂⟩

/-- 定理 8.17（存在）：每个域 `K` 都有代数闭包。 -/
theorem exists_algClosure (K : Type u) [Field K] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), IsAlgClosure K L :=
  ⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance⟩

/-- 定理 8.17（唯一）：域 `K` 的任意两个代数闭包 `L₁`、`L₂` 在 `K` 上同构。 -/
theorem algClosure_equiv (K : Type u) [Field K] (L₁ : Type v) (L₂ : Type w) [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] [IsAlgClosure K L₁] [IsAlgClosure K L₂] :
    Nonempty (L₁ ≃ₐ[K] L₂) :=
  ⟨IsAlgClosure.equiv K L₁ L₂⟩

end AC.Ch08
