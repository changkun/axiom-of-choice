import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.NullMeasurable
import AC.Ch11.FreeGroup

/-!
# 可均群（定义 11.4，定理 11.7，推论 11.2，定理 11.8）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 定义 11.4：`IsAmenable G`，不变平均是函数 `μ : Set G → ℝ`，三条按正文写出。
* 定理 11.7 和推论 11.2 按正文证明。
* 定理 11.8 只写出陈述 `BanachMeasureTheorem`。`ℝⁿ` 是 `EuclideanSpace ℝ (Fin n)`，
  Lebesgue 测度是 Mathlib 的 `volume`，Lebesgue 可测集是对它零可测的集合 `NullMeasurableSet`。
-/

namespace AC.Ch11

open Set Pointwise Function MeasureTheory

universe u v

/-- 定义 11.4：群 `G` 是可均群，即有不变平均 `μ : 𝒫(G) → [0, 1]`：`μ(G) = 1`，
不相交时 `μ(S ∪ S') = μ(S) + μ(S')`，并且 `μ(g • S) = μ(S)`。 -/
def IsAmenable (G : Type u) [Group G] : Prop :=
  ∃ μ : Set G → ℝ, (∀ S, 0 ≤ μ S ∧ μ S ≤ 1) ∧ μ univ = 1 ∧
    (∀ S S', Disjoint S S' → μ (S ∪ S') = μ S + μ S') ∧ ∀ (g : G) (S : Set G), μ (g • S) = μ S

/-- 定理 11.7 的证明所用：有限可加的 `ν` 在两两不相交的有限多个集合之并上取值为各值之和。 -/
theorem sum_of_additive {X : Type v} {ν : Set X → ℝ}
    (hadd : ∀ Y Y', Disjoint Y Y' → ν (Y ∪ Y') = ν Y + ν Y') {k : ℕ} {P : Fin k → Set X}
    (hP : Pairwise (Disjoint on P)) : ν (⋃ i, P i) = ∑ i, ν (P i) := by
  have hempty : ν ∅ = 0 := by
    have := hadd ∅ ∅ (disjoint_empty _)
    rw [union_empty] at this
    linarith
  have key : ∀ s : Finset (Fin k), ν (⋃ i ∈ s, P i) = ∑ i ∈ s, ν (P i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hempty
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, hadd _ _ ?_, ih, Finset.sum_insert ha]
      exact disjoint_iUnion₂_right.2 fun i hi => hP (fun h => ha (h ▸ hi))
  simpa using key Finset.univ

/-- 定理 11.7：可均群 `G` 作用在非空集合 `X` 上，则 `X` 没有 `G`-悖论分解。
取定 `x₀`，`ν(Y) = μ({g | g • x₀ ∈ Y})` 有限可加、不变，`ν(X) = 1`，悖论分解给出 `ν(X) ≥ 2`。 -/
theorem not_hasParadoxicalDecomp_of_isAmenable {G : Type u} {X : Type v} [Group G]
    [MulAction G X] [Nonempty X] (hG : IsAmenable G) :
    ¬ HasParadoxicalDecomp G (univ : Set X) := by
  obtain ⟨μ, hμ01, hμuniv, hμadd, hμinv⟩ := hG
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let ν : Set X → ℝ := fun Y => μ {g | g • x₀ ∈ Y}
  have hνadd : ∀ Y Y', Disjoint Y Y' → ν (Y ∪ Y') = ν Y + ν Y' := by
    intro Y Y' hYY'
    exact hμadd _ _ (Set.disjoint_left.2 fun g hY hY' => Set.disjoint_left.1 hYY' hY hY')
  -- `{g | g • x₀ ∈ h • Y} = h • {g | g • x₀ ∈ Y}`。
  have hνinv : ∀ (h : G) (Y : Set X), ν (h • Y) = ν Y := by
    intro h Y
    have hset : {g : G | g • x₀ ∈ h • Y} = h • {g : G | g • x₀ ∈ Y} := by
      ext g
      rw [mem_ofPred_eq, mem_smul_set_iff_inv_smul_mem, mem_smul_set_iff_inv_smul_mem,
        mem_ofPred_eq, smul_eq_mul, mul_smul]
    change μ {g : G | g • x₀ ∈ h • Y} = μ {g : G | g • x₀ ∈ Y}
    rw [hset, hμinv]
  have hνuniv : ν univ = 1 := by
    change μ {g : G | g • x₀ ∈ univ} = 1
    simpa using hμuniv
  have hν0 : ∀ Y, 0 ≤ ν Y := fun Y => (hμ01 _).1
  -- `A ∼ X` 推出 `ν(A) = Σ ν(Aᵢ) = Σ ν(gᵢAᵢ) = ν(X) = 1`。
  have key : ∀ A, Equidecomposable G A (univ : Set X) → ν A = 1 := by
    rintro A ⟨k, P, g, h1, h2, h3, h4⟩
    rw [← h2, sum_of_additive hνadd h1, ← hνuniv, ← h4, sum_of_additive hνadd h3]
    simp only [hνinv]
  rintro ⟨A, A', -, -, -, hdisj, hA, hA'⟩
  have h2 : ν (A ∪ A') = 2 := by
    rw [hνadd _ _ hdisj, key A hA, key A' hA']
    norm_num
  have hle : ν (A ∪ A') ≤ ν univ := by
    have := hνadd (A ∪ A') (A ∪ A')ᶜ disjoint_compl_right
    rw [union_compl_self] at this
    linarith [hν0 (A ∪ A')ᶜ]
  linarith

/-- 推论 11.2：`F₂` 不是可均群。`F₂` 通过左乘作用在自身上，由定理 11.1 有悖论分解，
与定理 11.7 矛盾。 -/
theorem not_isAmenable_F₂ : ¬ IsAmenable F₂ := fun h =>
  not_hasParadoxicalDecomp_of_isAmenable (X := F₂) h ⟨_, _, freeGroup_paradoxical⟩

/-- 定理 11.8（Banach 的测度）：`n = 1` 或 `n = 2` 时，有函数 `μ`，对 `ℝⁿ` 的每个有界子集给出
非负实数，在不相交的有界集合上可加，在等距变换下不变，在有界的 Lebesgue 可测集上等于
Lebesgue 测度。 -/
def BanachMeasureTheorem : Prop :=
  ∀ n : ℕ, (n = 1 ∨ n = 2) → ∃ μ : Set (EuclideanSpace ℝ (Fin n)) → ℝ,
    (∀ A, Bornology.IsBounded A → 0 ≤ μ A) ∧
    (∀ A A', Bornology.IsBounded A → Bornology.IsBounded A' → Disjoint A A' →
      μ (A ∪ A') = μ A + μ A') ∧
    (∀ (g : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) A, Bornology.IsBounded A →
      μ (g '' A) = μ A) ∧
    (∀ A, Bornology.IsBounded A → NullMeasurableSet A volume → μ A = (volume A).toReal)

end AC.Ch11
