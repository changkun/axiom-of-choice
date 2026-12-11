import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Lattice
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.MetricSpace.Isometry

/-!
# 群作用与分解等价（定义 11.1、11.3，命题 11.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

群 `G` 在 `X` 上的作用是 Mathlib 的 `MulAction G X`，`g • x` 即正文的 `gx`，`g • A` 即 `gA`。
* 定义 11.1：轨道是 Mathlib 的 `MulAction.orbit G x`，自由作用是 `IsFreeAction`。
* 定义 11.2：`P` 的等距变换群是 Mathlib 的 `P ≃ᵢ P`。它在 `P` 上的作用 `isometryAction`
  是本章的局部实例，`e • x = e x`。
* 定义 11.3：分解等价 `Equidecomposable`，悖论分解 `IsParadoxicalDecomp` 与
  `HasParadoxicalDecomp`，按正文逐条写出。
* 命题 11.1 的四条按正文证明。
-/

namespace AC.Ch11

open Set Pointwise Function

universe u v w

/-- 定义 11.2：等距变换群 `P ≃ᵢ P` 作用在 `P` 上，`e • x = e x`。 -/
scoped instance isometryAction (P : Type u) [PseudoEMetricSpace P] : MulAction (P ≃ᵢ P) P where
  smul e x := e x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- 定义 11.2：等距变换 `e` 的作用就是取值 `e x`。 -/
theorem isometry_smul_def {P : Type u} [PseudoEMetricSpace P] (e : P ≃ᵢ P) (x : P) :
    e • x = e x := rfl

/-- 定义 11.2：等距变换 `e` 作用于集合 `A`，得到像 `e '' A`。 -/
theorem isometry_smul_set {P : Type u} [PseudoEMetricSpace P] (e : P ≃ᵢ P) (A : Set P) :
    e • A = e '' A := rfl

/-- 定义 11.1：作用是自由作用，即 `g • x = x` 只在 `g` 是单位元时成立。 -/
def IsFreeAction (G : Type u) (X : Type v) [Group G] [MulAction G X] : Prop :=
  ∀ (g : G) (x : X), g • x = x → g = 1

section Defs

variable (G : Type u) {X : Type v} [Group G] [MulAction G X]

/-- 定义 11.3：`A` 与 `B` 分解等价（`A ∼_G B`）。有自然数 `k`、两两不相交的块 `P 0, …, P (k-1)`
和群元素 `g 0, …, g (k-1)`，块的并集是 `A`，`g i • P i` 两两不相交并且并集是 `B`。 -/
def Equidecomposable (A B : Set X) : Prop :=
  ∃ (k : ℕ) (P : Fin k → Set X) (g : Fin k → G),
    Pairwise (Disjoint on P) ∧ (⋃ i, P i) = A ∧
      Pairwise (Disjoint on fun i => g i • P i) ∧ (⋃ i, g i • P i) = B

/-- 定义 11.3：`A`、`A'` 是非空集合 `E` 的一个 `G`-悖论分解：它们是 `E` 的不相交的子集，
并且 `A ∼_G E`、`A' ∼_G E`。 -/
def IsParadoxicalDecomp (E A A' : Set X) : Prop :=
  E.Nonempty ∧ A ⊆ E ∧ A' ⊆ E ∧ Disjoint A A' ∧ Equidecomposable G A E ∧ Equidecomposable G A' E

/-- 定义 11.3：非空集合 `E` 有 `G`-悖论分解。 -/
def HasParadoxicalDecomp (E : Set X) : Prop := ∃ A A' : Set X, IsParadoxicalDecomp G E A A'

end Defs

section Equidecomposable

variable {G : Type u} {X : Type v} [Group G] [MulAction G X] {A B C A' B' : Set X}

/-- 定义 11.3 的写法所用：块和群元素以任意有限集 `ι` 为指标时，同样得到 `A ∼_G B`。 -/
theorem equidecomposable_of_finite {ι : Type w} [Finite ι] (P : ι → Set X) (g : ι → G)
    (h1 : Pairwise (Disjoint on P)) (h2 : (⋃ i, P i) = A)
    (h3 : Pairwise (Disjoint on fun i => g i • P i)) (h4 : (⋃ i, g i • P i) = B) :
    Equidecomposable G A B := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨k, P ∘ e.symm, g ∘ e.symm, fun i j hij => h1 (e.symm.injective.ne hij), ?_,
    fun i j hij => h3 (e.symm.injective.ne hij), ?_⟩
  · rw [← h2]
    exact e.symm.surjective.iUnion_comp P
  · rw [← h4]
    exact e.symm.surjective.iUnion_comp (fun i => g i • P i)

/-- 命题 11.1 的证明开头：设 `A ∼_G B` 用块 `P i` 和群元素 `g i`。对 `A₀ ⊆ A`，用块 `A₀ ∩ P i`
得到 `A₀ ∼_G f[A₀]`，这里 `f[A₀]` 是 `⋃ i, g i • (A₀ ∩ P i)`。 -/
theorem equidecomposable_restrict {k : ℕ} {P : Fin k → Set X} {g : Fin k → G}
    (h2 : (⋃ i, P i) = A) (h3 : Pairwise (Disjoint on fun i => g i • P i))
    (h1 : Pairwise (Disjoint on P)) {A₀ : Set X} (hA₀ : A₀ ⊆ A) :
    Equidecomposable G A₀ (⋃ i, g i • (A₀ ∩ P i)) := by
  refine equidecomposable_of_finite (fun i => A₀ ∩ P i) g ?_ ?_ ?_ rfl
  · intro i j hij
    exact (h1 hij).mono inter_subset_right inter_subset_right
  · rw [← inter_iUnion, h2, inter_eq_left.2 hA₀]
  · intro i j hij
    exact (h3 hij).mono (smul_set_mono inter_subset_right) (smul_set_mono inter_subset_right)

/-- 命题 11.1 第 1 条（自反性）：用一块 `A` 和单位元，`A ∼_G A`。 -/
theorem Equidecomposable.refl (A : Set X) : Equidecomposable G A A :=
  ⟨1, fun _ => A, fun _ => 1, fun i j hij => absurd (Subsingleton.elim i j) hij,
    iUnion_const A, fun i j hij => absurd (Subsingleton.elim i j) hij,
    by simp only [one_smul]; exact iUnion_const A⟩

/-- 命题 11.1 第 1 条（对称性）：把块换成 `g i • P i`，群元素换成 `(g i)⁻¹`。 -/
theorem Equidecomposable.symm (h : Equidecomposable G A B) : Equidecomposable G B A := by
  obtain ⟨k, P, g, h1, h2, h3, h4⟩ := h
  refine ⟨k, fun i => g i • P i, fun i => (g i)⁻¹, h3, h4, ?_, ?_⟩
  · simpa only [inv_smul_smul] using h1
  · simpa only [inv_smul_smul] using h2

/-- 命题 11.1 第 1 条（传递性）：设 `A ∼_G B` 用块 `P i`、群元素 `g i`，`B ∼_G C` 用块 `Q j`、
群元素 `h j`。块 `{a ∈ P i | g i • a ∈ Q j}` 和群元素 `h j * g i` 给出 `A ∼_G C`。 -/
theorem Equidecomposable.trans (hAB : Equidecomposable G A B) (hBC : Equidecomposable G B C) :
    Equidecomposable G A C := by
  obtain ⟨k, P, g, h1, h2, h3, h4⟩ := hAB
  obtain ⟨l, Q, h, h1', h2', h3', h4'⟩ := hBC
  -- 块 `R (i, j) = P i ∩ (g i)⁻¹ • Q j`，它在 `h j * g i` 下的像是 `h j • (g i • P i ∩ Q j)`。
  have himage : ∀ p : Fin k × Fin l, (h p.2 * g p.1) • (P p.1 ∩ (g p.1)⁻¹ • Q p.2) =
      h p.2 • (g p.1 • P p.1 ∩ Q p.2) := by
    intro p
    rw [mul_smul, smul_set_inter, smul_inv_smul]
  refine equidecomposable_of_finite (fun p : Fin k × Fin l => P p.1 ∩ (g p.1)⁻¹ • Q p.2)
    (fun p => h p.2 * g p.1) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    by_cases hi : i = i'
    · subst hi
      have hj : j ≠ j' := fun hj => hne (by rw [hj])
      exact (disjoint_smul_set.2 (h1' hj)).mono inter_subset_right inter_subset_right
    · exact (h1 hi).mono inter_subset_left inter_subset_left
  · -- 每个 `a ∈ P i` 都有 `g i • a ∈ B`，所以落在某个 `Q j` 中。
    ext a
    simp only [mem_iUnion, mem_inter_iff, Prod.exists]
    constructor
    · rintro ⟨i, j, ha, -⟩
      exact h2 ▸ mem_iUnion.2 ⟨i, ha⟩
    · intro ha
      obtain ⟨i, hi⟩ := mem_iUnion.1 (h2.symm ▸ ha : a ∈ ⋃ i, P i)
      have hB : g i • a ∈ B := h4 ▸ mem_iUnion.2 ⟨i, smul_mem_smul_set hi⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (h2'.symm ▸ hB : g i • a ∈ ⋃ j, Q j)
      exact ⟨i, j, hi, mem_smul_set_iff_inv_smul_mem.2 (by rwa [inv_inv])⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    change Disjoint ((h j * g i) • (P i ∩ (g i)⁻¹ • Q j)) ((h j' * g i') • (P i' ∩ (g i')⁻¹ • Q j'))
    rw [himage (i, j), himage (i', j')]
    by_cases hj : j = j'
    · subst hj
      have hi : i ≠ i' := fun hi => hne (by rw [hi])
      exact disjoint_smul_set.2 ((h3 hi).mono inter_subset_left inter_subset_left)
    · exact (h3' hj).mono (smul_set_mono inter_subset_right) (smul_set_mono inter_subset_right)
  · -- 像的并集：对每个 `j`，`⋃ i, g i • P i ∩ Q j = B ∩ Q j = Q j`。
    rw [← h4']
    ext c
    simp only [mem_iUnion, Prod.exists]
    constructor
    · rintro ⟨i, j, hc⟩
      rw [himage (i, j)] at hc
      exact ⟨j, smul_set_mono inter_subset_right hc⟩
    · rintro ⟨j, hc⟩
      obtain ⟨q, hq, rfl⟩ := mem_smul_set.1 hc
      have hqB : q ∈ B := h2' ▸ mem_iUnion.2 ⟨j, hq⟩
      rw [← h4] at hqB
      obtain ⟨i, hi⟩ := mem_iUnion.1 hqB
      refine ⟨i, j, ?_⟩
      rw [himage (i, j)]
      exact smul_mem_smul_set ⟨hi, hq⟩

/-- 命题 11.1 第 1 条：`∼_G` 是 `X` 的子集之间的等价关系。 -/
theorem equidecomposable_equivalence : Equivalence (Equidecomposable G (X := X)) :=
  ⟨Equidecomposable.refl, Equidecomposable.symm, Equidecomposable.trans⟩

/-- 命题 11.1 第 2 条：`A ∼_G B`，`A' ∼_G B'`，`A` 与 `A'` 不相交，`B` 与 `B'` 不相交，
则 `A ∪ A' ∼_G B ∪ B'`。把两组块和群元素合在一起。 -/
theorem Equidecomposable.union (h : Equidecomposable G A B) (h' : Equidecomposable G A' B')
    (hA : Disjoint A A') (hB : Disjoint B B') : Equidecomposable G (A ∪ A') (B ∪ B') := by
  obtain ⟨k, P, g, h1, h2, h3, h4⟩ := h
  obtain ⟨l, Q, f, h1', h2', h3', h4'⟩ := h'
  have hP : ∀ i, P i ⊆ A := fun i => h2 ▸ subset_iUnion P i
  have hQ : ∀ j, Q j ⊆ A' := fun j => h2' ▸ subset_iUnion Q j
  have hgP : ∀ i, g i • P i ⊆ B := fun i => h4 ▸ subset_iUnion (fun i => g i • P i) i
  have hfQ : ∀ j, f j • Q j ⊆ B' := fun j => h4' ▸ subset_iUnion (fun j => f j • Q j) j
  refine equidecomposable_of_finite (Sum.elim P Q) (Sum.elim g f) ?_ ?_ ?_ ?_
  · rintro (i | j) (i' | j') hne
    · exact h1 (fun h => hne (by rw [h]))
    · exact hA.mono (hP i) (hQ j')
    · exact hA.symm.mono (hQ j) (hP i')
    · exact h1' (fun h => hne (by rw [h]))
  · rw [iUnion_sum, ← h2, ← h2']
    rfl
  · rintro (i | j) (i' | j') hne
    · exact h3 (fun h => hne (by rw [h]))
    · exact hB.mono (hgP i) (hfQ j')
    · exact hB.symm.mono (hfQ j) (hgP i')
    · exact h3' (fun h => hne (by rw [h]))
  · rw [iUnion_sum, ← h4, ← h4']
    rfl

/-- 命题 11.1 第 3 条：`A ∼_G B`，并且 `A` 有 `G`-悖论分解，则 `B` 也有。 -/
theorem HasParadoxicalDecomp.of_equidecomposable (h : Equidecomposable G A B)
    (hA : HasParadoxicalDecomp G A) : HasParadoxicalDecomp G B := by
  obtain ⟨A₁, A₂, hne, hA₁, hA₂, hdisj, hA₁A, hA₂A⟩ := hA
  obtain ⟨k, P, g, h1, h2, h3, h4⟩ := h
  have hAB : Equidecomposable G A B := ⟨k, P, g, h1, h2, h3, h4⟩
  -- `f[A₀] = ⋃ i, g i • (A₀ ∩ P i)`，`f` 在块 `P i` 上是 `g i`。
  set f : Set X → Set X := fun A₀ => ⋃ i, g i • (A₀ ∩ P i) with hf
  have hfsub : ∀ A₀, f A₀ ⊆ B := fun A₀ => by
    rw [← h4]
    exact iUnion_mono fun i => smul_set_mono inter_subset_right
  have hfdisj : ∀ A₀ A₀', Disjoint A₀ A₀' → Disjoint (f A₀) (f A₀') := by
    intro A₀ A₀' hd
    refine disjoint_iUnion_left.2 fun i => disjoint_iUnion_right.2 fun j => ?_
    by_cases hij : i = j
    · subst hij
      exact disjoint_smul_set.2 (hd.mono inter_subset_left inter_subset_left)
    · exact (h3 hij).mono (smul_set_mono inter_subset_right) (smul_set_mono inter_subset_right)
  refine ⟨f A₁, f A₂, ?_, hfsub A₁, hfsub A₂, hfdisj A₁ A₂ hdisj, ?_, ?_⟩
  · -- `B` 非空：`A` 的一点 `a` 属于某个 `P i`，`g i • a ∈ B`。
    obtain ⟨a, ha⟩ := hne
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h2.symm ▸ ha : a ∈ ⋃ i, P i)
    exact ⟨g i • a, h4 ▸ mem_iUnion.2 ⟨i, smul_mem_smul_set hi⟩⟩
  · -- `f[A₁] ∼ A₁ ∼ A ∼ B`。
    exact ((equidecomposable_restrict h2 h3 h1 hA₁).symm.trans hA₁A).trans hAB
  · exact ((equidecomposable_restrict h2 h3 h1 hA₂).symm.trans hA₂A).trans hAB

/-- 命题 11.1 第 4 条：`H` 是 `G` 的子群，`A ∼_H B`，则 `A ∼_G B`。`H` 中的元素也是 `G` 中的元素。 -/
theorem Equidecomposable.of_subgroup {H : Subgroup G} (h : Equidecomposable H A B) :
    Equidecomposable G A B := by
  obtain ⟨k, P, g, h1, h2, h3, h4⟩ := h
  exact ⟨k, P, fun i => (g i : G), h1, h2, h3, h4⟩

end Equidecomposable

end AC.Ch11
