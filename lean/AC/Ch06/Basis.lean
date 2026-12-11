import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import AC.Defs

/-!
# 每个向量空间有基（定理 6.8）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

基写成正文的样子：`V` 的一个子集 `s`，它线性无关（`LinearIndepOn K id s`），
并且张成 `V`（`Submodule.span K s = ⊤`）。

* `exists_basis` 引用 Mathlib 的 `exists_linearIndependent`。
* `basis_of_tukey` 按正文的证明：对线性无关子集组成的集合族用 Tukey 引理（定理 6.7），
  极大成员张成 `V`。
* 反方向（Blass 1984）只写陈述 `BasisImpliesChoice`。
-/

namespace AC.Ch06

universe u v

/-- 定理 6.8：域 `K` 上的向量空间 `V` 有基，即线性无关并且张成 `V` 的子集 `s`。 -/
theorem exists_basis (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] :
    ∃ s : Set V, LinearIndepOn K id s ∧ Submodule.span K s = ⊤ := by
  obtain ⟨s, -, hspan, hli⟩ := exists_linearIndependent K (Set.univ : Set V)
  exact ⟨s, hli, by rw [hspan, Submodule.span_univ]⟩

/-- 定理 6.8（正文的证明）：设 Tukey 引理成立，则域 `K` 上的每个向量空间 `V` 有基。 -/
theorem basis_of_tukey : TukeyLemma.{v} →
    ∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V],
      ∃ s : Set V, LinearIndepOn K id s ∧ Submodule.span K s = ⊤ := by
  intro hT K V _ _ _
  -- `F` 是 `V` 的全体线性无关子集构成的集合。
  let F : Set (Set V) := {s | LinearIndepOn K id s}
  -- 线性无关只涉及有限多个向量，所以 `F` 具有有限特征。
  have hFC : FiniteCharacter F := by
    intro s
    constructor
    · intro hs t hts
      exact hs.mono hts
    · intro h
      refine linearIndepOn_of_finite s fun t hts htfin => ?_
      have ht := h htfin.toFinset (by rw [Set.Finite.coe_toFinset]; exact hts)
      rwa [Set.Finite.coe_toFinset] at ht
  -- 空集线性无关，所以 `F` 非空。由 Tukey 引理，`F` 有极大成员 `B`。
  have hFne : F.Nonempty := ⟨∅, linearIndepOn_empty K id⟩
  obtain ⟨B, hB, hmax⟩ := hT F hFne hFC
  refine ⟨B, hB, ?_⟩
  -- `B` 张成 `V`：若 `v` 不是 `B` 中向量的线性组合，`B ∪ {v}` 仍线性无关，与 `B` 极大矛盾。
  rw [Submodule.eq_top_iff']
  intro v
  by_contra hv
  have hins : insert v B ∈ F := LinearIndepOn.id_insert hB hv
  have heq : insert v B = B := hmax _ hins (Set.subset_insert v B)
  exact hv (Submodule.subset_span (heq ▸ Set.mem_insert v B))

/-- 定理 6.8 反方向（Blass 1984）的陈述：若每个域上的每个向量空间都有基，则选择公理成立。 -/
def BasisImpliesChoice : Prop :=
  (∀ (K V : Type u) [Field K] [AddCommGroup V] [Module K V],
      ∃ s : Set V, LinearIndepOn K id s ∧ Submodule.span K s = ⊤) →
    AxiomOfChoice.{u}

end AC.Ch06
