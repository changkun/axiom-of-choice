import AC.Ch26.Uniformization

/-!
# 第 26 章的 Lean 题（习题 26.9）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

习题 26.3 的 Lean 形式：`P ⊆ X × ℕ` 是 Borel 集时，在每条非空截线中取最小元，得到 `P` 的 Borel 一致化。
`ℕ` 带 Mathlib 的离散拓扑，最小元是 `sInf`。陈述对任意拓扑空间 `X` 成立，不必是波兰空间。
-/

namespace AC.Ch26.Exercises

universe u

open Set MeasureTheory

/-- 习题 26.9 的解答所用：`S_k = {x | (x, k) ∈ P}` 是 Borel 集，它是 `P` 在连续映射 `x ↦ (x, k)`
下的原像。 -/
theorem measurableSet_slice_mem {X : Type u} [TopologicalSpace X] {P : Set (X × ℕ)}
    (hP : MeasurableSet[borel (X × ℕ)] P) (k : ℕ) :
    MeasurableSet[borel X] {x | (x, k) ∈ P} :=
  (Continuous.prodMk_left k).borel_measurable hP

/-- 习题 26.9 的解答所用：对投影中的 `x`，`min P_x = k` 当且仅当 `k ∈ P_x`，并且没有 `j < k` 属于 `P_x`。 -/
theorem sInf_slice_eq_iff {X : Type u} {P : Set (X × ℕ)} {x : X} (hx : x ∈ proj P) (k : ℕ) :
    sInf (slice P x) = k ↔ k ∈ slice P x ∧ ∀ j < k, j ∉ slice P x := by
  constructor
  · rintro rfl
    exact ⟨Nat.sInf_mem hx, fun j hj => Nat.notMem_of_lt_sInf hj⟩
  · rintro ⟨hk, hlt⟩
    refine le_antisymm (Nat.sInf_le hk) ?_
    by_contra hcon
    exact hlt _ (not_le.1 hcon) (Nat.sInf_mem hx)

/-- 习题 26.9（习题 26.3 的 Lean 形式）：`P ⊆ X × ℕ` 是 Borel 集，在投影上令 `f(x) = min P_x`，则 `f`
是 `P` 的 Borel 一致化；特别地，投影是 Borel 集。 -/
theorem isBorelUniformization_sInf {X : Type u} [TopologicalSpace X] {P : Set (X × ℕ)}
    (hP : MeasurableSet[borel (X × ℕ)] P) :
    IsBorelUniformization P (graphOn (proj P) fun x => sInf (slice P x)) := by
  have hD : MeasurableSet[borel X] (proj P) := by
    have : proj P = ⋃ k : ℕ, {x | (x, k) ∈ P} := by
      ext x
      simp only [proj, slice, mem_iUnion, mem_ofPred_eq]
      rfl
    rw [this]
    exact MeasurableSet.iUnion fun k => measurableSet_slice_mem hP k
  refine ⟨isUniformization_graphOn fun x hx => Nat.sInf_mem hx, hD, fun U _ => ?_⟩
  have : preimg (graphOn (proj P) fun x => sInf (slice P x)) U =
      ⋃ k ∈ U, ({x | (x, k) ∈ P} ∩ ⋂ j ∈ Iio k, {x | (x, j) ∈ P}ᶜ) := by
    rw [preimg_graphOn]
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_iUnion, mem_iInter, mem_Iio, mem_compl_iff,
      mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨hx, hU⟩
      exact ⟨_, hU, ((sInf_slice_eq_iff hx _).1 rfl)⟩
    · rintro ⟨k, hkU, hk, hlt⟩
      have hx : x ∈ proj P := ⟨k, hk⟩
      refine ⟨hx, ?_⟩
      rw [(sInf_slice_eq_iff hx k).2 ⟨hk, hlt⟩]
      exact hkU
  rw [this]
  exact MeasurableSet.biUnion (to_countable _) fun k _ => (measurableSet_slice_mem hP k).inter
    (MeasurableSet.biInter (to_countable _) fun j _ => (measurableSet_slice_mem hP j).compl)

end AC.Ch26.Exercises
