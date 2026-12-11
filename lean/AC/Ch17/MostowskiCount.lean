import AC.Ch17.Mostowski
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Set.Finite.Lattice

/-!
# 以 `E` 为支撑的 `A` 的子集的个数（引理 17.5 第 3 条）

`E = {e₁ < ⋯ < eₙ}` 把 `ℚ` 分成 `2n + 1` 块：`n + 1` 段和 `n` 个点。`segIdx E p` 是 `p` 所在的块的
编号：`2k` 是左边恰有 `k` 个 `E` 的点的那一段，`2k + 1` 是第 `k + 1` 个点。同一块中的两个原子编号相同
（`segIdx_eq_iff`），每个编号都有原子（`segIdx_surjective`，这里用到 `ℚ` 的稠密性）。以 `E` 为支撑的
`A` 的子集恰好是若干块的并（引理 17.5 第 3 条），所以它们与块的集合一一对应，共 `2^{2n+1}` 个。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里
Lean 没有检查选择公理的使用。
-/

namespace AC.Ch17

open Obj

section Count

variable (E : Finset ℚ)

/-- 引理 17.5 第 3 条的证明：`E` 中小于 `p` 的点的个数。 -/
def below (p : ℚ) : ℕ := (E.filter (· < p)).card

/-- 引理 17.5 第 3 条的证明：`p ≤ q` 时，`E` 中小于 `p` 的点都小于 `q`。 -/
theorem filter_lt_mono {p q : ℚ} (h : p ≤ q) : E.filter (· < p) ⊆ E.filter (· < q) := fun e he => by
  rw [Finset.mem_filter] at he ⊢
  exact ⟨he.1, lt_of_lt_of_le he.2 h⟩

/-- 引理 17.5 第 3 条的证明：`p ∈ E`、`p < q` 时，`below p < below q`。 -/
theorem below_lt_below {p q : ℚ} (hp : p ∈ E) (h : p < q) : below E p < below E q := by
  refine Finset.card_lt_card ⟨filter_lt_mono E h.le, fun hsub => ?_⟩
  have := hsub (Finset.mem_filter.2 ⟨hp, h⟩)
  exact lt_irrefl p (Finset.mem_filter.1 this).2

/-- 引理 17.5 第 3 条的证明：`p ∈ E` 时，`below p < n`。 -/
theorem below_lt_card {p : ℚ} (hp : p ∈ E) : below E p < E.card :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨p, hp, lt_irrefl p⟩)

/-- 引理 17.5 第 3 条的证明：`p` 所在的块的编号。 -/
def segIdx (p : ℚ) : ℕ := 2 * below E p + if p ∈ E then 1 else 0

/-- 引理 17.5 第 3 条的证明：编号小于 `2n + 1`。 -/
theorem segIdx_lt (p : ℚ) : segIdx E p < 2 * E.card + 1 := by
  unfold segIdx
  split_ifs with h
  · have := below_lt_card E h; omega
  · have : below E p ≤ E.card := Finset.card_filter_le _ _
    omega

/-- 引理 17.5 第 3 条的证明：两个原子的编号相同，当且仅当它们相等或在同一段中。 -/
theorem segIdx_eq_iff {p q : ℚ} : segIdx E p = segIdx E q ↔ p = q ∨ SameSegment (↑E : Set ℚ) p q := by
  constructor
  · intro h
    unfold segIdx at h
    by_cases hp : p ∈ E <;> by_cases hq : q ∈ E <;> simp only [hp, hq, ↓reduceIte] at h
    · left
      have hb : below E p = below E q := by omega
      rcases lt_trichotomy p q with hpq | rfl | hpq
      · exact absurd hb (below_lt_below E hp hpq).ne
      · rfl
      · exact absurd hb.symm (below_lt_below E hq hpq).ne
    · omega
    · omega
    · right
      have hb : below E p = below E q := by omega
      have key : ∀ {p q : ℚ}, p ≤ q → below E p = below E q → ∀ e ∈ E, e < q → e < p := by
        intro p q hpq hb e he heq
        have := Finset.eq_of_subset_of_card_le (filter_lt_mono E hpq) hb.symm.le
        have he' : e ∈ E.filter (· < q) := Finset.mem_filter.2 ⟨he, heq⟩
        rw [← this] at he'
        exact (Finset.mem_filter.1 he').2
      refine ⟨by simpa using hp, by simpa using hq, fun e he => ?_⟩
      rw [Finset.mem_coe] at he
      rcases le_total p q with hpq | hpq
      · exact ⟨fun h => lt_of_lt_of_le h hpq, key hpq hb e he⟩
      · exact ⟨key hpq hb.symm e he, fun h => lt_of_lt_of_le h hpq⟩
  · rintro (rfl | ⟨hp, hq, h⟩)
    · rfl
    · rw [Finset.mem_coe] at hp hq
      unfold segIdx below
      rw [Finset.filter_congr fun e he => h e (Finset.mem_coe.2 he)]
      simp [hp, hq]

/-- 引理 17.5 第 3 条的证明：对每个 `k < n`，`E` 中有恰好在 `k` 个点之后的点。 -/
theorem exists_mem_below {k : ℕ} (hk : k < E.card) : ∃ p ∈ E, below E p = k := by
  classical
  have hinj : Set.InjOn (below E) ↑E := fun p hp q hq h => by
    rcases lt_trichotomy p q with hpq | rfl | hpq
    · exact absurd h (below_lt_below E hp hpq).ne
    · rfl
    · exact absurd h.symm (below_lt_below E hq hpq).ne
  have himg : E.image (below E) = Finset.range E.card := by
    refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_range.2 (below_lt_card E hp)
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have : k ∈ E.image (below E) := himg ▸ Finset.mem_range.2 hk
  exact Finset.mem_image.1 this

/-- 引理 17.5 第 3 条的证明：对每个 `k ≤ n`，有不在 `E` 中、恰好在 `k` 个点之后的原子，即每一段都
非空。 -/
theorem exists_not_mem_below {k : ℕ} (hk : k ≤ E.card) : ∃ q ∉ E, below E q = k := by
  classical
  rcases hk.lt_or_eq with hk | rfl
  · -- 取第 `k + 1` 个点 `p`，`q` 是 `p` 与它前一个点（或 `p - 1`）的中点。
    obtain ⟨p, hp, rfl⟩ := exists_mem_below E hk
    set L : Finset ℚ := insert (p - 1) (E.filter (· < p))
    set l := L.max' (Finset.insert_nonempty _ _)
    have hl : l < p := by
      rw [Finset.max'_lt_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · linarith
      · exact (Finset.mem_filter.1 hy).2
    have hle : ∀ e ∈ E, e < p → e ≤ l := fun e he hep =>
      Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨he, hep⟩))
    refine ⟨(l + p) / 2, fun hq => ?_, ?_⟩
    · have := hle _ hq (by linarith)
      linarith
    · unfold below
      congr 1
      ext e
      simp only [Finset.mem_filter]
      refine and_congr_right fun he => ⟨fun h => by linarith, fun h => ?_⟩
      have := hle e he h
      linarith
  · -- `k = n`：取比 `E` 的每个点都大的原子。
    obtain ⟨b, hb⟩ := E.bddAbove
    refine ⟨b + 1, fun h => ?_, ?_⟩
    · have := hb h; linarith
    · unfold below
      congr 1
      exact Finset.filter_true_of_mem fun e he => lt_of_le_of_lt (hb he) (by linarith)

/-- 引理 17.5 第 3 条的证明：每个编号都有原子。 -/
theorem segIdx_surjective :
    Function.Surjective fun p => (⟨segIdx E p, segIdx_lt E p⟩ : Fin (2 * E.card + 1)) := by
  rintro ⟨k, hk⟩
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · obtain ⟨q, hq, hb⟩ := exists_not_mem_below E (k := j) (by omega)
    exact ⟨q, Fin.ext (by simp [segIdx, hq, hb])⟩
  · obtain ⟨p, hp, hb⟩ := exists_mem_below E (k := j) (by omega)
    exact ⟨p, Fin.ext (by simp [segIdx, hp, hb])⟩

end Count

/-- 引理 17.5 第 3 条（个数）：`E` 有 `n` 个元素时，以 `E` 为支撑的 `A` 的子集共 `2^{2n+1}` 个。 -/
theorem mostowski_support_card (E : Finset ℚ) :
    Nat.card {S : Obj ℚ // IsSet S ∧ Subset S atoms ∧ IsSupport orderGroup (↑E : Set ℚ) S} =
      2 ^ (2 * E.card + 1) := by
  classical
  let idx : ℚ → Fin (2 * E.card + 1) := fun p => ⟨segIdx E p, segIdx_lt E p⟩
  have hidx : ∀ p q, idx p = idx q ↔ p = q ∨ SameSegment (↑E : Set ℚ) p q := fun p q => by
    rw [Fin.ext_iff]; exact segIdx_eq_iff E
  have hsurj : Function.Surjective idx := segIdx_surjective E
  have hE : (↑E : Set ℚ).Finite := E.finite_toSet
  let e : {S : Obj ℚ // IsSet S ∧ Subset S atoms ∧ IsSupport orderGroup (↑E : Set ℚ) S} ≃
      Set (Fin (2 * E.card + 1)) :=
    { toFun := fun S => idx '' {a | atom a ∈ S.1}
      invFun := fun J => ⟨ofAtoms (idx ⁻¹' J), isSet_ofAtoms _, ofAtoms_subset_atoms _,
        (mostowski_support_iff hE (isSet_ofAtoms _) (ofAtoms_subset_atoms _)).2 fun p q h => by
          simp only [atom_mem_ofAtoms, Set.mem_preimage]
          rw [(hidx p q).2 (Or.inr h)]⟩
      left_inv := fun S => by
        obtain ⟨S, hS, hSA, hsupp⟩ := S
        have hclosed := (mostowski_support_iff hE hS hSA).1 hsupp
        refine Subtype.ext ?_
        change ofAtoms (idx ⁻¹' (idx '' {a | atom a ∈ S})) = S
        have : idx ⁻¹' (idx '' {a | atom a ∈ S}) = {a | atom a ∈ S} := by
          ext a
          simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
          refine ⟨fun ⟨b, hb, h⟩ => ?_, fun h => ⟨a, h, rfl⟩⟩
          rcases (hidx b a).1 h with rfl | h
          · exact hb
          · exact (hclosed b a h).1 hb
        rw [this, ← eq_ofAtoms hS hSA]
      right_inv := fun J => by
        change idx '' {a | atom a ∈ ofAtoms (idx ⁻¹' J)} = J
        simp only [atom_mem_ofAtoms]
        exact Set.image_preimage_eq J hsurj }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]

end AC.Ch17
