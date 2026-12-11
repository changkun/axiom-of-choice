import Mathlib.Basic.Real.Basic
import AC.Ch13.Ramsey

/-!
# 第 13 章的 Lean 题（习题 13.8）的解答

习题 13.3 的 Lean 形式：每个实数序列都有单调的子序列。子序列写成下标组成的无穷集 `H`，
序列在 `H` 上单调不减，或者严格递减。证明照习题 13.3 的提示：`m < n` 时，`t m ≤ t n` 的
`{m, n}` 染颜色 `0`，否则染颜色 `1`，再用定理 13.3 的 `AC.Ch13.ramsey_nat`。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch13.Exercises

/-- 习题 13.8 的解答：二元集 `{m, n}`（`m < n`）的最小元是 `m`，最大元是 `n`。 -/
theorem pair_min_max {m n : ℕ} (h : m < n) :
    ({m, n} : Finset ℕ).min' (Finset.insert_nonempty _ _) = m ∧
      ({m, n} : Finset ℕ).max' (Finset.insert_nonempty _ _) = n := by
  constructor
  · refine le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ ?_)
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact le_rfl
    · exact h.le
  · refine le_antisymm (Finset.max'_le _ _ _ ?_) (Finset.le_max' _ _ (by simp))
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact h.le
    · exact le_rfl

/-- 习题 13.8（习题 13.3 的 Lean 形式）：每个实数序列 `t` 都有单调的子序列，即有无穷集
`H ⊆ ℕ`，`t` 在 `H` 上单调不减或者严格递减。 -/
theorem exists_monotone_subseq (t : ℕ → ℝ) :
    ∃ H : Set ℕ, H.Infinite ∧
      ((∀ m ∈ H, ∀ n ∈ H, m < n → t m ≤ t n) ∨ (∀ m ∈ H, ∀ n ∈ H, m < n → t n < t m)) := by
  classical
  -- 二元集 `{m, n}`（`m < n`）在 `t m ≤ t n` 时染颜色 `0`，否则染颜色 `1`。
  let c : {s : Finset ℕ // s.card = 2} → Fin 2 := fun s =>
    if h : s.1.Nonempty then (if t (s.1.min' h) ≤ t (s.1.max' h) then 0 else 1) else 0
  have hc : ∀ m n (h : m < n), c ⟨{m, n}, Finset.card_pair h.ne⟩ =
      if t m ≤ t n then 0 else 1 := by
    intro m n h
    have hne : ({m, n} : Finset ℕ).Nonempty := Finset.insert_nonempty _ _
    simp only [c, hne, dite_true, (pair_min_max h).1, (pair_min_max h).2]
  -- 由定理 13.3，`c` 有无穷的齐次集 `H`。
  obtain ⟨H, hH, hhom⟩ := ramsey_nat (by norm_num : 0 < 2) c
  have hsub : ∀ m ∈ H, ∀ n ∈ H, (↑({m, n} : Finset ℕ) : Set ℕ) ⊆ H := by
    intro m hm n hn x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hm
    · exact hn
  -- `H` 中取两个数 `a < b`，`H` 中每一对的颜色都是 `{a, b}` 的颜色。
  obtain ⟨a, ha, b, hb, hab⟩ := hH.nontrivial
  wlog hlt : a < b generalizing a b
  · exact this b hb a ha hab.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
  have hall : ∀ m ∈ H, ∀ n ∈ H, ∀ h : m < n,
      c ⟨{m, n}, Finset.card_pair h.ne⟩ = c ⟨{a, b}, Finset.card_pair hab⟩ :=
    fun m hm n hn h => hhom _ _ (hsub m hm n hn) (hsub a ha b hb)
  refine ⟨H, hH, ?_⟩
  by_cases hab' : t a ≤ t b
  · -- 颜色是 `0`：`t` 在 `H` 上单调不减。
    left
    intro m hm n hn h
    have := hall m hm n hn h
    rw [hc m n h, hc a b hlt, ite_eq_left hab'] at this
    by_contra hmn
    rw [ite_eq_right hmn] at this
    exact absurd this (by decide)
  · -- 颜色是 `1`：`t` 在 `H` 上严格递减。
    right
    intro m hm n hn h
    have := hall m hm n hn h
    rw [hc m n h, hc a b hlt, ite_eq_right hab'] at this
    by_contra hmn
    rw [ite_eq_left (le_of_not_gt hmn)] at this
    exact absurd this (by decide)

end AC.Ch13.Exercises
