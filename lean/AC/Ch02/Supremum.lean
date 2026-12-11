import Mathlib.Topology.Instances.Real.Lemmas

/-!
# 取上确界的规则（第 2 章 2.4 节，定理 2.9）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。`sSup` 是 Mathlib 的上确界：对非空、有上界的
实数集，它是最小上界（`le_csSup`、`exists_lt_of_lt_csSup`）。
-/

namespace AC.Ch02

universe u

/-- 定理 2.9（取上确界的规则）：`A i` 是 `ℝ` 的非空、有上界的子集，并且每个开区间
`(x - 1/n, x + 1/n)`（`n` 是正整数）都与 `A i` 相交的 `x` 属于 `A i`，
则 `i ↦ sup A i` 是选择函数：`sSup (A i) ∈ A i`。 -/
theorem sSup_mem_of_closed {I : Type u} (A : I → Set ℝ) (hne : ∀ i, (A i).Nonempty)
    (hbdd : ∀ i, BddAbove (A i))
    (hcl : ∀ i (x : ℝ), (∀ n : ℕ, 0 < n → (A i ∩ Set.Ioo (x - 1 / n) (x + 1 / n)).Nonempty) →
      x ∈ A i) :
    ∀ i, sSup (A i) ∈ A i := by
  intro i
  apply hcl i
  intro n hn
  -- `s - 1/n` 不是 `A i` 的上界，所以有 `a ∈ A i` 满足 `s - 1/n < a ≤ s`。
  have hpos : (0 : ℝ) < 1 / n := by positivity
  obtain ⟨a, ha, hlt⟩ := exists_lt_of_lt_csSup (hne i) (sub_lt_self (sSup (A i)) hpos)
  exact ⟨a, ha, hlt, (le_csSup (hbdd i) ha).trans_lt (lt_add_of_pos_right _ hpos)⟩

end AC.Ch02
