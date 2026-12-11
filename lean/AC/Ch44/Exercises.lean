import AC.Ch44.Threshold

/-!
# 第 44 章的 Lean 题（习题 44.8）的解答

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

习题 44.8 要证明命题 44.1 的阈值类 `thresholds` 的 VC 维是 `1`（定义 44.2 之后的说明）：单元素集 `{a}` 被
`[0, a]` 和 `∅` 打散；两点 `a < b` 标不出 `(0, 1)`，因为包含 `b` 的 `[0, s]` 一定包含 `a`。
-/

namespace AC.Ch44.Exercises

open Set

/-- 习题 44.8：阈值类 `{[0, s]} ∪ {∅}` 的 VC 维是 `1`。 -/
theorem thresholds_vcDim : HasVCDim thresholds 1 := by
  classical
  refine ⟨⟨{⟨0, le_rfl, zero_le_one⟩}, fun T hT => ?_, Finset.card_singleton _⟩, fun S hS => ?_⟩
  · -- `{a}` 的两个子集分别是 `{a} ∩ ∅` 和 `{a} ∩ [0, a]`。
    rcases Finset.subset_singleton_iff.1 hT with rfl | rfl
    · exact ⟨∅, Or.inl rfl, by simp⟩
    · exact ⟨Iic ⟨0, le_rfl, zero_le_one⟩, Or.inr ⟨_, rfl⟩, by simp⟩
  · -- 有两个点 `a < b` 时，没有成员与 `S` 的交是 `{b}`。
    by_contra hlt
    push Not at hlt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hlt
    have key : ∀ a b, a ∈ S → b ∈ S → a < b → False := by
      intro a b ha hb hab
      obtain ⟨h, hh, he⟩ := hS {b} (Finset.singleton_subset_iff.2 hb)
      have hbh : b ∈ (S : Set _) ∩ h := by rw [he]; simp
      have hah : a ∈ h := by
        rcases hh with rfl | ⟨s, rfl⟩
        · exact absurd hbh.2 (notMem_empty b)
        · exact hab.le.trans hbh.2
      have : a ∈ (S : Set _) ∩ h := ⟨ha, hah⟩
      rw [he] at this
      exact hab.ne (by simpa using this)
    rcases lt_trichotomy a b with h | h | h
    · exact key a b ha hb h
    · exact hab h
    · exact key b a hb ha h

end AC.Ch44.Exercises
