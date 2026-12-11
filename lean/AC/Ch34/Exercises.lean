import AC.Ch34.Sets

/-!
# 第 34 章的 Lean 题（习题 34.8）

(1) 习题 34.1 (e) 的公式 `∃ a, x = {a} ∧ a ∈ b` 是分层的：`τ(a) = 0`，`τ(x) = τ(b) = 1`，`b` 是参数 `&0`。
(2) 习题 34.1 (c) 的公式 `x ∈ y ∧ x ⊆ y` 不分层：`x ∈ y` 要求 `τ(y) = τ(x) + 1`，`x ⊆ y` 要求
`τ(x) = τ(y)`，`y` 是参数 `&0`。(3) 仿照 `nf_proves_complement`：`NF` 证明对每个 `b`，集合
`{x : ∃ a, x = {a} ∧ a ∈ b}`，即 `𝒫₁(b)`，存在。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch34.Exercises

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 习题 34.8 第 1 小题：习题 34.1 (e) 的公式是分层的。`x` 在第 1 层，参数 `b` 在第 1 层。 -/
theorem stratified_singleton_mem :
    Stratified (“x. ∃ a, (∀ w, w ∈ x ↔ w = a) ∧ a ∈ &0” : SetTheorySemiproposition 1) :=
  ⟨1, fun _ => 1, by simp⟩

/-- 习题 34.8 第 2 小题：习题 34.1 (c) 的公式不分层。 -/
theorem not_stratified_mem_subset :
    ¬Stratified (“x. x ∈ &0 ∧ ∀ w, w ∈ x → w ∈ &0” : SetTheorySemiproposition 1) := by
  rintro ⟨k, f, h⟩
  simp at h
  omega

/-- 习题 34.8 第 3 小题：`NF` 证明对每个 `b`，`{x : ∃ a, x = {a} ∧ a ∈ b}` 存在。 -/
theorem nf_proves_singletons :
    NF ⊢ (“∀ b, ∃ c, ∀ x, x ∈ c ↔ ∃ a, (∀ w, w ∈ x ↔ w = a) ∧ a ∈ b” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff]
  intro b
  obtain ⟨y, hy⟩ := comprehension_eval (V := V)
    (“x. ∃ a, (∀ w, w ∈ x ↔ w = a) ∧ a ∈ &0” : SetTheorySemiproposition 1)
    stratified_singleton_mem (fun _ => b)
  exact ⟨y, fun x => by simpa using hy x⟩

end AC.Ch34.Exercises
