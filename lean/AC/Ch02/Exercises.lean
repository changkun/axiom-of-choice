import Mathlib.Data.Set.Finite.List
import AC.Defs

/-!
# 第 2 章的 Lean 题（习题 2.8）的解答

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。依赖选择公理是显式假设 `hDC`，
证明是习题 2.6 中逐个取点的论证。
-/

namespace AC.Ch02.Exercises

universe u

/-- 习题 2.8：设依赖选择公理成立，`X` 是无穷集，则有从 `ℕ` 到 `X` 的单射。
`F n` 是已经取出的 `n` 个点组成的列表，`F (n + 1)` 在 `F n` 前面添上一个不在其中的点。 -/
theorem natEmbedding_of_dependentChoice (hDC : AC.DependentChoice.{u}) {X : Type u}
    (hX : ¬ Finite X) : Nonempty (ℕ ↪ X) := by
  -- `R l l'`：`l'` 是在 `l` 前面添上一个不在 `l` 中的点得到的列表。
  let R : List X → List X → Prop := fun l l' => ∃ x, x ∉ l ∧ l' = x :: l
  -- `X` 是无穷集，列表只有有限多个元素，所以每个 `l` 都能这样延长。
  have hR : ∀ l, ∃ l', R l l' := by
    intro l
    obtain ⟨x, hx⟩ : ∃ x, x ∉ l := by
      by_contra h
      push Not at h
      exact hX (Set.finite_univ_iff.1 ((List.finite_toSet l).subset fun x _ => h x))
    exact ⟨x :: l, x, hx, rfl⟩
  -- 依赖选择只用在这一步：有序列 `F`，`F (n + 1)` 由 `F n` 添上一个点得到，
  -- 每一次选取依赖前面取出的点。
  obtain ⟨F, hF⟩ := hDC R ⟨[]⟩ hR
  -- `e n` 是第 `n` 步添上的点，即 `F (n + 1)` 的第一个元素。
  have hne : ∀ n, F (n + 1) ≠ [] := fun n => by
    obtain ⟨x, -, h⟩ := hF n
    simp [h]
  let e : ℕ → X := fun n => (F (n + 1)).head (hne n)
  have hnot : ∀ n, e n ∉ F n := by
    intro n
    obtain ⟨x, hx, h⟩ := hF n
    have : e n = x := by simp only [e, h, List.head_cons]
    rw [this]
    exact hx
  -- 后面的列表包含前面的列表，所以 `m < n` 时 `e m` 在 `F n` 中。
  have hsub : ∀ m k, ∀ y ∈ F m, y ∈ F (m + k) := by
    intro m k
    induction k with
    | zero => exact fun y hy => hy
    | succ k ih =>
      intro y hy
      obtain ⟨x, -, h⟩ := hF (m + k)
      rw [← add_assoc, h]
      exact List.mem_cons_of_mem _ (ih y hy)
  have hmem : ∀ m n, m < n → e m ∈ F n := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    rw [show m + k + 1 = (m + 1) + k by omega]
    exact hsub (m + 1) k _ (List.head_mem _)
  refine ⟨⟨e, fun m n h => ?_⟩⟩
  rcases lt_trichotomy m n with hlt | heq | hgt
  · exact absurd (h ▸ hmem m n hlt) (hnot n)
  · exact heq
  · exact absurd (h ▸ hmem n m hgt) (hnot m)

end AC.Ch02.Exercises
