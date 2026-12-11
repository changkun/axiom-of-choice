import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import AC.Defs

/-!
# 第 7 章的 Lean 题（习题 7.9）的解答

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。依赖选择公理是显式假设 `hDC`，只用一次，
证明是习题 7.3 的提示：把依赖选择公理用于从 `a` 开始、相邻两项满足 `R` 的有限序列。
长度为 `k + 1` 的有限序列写成 `(k, s)`，`s : ℕ → α` 在 `k` 以后的值不起作用。
-/

namespace AC.Ch07.Exercises

universe u

/-- 习题 7.9（习题 7.3 的命题）：设依赖选择公理成立，`R` 使每个 `x` 都有 `y` 满足 `R x y`，
`a ∈ α`，则有序列 `f`，`f 0 = a`，并且对每个 `n` 都有 `R (f n) (f (n + 1))`。 -/
theorem dependentChoice_from (hDC : AC.DependentChoice.{u}) {α : Type u}
    (R : α → α → Prop) (hR : ∀ x, ∃ y, R x y) (a : α) :
    ∃ f : ℕ → α, f 0 = a ∧ ∀ n, R (f n) (f (n + 1)) := by
  -- `P`：从 `a` 开始、相邻两项满足 `R` 的有限序列 `s 0, …, s k`。
  let P := {p : ℕ × (ℕ → α) // p.2 0 = a ∧ ∀ i < p.1, R (p.2 i) (p.2 (i + 1))}
  -- `s ≺ t`：`t` 比 `s` 多一项，前面的各项相同。
  let S : P → P → Prop := fun s t =>
    t.1.1 = s.1.1 + 1 ∧ ∀ i ≤ s.1.1, t.1.2 i = s.1.2 i
  -- 只有一项 `a` 的序列属于 `P`。
  have hne : Nonempty P := ⟨⟨(0, fun _ => a), rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩
  -- 每个序列都能延长一项：取 `y` 使 `s k R y`，这是存在量词消去。
  have hS : ∀ s : P, ∃ t, S s t := by
    rintro ⟨⟨k, s⟩, hs0, hs⟩
    obtain ⟨y, hy⟩ := hR (s k)
    let t := Function.update s (k + 1) y
    have ht : ∀ i ≤ k, t i = s i := fun i hi => Function.update_of_ne (by omega) y s
    refine ⟨⟨(k + 1, t), (ht 0 (Nat.zero_le k)).trans hs0, fun i hi => ?_⟩, rfl, ht⟩
    show R (t i) (t (i + 1))
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [ht i hi.le, ht (i + 1) hi]
      exact hs i hi
    · rw [ht i le_rfl, show t (i + 1) = y from Function.update_self (i + 1) y s]
      exact hy
  -- 依赖选择公理只用在这一步：有序列 `q n`，每一项比前一项多一项。
  obtain ⟨q, hq⟩ := hDC S hne hS
  -- `q n` 的长度是 `q 0` 的长度加 `n`。
  have hlen : ∀ n, (q n).1.1 = (q 0).1.1 + n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [(hq n).1, ih, add_assoc]
  -- `f n` 是 `q n` 的第 `n` 项。
  refine ⟨fun n => (q n).1.2 n, (q 0).2.1, fun n => ?_⟩
  show R ((q n).1.2 n) ((q (n + 1)).1.2 (n + 1))
  rw [← (hq n).2 n (by rw [hlen]; omega)]
  exact (q (n + 1)).2.2 n (by rw [hlen]; omega)

end AC.Ch07.Exercises
