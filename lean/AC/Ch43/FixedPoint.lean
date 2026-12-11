import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Dynamics.FixedPoints.Basic

/-!
# 最小不动点定理（定理 43.6）

偏序集 `(D, ⊑)` 是带 Mathlib 的 `PartialOrder D` 的类型 `D`，`⊑` 是 `≤`。递增序列是 `c : ℕ → D`，满足
`c n ≤ c (n + 1)`；`IsLUB (Set.range c) s` 说 `s` 是它的最小上界。正文只假设每个递增序列有最小上界，
不给出取上确界的运算，这里也写成存在的假设。`Φ^n(o)` 写成 Mathlib 的迭代 `Φ^[n] o`。

证明照正文。Mathlib 的 `OmegaCompletePartialOrder.fixedPoints.ωSup_iterate_mem_fixedPoint` 是同一个定理，
它要求一个取上确界的运算 `ωSup`，所以这里不用它。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean
没有检查选择公理的使用。
-/

namespace AC.Ch43

universe u

/-- 定理 43.6 的假设（43.6 节）：`Φ : D → D` 连续，即保持顺序，并且对每个有最小上界 `s` 的递增序列 `c`，`Φ(s)` 是 `Φ(c n)` 的
最小上界。 -/
def IsContinuousMap {D : Type u} [PartialOrder D] (Φ : D → D) : Prop :=
  Monotone Φ ∧ ∀ (c : ℕ → D) (s : D), (∀ n, c n ≤ c (n + 1)) → IsLUB (Set.range c) s →
    IsLUB (Set.range fun n => Φ (c n)) (Φ s)

/-- 定理 43.6（最小不动点定理）：偏序集 `D` 有最小元 `o`，每个递增序列都有最小上界，`Φ` 连续。则 `Φ^n(o)` 的
最小上界 `d*` 存在，它是 `Φ` 的不动点，并且在每个前不动点之下；特别地，它是 `Φ` 的最小不动点。 -/
theorem exists_lfp_of_continuous {D : Type u} [PartialOrder D] (o : D) (ho : ∀ d, o ≤ d)
    (hD : ∀ c : ℕ → D, (∀ n, c n ≤ c (n + 1)) → ∃ s, IsLUB (Set.range c) s)
    (Φ : D → D) (hΦ : IsContinuousMap Φ) :
    ∃ d, IsLUB (Set.range fun n => Φ^[n] o) d ∧ Φ d = d ∧ (∀ e, Φ e ≤ e → d ≤ e) ∧
      IsLeast (Function.fixedPoints Φ) d := by
  -- `Φ^{n+1}(o) = Φ(Φ^n(o))`。
  have hsucc : ∀ n, Φ^[n + 1] o = Φ (Φ^[n] o) := fun n => Function.iterate_succ_apply' Φ n o
  -- `o ⊑ Φ(o)`，`Φ` 保持顺序，归纳得 `Φ^n(o) ⊑ Φ^{n+1}(o)`。
  have hinc : ∀ n, Φ^[n] o ≤ Φ^[n + 1] o := by
    intro n
    induction n with
    | zero => exact ho _
    | succ n ih => rw [hsucc n, hsucc (n + 1)]; exact hΦ.1 ih
  obtain ⟨d, hd⟩ := hD _ hinc
  -- 设 `Φ(e) ⊑ e`。`o ⊑ e`；若 `Φ^n(o) ⊑ e`，则 `Φ^{n+1}(o) ⊑ Φ(e) ⊑ e`。所以 `d* ⊑ e`。
  have hpre : ∀ e, Φ e ≤ e → d ≤ e := by
    intro e he
    have hle : ∀ n, Φ^[n] o ≤ e := by
      intro n
      induction n with
      | zero => exact ho _
      | succ n ih => rw [hsucc n]; exact (hΦ.1 ih).trans he
    refine hd.2 ?_
    rintro _ ⟨n, rfl⟩
    exact hle n
  -- 由连续性，`Φ(d*)` 是 `Φ^{n+1}(o)` 的最小上界；两个序列只差第一项 `o`，上界相同，所以 `Φ(d*) = d*`。
  have hlub : IsLUB (Set.range fun n => Φ (Φ^[n] o)) (Φ d) := hΦ.2 _ d hinc hd
  have hsame : upperBounds (Set.range fun n => Φ (Φ^[n] o)) =
      upperBounds (Set.range fun n => Φ^[n] o) := by
    ext b
    simp only [mem_upperBounds, Set.forall_mem_range]
    constructor
    · intro hb n
      cases n with
      | zero => exact ho b
      | succ n => rw [hsucc n]; exact hb n
    · intro hb n
      rw [← hsucc n]
      exact hb (n + 1)
  have hfix : Φ d = d := by
    have hd' : IsLUB (Set.range fun n => Φ (Φ^[n] o)) d := by
      unfold IsLUB IsLeast lowerBounds at hd ⊢
      rw [hsame]
      exact hd
    exact hlub.unique hd'
  exact ⟨d, hd, hfix, hpre, hfix, fun e he => hpre e (le_of_eq he)⟩

end AC.Ch43
