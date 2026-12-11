import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Analysis.SpecificLimits.Basic
import AC.Defs
import AC.Ch07.Principles

/-!
# 依赖选择公理与 Baire 纲定理（定理 7.6、7.7）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。两个方向都把所用的原理写成显式假设，
证明按正文的论证写，没有引用 Mathlib 的 Baire 纲定理。

* 定理 7.6：`Y` 是满足条件的三元组 `(n, x, r)`，`R` 说下一个闭球在前一个开球里，
  依赖选择公理给出一列逐个缩小的闭球，中心是 Cauchy 序列，极限在所求的交集里。
  完备是 Mathlib 的 `CompleteSpace`，用到的是 Cauchy 序列收敛（`cauchySeq_tendsto_of_complete`）。
* 定理 7.7：`Y = X^ℕ`，`X` 带离散拓扑，度量 `ρ(f, g) = 2^{-k}`（`k` 是 `f`、`g` 第一个
  不同的位置）是 Mathlib 的 `PiNat.metricSpace`，它的完备性是 `PiNat.completeSpace`。
  `G n` 是"`n` 之后有一项与第 `n` 项满足 `R`"的序列，交集中的一点藏着所求的序列。
-/

namespace AC.Ch07

universe u

open Metric Filter Topology

/-- 定理 7.6 的证明：`V` 是非空开集，`U n` 稠密开集，则有 `x` 和 `0 < r ≤ 2^{-n}`，
使闭球 `B̄(x, r)` 包含于 `V ∩ U n`。这里只用存在量词消去。 -/
theorem exists_closedBall_subset {X : Type u} [MetricSpace X] {V W : Set X} (hV : IsOpen V)
    (hVne : V.Nonempty) (hW : IsOpen W) (hWd : Dense W) (n : ℕ) :
    ∃ x : X, ∃ r : ℝ, 0 < r ∧ r ≤ (1 / 2) ^ n ∧ closedBall x r ⊆ V ∩ W := by
  -- `V ∩ W` 是非空开集；取其中一点 `x`，再取 `ε` 使 `B(x, ε) ⊆ V ∩ W`。
  obtain ⟨x, hx⟩ := hWd.inter_open_nonempty V hV hVne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hV.inter hW) x hx
  have hpow : (0 : ℝ) < (1 / 2) ^ n := by positivity
  refine ⟨x, min (ε / 2) ((1 / 2) ^ n), lt_min (half_pos hε) hpow, min_le_right _ _, ?_⟩
  exact (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε))).trans hball

/-- 定理 7.6：在 ZF 中，依赖选择公理推出 Baire 纲定理：完备度量空间中一列稠密开集的交集
稠密，即与每个非空开集都有公共点。 -/
theorem baire_of_dependentChoice : DependentChoice.{u} → BaireCategoryTheorem.{u} := by
  intro hDC X _ _ U hUo hUd
  rw [dense_iff_inter_open]
  intro V hVo hVne
  -- `Y`：三元组 `(n, x, r)`，`0 < r ≤ 2^{-n}`，`B̄(x, r) ⊆ V ∩ U 0 ∩ ⋯ ∩ U n`。
  let Y := {p : ℕ × X × ℝ // 0 < p.2.2 ∧ p.2.2 ≤ (1 / 2) ^ p.1 ∧
    closedBall p.2.1 p.2.2 ⊆ V ∧ ∀ i ≤ p.1, closedBall p.2.1 p.2.2 ⊆ U i}
  -- `(n, x, r) R (n', x', r')` 当且仅当 `n' = n + 1` 并且 `B̄(x', r') ⊆ B(x, r)`。
  let R : Y → Y → Prop := fun p q =>
    q.1.1 = p.1.1 + 1 ∧ closedBall q.1.2.1 q.1.2.2 ⊆ ball p.1.2.1 p.1.2.2
  -- `Y` 非空：在 `V ∩ U 0` 中取一个闭球。
  have hY : Nonempty Y := by
    obtain ⟨x, r, hr, hrn, hsub⟩ := exists_closedBall_subset hVo hVne (hUo 0) (hUd 0) 0
    refine ⟨⟨(0, x, r), hr, hrn, hsub.trans Set.inter_subset_left, fun i hi => ?_⟩⟩
    rw [Nat.le_zero.1 hi]
    exact hsub.trans Set.inter_subset_right
  -- 每个 `(n, x, r)` 都有下一项：在 `B(x, r) ∩ U (n + 1)` 中取一个闭球。存在量词消去。
  have hR : ∀ p : Y, ∃ q, R p q := by
    rintro ⟨⟨n, x, r⟩, hr, hrn, hV, hU⟩
    obtain ⟨x', r', hr', hrn', hsub⟩ :=
      exists_closedBall_subset isOpen_ball (nonempty_ball.2 hr) (hUo (n + 1)) (hUd (n + 1)) (n + 1)
    have hball : closedBall x' r' ⊆ closedBall x r :=
      (hsub.trans Set.inter_subset_left).trans ball_subset_closedBall
    refine ⟨⟨(n + 1, x', r'), hr', hrn', hball.trans hV, fun i hi => ?_⟩, rfl,
      hsub.trans Set.inter_subset_left⟩
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · exact hball.trans (hU i (Nat.lt_succ_iff.1 hi))
    · exact hsub.trans Set.inter_subset_right
  -- 依赖选择公理只用在这一步：有序列 `s k = (n k, x k, r k)`，相邻两项满足 `R`。
  obtain ⟨s, hs⟩ := hDC R hY hR
  let x : ℕ → X := fun k => (s k).1.2.1
  -- `n k = n 0 + k`。
  have hn : ∀ k, (s k).1.1 = (s 0).1.1 + k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [(hs k).1, ih, add_assoc]
  -- 闭球逐个缩小：`j ≥ k` 时 `B̄(x j, r j) ⊆ B̄(x k, r k)`。
  have hnest : ∀ k l, closedBall (s (k + l)).1.2.1 (s (k + l)).1.2.2 ⊆
      closedBall (s k).1.2.1 (s k).1.2.2 := by
    intro k l
    induction l with
    | zero => exact subset_rfl
    | succ l ih => exact ((hs (k + l)).2.trans ball_subset_closedBall).trans ih
  have hmem : ∀ k j, k ≤ j → x j ∈ closedBall (s k).1.2.1 (s k).1.2.2 := by
    intro k j hkj
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hkj
    exact hnest k l (mem_closedBall_self (s (k + l)).2.1.le)
  -- `r k ≤ 2^{-k}`，所以 `j ≥ k` 时 `d(x j, x k) ≤ 2^{-k}`，`x` 是 Cauchy 序列。
  have hrk : ∀ k, (s k).1.2.2 ≤ (1 / 2) ^ k := fun k =>
    (s k).2.2.1.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by rw [hn k]; omega))
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨N, fun j hj => (mem_closedBall.1 (hmem N j hj)).trans_lt ((hrk N).trans_lt hN)⟩
  -- `X` 完备，`x` 收敛到某点 `z`。
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- 每个闭球是闭集，并且包含 `x k` 以后的各项，所以 `z` 属于每个闭球。
  have hzk : ∀ k, z ∈ closedBall (s k).1.2.1 (s k).1.2.2 := fun k =>
    isClosed_closedBall.mem_of_tendsto hz (eventually_atTop.2 ⟨k, fun j hj => hmem k j hj⟩)
  refine ⟨z, (s 0).2.2.2.1 (hzk 0), Set.mem_iInter.2 fun i => ?_⟩
  -- `n i ≥ i`，所以 `z ∈ B̄(x i, r i) ⊆ U i`。
  exact (s i).2.2.2.2 i (by rw [hn i]; omega) (hzk i)

/-- 定理 7.7：在 ZF 中，设对每个非空的完备度量空间 `Y` 和 `Y` 的每一列稠密开集 `G n`，
交集都非空，则依赖选择公理成立。 -/
theorem dependentChoice_of_baireNonempty : BaireNonempty.{u} → DependentChoice.{u} := by
  intro hB α R hne hR
  classical
  -- `Y = α^ℕ`，`α` 带离散拓扑，`ρ(f, g) = 2^{-k}`，`k` 是 `f`、`g` 第一个不同的位置。
  let _ : TopologicalSpace α := ⊥
  have _ : DiscreteTopology α := ⟨rfl⟩
  let _ : MetricSpace (ℕ → α) := PiNat.metricSpace
  -- `(Y, ρ)` 完备：Mathlib 的 `PiNat.completeSpace`，极限逐个坐标取最后的值，由规则确定。
  have _ : CompleteSpace (ℕ → α) := PiNat.completeSpace
  -- `G n`：有 `m > n` 使 `f n R f m` 的序列 `f`。
  let G : ℕ → Set (ℕ → α) := fun n => {f | ∃ m, n < m ∧ R (f n) (f m)}
  -- `G n` 是开集：`f n R f m` 只涉及两个坐标，`α × α` 是离散空间。
  have hGo : ∀ n, IsOpen (G n) := by
    intro n
    have : G n = ⋃ m, ⋃ (_ : n < m), (fun f : ℕ → α => (f n, f m)) ⁻¹' {p | R p.1 p.2} := by
      ext f
      simp [G]
    rw [this]
    exact isOpen_iUnion fun m => isOpen_iUnion fun _ =>
      (isOpen_discrete _).preimage ((continuous_apply n).prodMk (continuous_apply m))
  -- `G n` 稠密：给定 `f` 和 `k`，令 `m = max(k, n) + 1`，取 `y` 使 `f n R y`，
  -- 把 `f` 在 `m` 处的值改为 `y`。它在 `0, …, k` 处与 `f` 相同。
  have hGd : ∀ n, Dense (G n) := by
    intro n
    rw [Metric.dense_iff]
    intro f ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨y, hy⟩ := hR (f n)
    let m := max k n + 1
    let g := Function.update f m y
    have hgm : g m = y := Function.update_self m y f
    have hgi : ∀ i, i < m → g i = f i := fun i hi => Function.update_of_ne (by omega) y f
    refine ⟨g, ?_, m, by omega, ?_⟩
    · -- `g` 与 `f` 在 `m` 之前的坐标相同，所以 `ρ(g, f) ≤ 2^{-m} < 2^{-k} < ε`。
      have hcyl : g ∈ PiNat.cylinder f m := fun i hi => hgi i hi
      rw [PiNat.mem_cylinder_iff_dist_le] at hcyl
      refine mem_ball.2 (hcyl.trans_lt (lt_of_le_of_lt ?_ hk))
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    · rw [hgi n (by omega), hgm]
      exact hy
  -- 由假设，有 `f* ∈ ⋂ n, G n`。
  obtain ⟨a⟩ := hne
  obtain ⟨f, hf⟩ := hB (ℕ → α) ⟨fun _ => a⟩ G hGo hGd
  have hfG : ∀ k, ∃ m, k < m ∧ R (f k) (f m) := fun k => Set.mem_iInter.1 hf k
  -- `σ k`：满足 `m > k` 并且 `f* k R f* m` 的最小的 `m`。
  let σ : ℕ → ℕ := fun k => Nat.find (hfG k)
  -- 由递归定理，`κ 0 = 0`，`κ (j + 1) = σ (κ j)`；`h j = f* (κ j)`。
  let κ : ℕ → ℕ := fun j => Nat.rec (motive := fun _ => ℕ) 0 (fun _ k => σ k) j
  refine ⟨fun j => f (κ j), fun j => ?_⟩
  show R (f (κ j)) (f (σ (κ j)))
  exact (Nat.find_spec (hfG (κ j))).2

/-- 定理 7.7（特别地）：Baire 纲定理推出依赖选择公理。非空空间中的稠密集非空。 -/
theorem dependentChoice_of_baire : BaireCategoryTheorem.{u} → DependentChoice.{u} :=
  fun h => dependentChoice_of_baireNonempty fun Y _ _ _ G hGo hGd => (h Y G hGo hGd).nonempty

end AC.Ch07
