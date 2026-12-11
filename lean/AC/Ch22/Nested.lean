import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.EMetricSpace.Diam
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Bases
import AC.Defs

/-!
# 闭集套（引理 22.1、命题 22.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 完备按第 0.6 节写成 `IsSeqComplete X`：每个 Cauchy 序列都收敛。Mathlib 的 `CompleteSpace`
  要求每个 Cauchy 滤子收敛，在 ZF 中更强，22.2 节说用它可以不要可分性，所以这里不用它。
* 直径是 Mathlib 的 `Metric.ediam`，取值在 `[0, ∞]` 中，无界的集合直径为 `∞`，与定义 22.1 相同；
  点到集合的距离是 `Metric.infDist`。递减写成 `C (n + 1) ⊆ C n`。
* 引理 22.1 按正文的证明：取定一个稠密的序列 `e`，`a n` 是与 `C n` 的距离小于 `2^{-n}` 的
  `e k` 中编号最小的一个（`Nat.find`）。正文对 `y`、`z` 取下确界，这里用存在量词消去取出
  一个 `y` 和一个 `z`，估计相同。
* 命题 22.1 第 1 条：可数选择公理给出一列 `x n ∈ C n`；第 2 条：可数选择公理为每个
  `(k, j)` 取一个点，`(k, j)` 由 `Nat.unpair` 排成一列，条件不成立的编号取一个固定的点。
-/

namespace AC.Ch22

universe u

open Set Filter Topology Metric
open scoped ENNReal

/-- 第 0.6 节：度量空间完备，即每个 Cauchy 序列都收敛。 -/
def IsSeqComplete (X : Type u) [MetricSpace X] : Prop :=
  ∀ s : ℕ → X, CauchySeq s → ∃ x, Tendsto s atTop (𝓝 x)

/-- 引理 22.1 和命题 22.1 第 1 条的结论：`X` 中每一列递减的非空闭集，直径趋于 `0` 时，
交集恰好含有一个点。定理 22.1 的证明只通过这一性质用到 `X`。 -/
def NestedClosedProperty (X : Type u) [MetricSpace X] : Prop :=
  ∀ C : ℕ → Set X, (∀ n, IsClosed (C n)) → (∀ n, (C n).Nonempty) → (∀ n, C (n + 1) ⊆ C n) →
    Tendsto (fun n => ediam (C n)) atTop (𝓝 0) → ∃! x, ∀ n, x ∈ C n

/-- 引理 22.1 的证明：两个点都属于每个 `C n` 时，它们的距离不超过每个 `diam C n`，所以相等。 -/
theorem eq_of_mem_nested {X : Type u} [MetricSpace X] {C : ℕ → Set X}
    (hdiam : Tendsto (fun n => ediam (C n)) atTop (𝓝 0)) {a b : X} (ha : ∀ n, a ∈ C n)
    (hb : ∀ n, b ∈ C n) : a = b :=
  edist_le_zero.1 (ge_of_tendsto' hdiam fun n => edist_le_ediam_of_mem (ha n) (hb n))

/-- 引理 22.1 的证明：`edist y z ≤ diam C < ofReal ε` 推出 `dist y z < ε`。 -/
theorem dist_lt_of_ediam_lt {X : Type u} [MetricSpace X] {C : Set X} {y z : X} (hy : y ∈ C)
    (hz : z ∈ C) {ε : ℝ} (h : ediam C < ENNReal.ofReal ε) : dist y z < ε := by
  have := (edist_le_ediam_of_mem hy hz).trans_lt h
  rw [edist_dist] at this
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).1 this

/-- 引理 22.1 的证明：直径趋于 `0` 时，对每个 `ε > 0`，从某项起 `diam C n < ε`。 -/
theorem eventually_ediam_lt {X : Type u} [MetricSpace X] {C : ℕ → Set X}
    (hdiam : Tendsto (fun n => ediam (C n)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ediam (C n) < ENNReal.ofReal ε :=
  hdiam.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))

/-- 引理 22.1 的证明的主要部分：设 `X` 完备，`C n` 是递减的非空闭集，直径趋于 `0`，
`a n` 与 `C n` 的距离小于 `2^{-n}`，则 `a` 是 Cauchy 序列，它的极限属于每个 `C n`。 -/
theorem exists_mem_nested_of_approx {X : Type u} [MetricSpace X] (hcomp : IsSeqComplete X)
    {C : ℕ → Set X} (hC : ∀ n, IsClosed (C n)) (hne : ∀ n, (C n).Nonempty)
    (hdec : ∀ n, C (n + 1) ⊆ C n) (hdiam : Tendsto (fun n => ediam (C n)) atTop (𝓝 0))
    (a : ℕ → X) (ha : ∀ n, infDist (a n) (C n) < (1 / 2) ^ n) : ∃ x, ∀ n, x ∈ C n := by
  have hanti : Antitone C := antitone_nat_of_succ_le hdec
  -- 对每个 `n`，`C n` 中有 `y` 使 `d(a n, y) < 2^{-n}`；这是存在量词消去。
  have hclose : ∀ n, ∃ y ∈ C n, dist (a n) y < (1 / 2) ^ n := fun n =>
    (infDist_lt_iff (hne n)).1 (ha n)
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  -- `m ≥ n` 时 `d(a n, a m) < 2^{-n} + diam C n + 2^{-m}`，所以 `a` 是 Cauchy 序列。
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_ediam_lt hdiam (by positivity : 0 < ε / 3)).and
      (hpow.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨y, hy, hay⟩ := hclose N
    obtain ⟨z, hz, haz⟩ := hclose n
    have hyz : dist y z < ε / 3 := dist_lt_of_ediam_lt hy (hanti hn hz) (hN N le_rfl).1
    have hn' : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    calc dist (a n) (a N) ≤ dist (a n) z + dist z y + dist y (a N) := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          gcongr
          · exact haz.trans_le (hn'.trans (hN N le_rfl).2.le)
          · rw [dist_comm]; exact hyz
          · rw [dist_comm]; exact hay.trans (hN N le_rfl).2
      _ = ε := by ring
  -- `X` 完备，`a` 收敛到某点 `x`。
  obtain ⟨x, hx⟩ := hcomp a hcauchy
  refine ⟨x, fun n => (hC n).closure_subset_iff.2 subset_rfl ?_⟩
  -- `d(x, C n) = 0`：`m ≥ n` 时 `C m ⊆ C n` 中有点与 `a m` 的距离小于 `2^{-m}`。
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := eventually_atTop.1 ((hx.eventually (Metric.ball_mem_nhds x (half_pos hε))).and
    (hpow.eventually (gt_mem_nhds (half_pos hε))))
  obtain ⟨z, hz, haz⟩ := hclose (max m n)
  refine ⟨z, hanti (le_max_right m n) hz, ?_⟩
  have h1 : dist (a (max m n)) x < ε / 2 := (hm _ (le_max_left m n)).1
  have h2 : (1 / 2 : ℝ) ^ max m n < ε / 2 := (hm _ (le_max_left m n)).2
  calc dist x z ≤ dist x (a (max m n)) + dist (a (max m n)) z := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        gcongr
        · rw [dist_comm]; exact h1
        · exact haz.trans h2
    _ = ε := by ring

/-- 引理 22.1：设 `(X, d)` 是可分的完备度量空间，`C 0 ⊇ C 1 ⊇ ⋯` 是一列非空闭集，
`diam C n` 趋于 `0`，则 `⋂ n, C n` 恰好含有一个点。 -/
theorem nested_closed_of_separable {X : Type u} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    (hcomp : IsSeqComplete X) (C : ℕ → Set X) (hC : ∀ n, IsClosed (C n))
    (hne : ∀ n, (C n).Nonempty) (hdec : ∀ n, C (n + 1) ⊆ C n)
    (hdiam : Tendsto (fun n => ediam (C n)) atTop (𝓝 0)) : ∃! x, ∀ n, x ∈ C n := by
  obtain ⟨y₀, -⟩ := hne 0
  have : Nonempty X := ⟨y₀⟩
  -- 取定一个值域稠密的序列 `e`。这是证明中唯一一次取定对象。
  obtain ⟨e, he⟩ := TopologicalSpace.exists_dense_seq X
  -- 对每个 `n`，有 `k` 使 `d(e k, C n) < 2^{-n}`：取 `y ∈ C n`，开球 `B(y, 2^{-n})` 含有某个 `e k`。
  have hk : ∀ n, ∃ k, infDist (e k) (C n) < (1 / 2) ^ n := by
    intro n
    obtain ⟨y, hy⟩ := hne n
    obtain ⟨k, hk⟩ := he.exists_dist_lt y (by positivity : (0 : ℝ) < (1 / 2) ^ n)
    exact ⟨k, (infDist_le_dist_of_mem hy).trans_lt (by rwa [dist_comm])⟩
  -- `a n = e (k n)`，`k n` 是满足条件的最小的 `k`。序列 `a` 由规则确定。
  let a : ℕ → X := fun n => e (Nat.find (hk n))
  obtain ⟨x, hx⟩ :=
    exists_mem_nested_of_approx hcomp hC hne hdec hdiam a fun n => Nat.find_spec (hk n)
  exact ⟨x, hx, fun y hy => eq_of_mem_nested hdiam hy hx⟩

/-- 引理 22.1：可分的完备度量空间有闭集套的性质 `NestedClosedProperty`。 -/
theorem nestedClosedProperty_of_separable {X : Type u} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] (hcomp : IsSeqComplete X) : NestedClosedProperty X :=
  fun C hC hne hdec hdiam => nested_closed_of_separable hcomp C hC hne hdec hdiam

/-- 命题 22.1 第 1 条：设可数选择公理成立，`(X, d)` 是完备度量空间，`C 0 ⊇ C 1 ⊇ ⋯` 是一列
非空闭集，`diam C n` 趋于 `0`，则 `⋂ n, C n` 恰好含有一个点。 -/
theorem nested_closed_of_countableChoice (hCC : CountableChoice.{u}) {X : Type u} [MetricSpace X]
    (hcomp : IsSeqComplete X) (C : ℕ → Set X) (hC : ∀ n, IsClosed (C n))
    (hne : ∀ n, (C n).Nonempty) (hdec : ∀ n, C (n + 1) ⊆ C n)
    (hdiam : Tendsto (fun n => ediam (C n)) atTop (𝓝 0)) : ∃! x, ∀ n, x ∈ C n := by
  have hanti : Antitone C := antitone_nat_of_succ_le hdec
  -- 可数选择公理只用在这一步：取一列 `x n ∈ C n`。
  obtain ⟨x, hx⟩ := hCC C hne
  -- `m ≥ n` 时 `x m, x n ∈ C n`，`d(x m, x n) ≤ diam C n`，所以 `x` 是 Cauchy 序列。
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_ediam_lt hdiam hε)
    exact ⟨N, fun n hn => dist_lt_of_ediam_lt (hanti hn (hx n)) (hx N) (hN N le_rfl)⟩
  obtain ⟨z, hz⟩ := hcomp x hcauchy
  -- 每个 `C n` 是闭集，包含 `x n` 以后的各项，所以 `z ∈ C n`。
  have hzC : ∀ n, z ∈ C n := fun n =>
    (hC n).mem_of_tendsto hz (eventually_atTop.2 ⟨n, fun m hm => hanti hm (hx m)⟩)
  exact ⟨z, hzC, fun y hy => eq_of_mem_nested hdiam hy hzC⟩

/-- 命题 22.1 第 1 条：设可数选择公理成立，则完备度量空间有闭集套的性质。 -/
theorem nestedClosedProperty_of_countableChoice (hCC : CountableChoice.{u}) {X : Type u}
    [MetricSpace X] (hcomp : IsSeqComplete X) : NestedClosedProperty X :=
  fun C hC hne hdec hdiam => nested_closed_of_countableChoice hCC hcomp C hC hne hdec hdiam

/-- 命题 22.1 第 2 条：设可数选择公理成立，`X` 是可分的度量空间，`A ⊆ X`，则 `A` 作为子空间
是可分的。 -/
theorem separableSpace_subset_of_countableChoice (hCC : CountableChoice.{u}) {X : Type u}
    [MetricSpace X] [TopologicalSpace.SeparableSpace X] (A : Set X) :
    TopologicalSpace.SeparableSpace A := by
  -- `A` 为空时，空集就是可数的稠密子集。
  rcases A.eq_empty_or_nonempty with hA | ⟨a₀, ha₀⟩
  · subst hA
    exact ⟨⟨∅, countable_empty, fun x => x.2.elim⟩⟩
  have : Nonempty X := ⟨a₀⟩
  -- `e` 的值域稠密。
  obtain ⟨e, he⟩ := TopologicalSpace.exists_dense_seq X
  -- 编号 `n` 对应 `(k, j) = unpair n`。`S n` 由 `A` 中这样的点组成：`A ∩ B(e k, 2^{-j})` 非空时，
  -- 点属于这个交集。
  let S : ℕ → Set X := fun n => {a | a ∈ A ∧ ((A ∩ ball (e n.unpair.1) ((1 / 2) ^ n.unpair.2)).Nonempty →
    a ∈ ball (e n.unpair.1) ((1 / 2) ^ n.unpair.2))}
  have hS : ∀ n, (S n).Nonempty := by
    intro n
    by_cases h : (A ∩ ball (e n.unpair.1) ((1 / 2) ^ n.unpair.2)).Nonempty
    · obtain ⟨a, haA, hab⟩ := h
      exact ⟨a, haA, fun _ => hab⟩
    · exact ⟨a₀, ha₀, fun h' => absurd h' h⟩
  -- 可数选择公理只用在这一步：对每个 `(k, j)` 取 `a_{k,j}`。
  obtain ⟨f, hf⟩ := hCC S hS
  let g : ℕ → A := fun n => ⟨f n, (hf n).1⟩
  refine ⟨⟨range g, countable_range g, ?_⟩⟩
  -- 稠密：设 `a ∈ A`，`ε > 0`。取 `j` 使 `2^{-j+1} < ε`，取 `k` 使 `d(e k, a) < 2^{-j}`。
  rw [Metric.dense_iff]
  intro a ε hε
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨k, hk⟩ := he.exists_dist_lt (a : X) (by positivity : (0 : ℝ) < (1 / 2) ^ j)
  have hmem : (A ∩ ball (e k) ((1 / 2) ^ j)).Nonempty :=
    ⟨a, a.2, by rw [mem_ball]; exact hk⟩
  have hfa : f (Nat.pair k j) ∈ ball (e k) ((1 / 2) ^ j) := by
    have := (hf (Nat.pair k j)).2
    simp only [Nat.unpair_pair] at this
    exact this hmem
  refine ⟨g (Nat.pair k j), ?_, mem_range_self _⟩
  rw [mem_ball, Subtype.dist_eq]
  calc dist (f (Nat.pair k j)) (a : X) ≤ dist (f (Nat.pair k j)) (e k) + dist (e k) a :=
        dist_triangle _ _ _
    _ < (1 / 2) ^ j + (1 / 2) ^ j := by
        gcongr
        · exact hfa
        · rw [dist_comm]; exact hk
    _ < ε := by linarith

end AC.Ch22
