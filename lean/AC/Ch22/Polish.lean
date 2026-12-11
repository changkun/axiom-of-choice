import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import AC.Ch22.Nested

/-!
# 波兰空间上的概率测度（引理 22.2、定理 22.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 引理 22.2：紧按第 0.6 节写成开覆盖的说法，由 Mathlib 的 `isCompact_of_finite_subcover`
  换成 `IsCompact`。证明按正文：坏的集合由递归定理一步步缩小，每一步取使交集为坏的最小的
  `i`（`Nat.find`）。正文由 `d(b n, b m) ≤ 2^{-n} + 2^{-m}` 得到 `d(b n, z) ≤ 2^{-n}`，这里经过
  Mathlib 的 `dist_le_of_le_geometric_two_of_tendsto` 得到 `d(b n, z) ≤ 4 · 2^{-n}`，后面的估计
  相应地换成 `5 · 2^{-n}`。
* 定理 22.2：波兰空间写成取定了度量的可分完备度量空间（`IsSeqComplete X`），Borel 集是
  Mathlib 的 `BorelSpace`。Mathlib 的测度对每个子集都给出一个值（外测度），在 Borel 集上可数
  可加，这里只用到它在 Borel 集上的值、可数可加性（`measure_iUnion`）和可数次可加性。
  `μ(U_{n,N})` 趋于 `1`：把开球换成两两不相交的 `B k \ ⋃_{j<k} B j`（Mathlib 的 `disjointed`），
  由可数可加性它们的测度之和是 `1`；`N_n` 是使 `μ(U_{n,N}) ≥ 1 - ε 2^{-n-1}` 的最小的 `N`。
-/

namespace AC.Ch22

universe u

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal

/-- 引理 22.2：设 `(X, d)` 是完备度量空间，`K ⊆ X` 是闭集，给定了自然数 `N n` 和点 `c n i`，
使每个 `n` 都满足 `K ⊆ ⋃ i < N n, B̄(c n i, 2^{-n})`，则 `K` 是紧的。 -/
theorem isCompact_of_finite_nets {X : Type u} [MetricSpace X] (hcomp : IsSeqComplete X)
    {K : Set X} (hK : IsClosed K) (N : ℕ → ℕ) (c : ℕ → ℕ → X)
    (hcov : ∀ n, K ⊆ ⋃ i < N n, closedBall (c n i) ((1 / 2) ^ n)) : IsCompact K := by
  classical
  apply isCompact_of_finite_subcover
  intro ι U hUo hcover
  by_contra hno
  -- `A` 是坏的：`U` 中没有有限多个成员的并包含 `A`。
  let bad : Set X → Prop := fun A => ¬ ∃ t : Finset ι, A ⊆ ⋃ i ∈ t, U i
  -- 坏的集合非空。
  have hbad_ne : ∀ A, bad A → A.Nonempty := fun A hA =>
    nonempty_iff_ne_empty.2 fun h => hA ⟨∅, by simp [h]⟩
  -- `A ⊆ K` 是坏的，它是有限多个 `A ∩ B̄(c n i, 2^{-n})` 的并，所以其中至少一个是坏的。
  have hsplit : ∀ n A, A ⊆ K → bad A → ∃ i, i < N n ∧ bad (A ∩ closedBall (c n i) ((1 / 2) ^ n)) := by
    intro n A hAK hA
    by_contra h
    push Not at h
    simp only [bad, not_not] at h
    -- 有限多个 `i < N n` 各有一个有限集；这是有限次选择。
    choose t ht using h
    apply hA
    refine ⟨(Finset.range (N n)).attach.biUnion fun i => t i.1 (Finset.mem_range.1 i.2), ?_⟩
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov n (hAK hx))
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (ht i hi ⟨hx, hxi⟩)
    exact mem_iUnion₂.2 ⟨j, Finset.mem_biUnion.2 ⟨⟨i, Finset.mem_range.2 hi⟩, Finset.mem_attach _ _, hj⟩, hxj⟩
  -- 由递归定理：`A 0 = K`，`A (n + 1) = A n ∩ B̄(c n i_n, 2^{-n})`，`i_n` 是使它为坏的最小的 `i`。
  let idx : ℕ → Set X → ℕ := fun n B =>
    if h : ∃ i, i < N n ∧ bad (B ∩ closedBall (c n i) ((1 / 2) ^ n)) then Nat.find h else 0
  let A : ℕ → Set X := fun n =>
    Nat.rec (motive := fun _ => Set X) K (fun n B => B ∩ closedBall (c n (idx n B)) ((1 / 2) ^ n)) n
  have hA_succ : ∀ n, A (n + 1) = A n ∩ closedBall (c n (idx n (A n))) ((1 / 2) ^ n) := fun _ => rfl
  -- 每个 `A n` 都是坏的，从而非空。
  have hAbad : ∀ n, A n ⊆ K ∧ bad (A n) := by
    intro n
    induction n with
    | zero => exact ⟨subset_rfl, hno⟩
    | succ n ih =>
      have hex := hsplit n (A n) ih.1 ih.2
      have hidx : idx n (A n) = Nat.find hex := dite_eq_left hex
      refine ⟨by rw [hA_succ]; exact inter_subset_left.trans ih.1, ?_⟩
      rw [hA_succ, hidx]
      exact (Nat.find_spec hex).2
  -- `b n = c n i_n`。
  let b : ℕ → X := fun n => c n (idx n (A n))
  have hAb : ∀ n, A (n + 1) ⊆ closedBall (b n) ((1 / 2) ^ n) := fun n => by
    rw [hA_succ]; exact inter_subset_right
  have hAanti : Antitone A := antitone_nat_of_succ_le fun n => by
    rw [hA_succ]; exact inter_subset_left
  have hp : ∀ n : ℕ, (1 / 2 : ℝ) ^ n = 1 / 2 ^ n := fun n => one_div_pow 2 n
  -- 取 `y ∈ A (n + 2)`，`d(b n, b (n + 1)) ≤ 2^{-n} + 2^{-n-1}`，所以 `(b n)` 是 Cauchy 序列。
  have hdist : ∀ n, dist (b n) (b (n + 1)) ≤ 4 / 2 / 2 ^ n := by
    intro n
    obtain ⟨y, hy⟩ := hbad_ne _ (hAbad (n + 2)).2
    have h1 : dist y (b n) ≤ (1 / 2) ^ n := hAb n (hAanti (show n + 1 ≤ n + 2 by omega) hy)
    have h2 : dist y (b (n + 1)) ≤ (1 / 2) ^ (n + 1) := hAb (n + 1) hy
    rw [hp] at h1 h2
    have h3 : (1 : ℝ) / 2 ^ (n + 1) ≤ 1 / 2 ^ n :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
    have h4 : (4 : ℝ) / 2 / 2 ^ n = 2 * (1 / 2 ^ n) := by ring
    rw [h4]
    calc dist (b n) (b (n + 1)) ≤ dist (b n) y + dist y (b (n + 1)) := dist_triangle _ _ _
      _ ≤ 1 / 2 ^ n + 1 / 2 ^ n := by rw [dist_comm]; linarith
      _ = 2 * (1 / 2 ^ n) := by ring
  obtain ⟨z, hz⟩ := hcomp b (cauchySeq_of_le_geometric_two hdist)
  have hbz : ∀ n, dist (b n) z ≤ 4 * (1 / 2) ^ n := fun n => by
    rw [hp, ← div_eq_mul_one_div]
    exact dist_le_of_le_geometric_two_of_tendsto hdist hz n
  -- 对 `y ∈ A (n + 1)`，`d(y, z) ≤ 5 · 2^{-n}`。
  have hyz : ∀ n, ∀ y ∈ A (n + 1), dist y z ≤ 5 * (1 / 2) ^ n := fun n y hy => by
    have := hAb n hy
    rw [mem_closedBall] at this
    linarith [dist_triangle y (b n) z, hbz n]
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  -- `K` 中有与 `z` 任意近的点，`K` 是闭集，所以 `z ∈ K`。
  have hzK : z ∈ K := by
    refine hK.closure_subset_iff.2 subset_rfl (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨n, hn⟩ := (hpow.eventually (gt_mem_nhds (by positivity : 0 < ε / 5))).exists
    obtain ⟨y, hy⟩ := hbad_ne _ (hAbad (n + 1)).2
    refine ⟨y, (hAbad (n + 1)).1 hy, ?_⟩
    rw [dist_comm]
    linarith [hyz n y hy]
  -- 取 `U j ∋ z` 和 `B(z, r) ⊆ U j`，再取 `n` 使 `5 · 2^{-n} < r`，则 `A (n + 1) ⊆ U j` 不是坏的。
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover hzK)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hUo j) z hj
  obtain ⟨n, hn⟩ := (hpow.eventually (gt_mem_nhds (by positivity : 0 < r / 5))).exists
  apply (hAbad (n + 1)).2
  refine ⟨{j}, fun y hy => ?_⟩
  simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
  exact hball (mem_ball.2 (by linarith [hyz n y hy]))

/-- 定理 22.2：设 `X` 是波兰空间（这里取定了给出拓扑的完备度量），`μ` 是 `X` 的 Borel 集上的
概率测度，则对每个 `ε > 0`，有紧集 `K` 使 `μ(X \ K) ≤ ε`。 -/
theorem exists_isCompact_measure_compl_le {X : Type u} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] (hcomp : IsSeqComplete X) [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ μ Kᶜ ≤ ENNReal.ofReal ε := by
  classical
  -- `μ(X) = 1`，所以 `X` 非空。
  have : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := μ)
    rw [univ_eq_empty_iff.2 h, measure_empty] at h1
    exact zero_ne_one h1
  -- 取定值域稠密的序列 `e`。
  obtain ⟨e, he⟩ := TopologicalSpace.exists_dense_seq X
  -- `δ n = ε 2^{-n-1}`。
  let δ : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ε * 2⁻¹ ^ (n + 1)
  have hδ : ∀ n, 0 < δ n := fun n =>
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 hε).ne' (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))
  -- `U n N = ⋃ k < N, B(e k, 2^{-n})`。
  let U : ℕ → ℕ → Set X := fun n N => ⋃ k < N, ball (e k) ((1 / 2) ^ n)
  have hUopen : ∀ n N, IsOpen (U n N) := fun n N => isOpen_biUnion fun k _ => isOpen_ball
  -- 由稠密性，`⋃ N, U n N = X`。
  have hUunion : ∀ n, ⋃ N, U n N = univ := by
    intro n
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨k, hk⟩ := he.exists_dist_lt x (by positivity : (0 : ℝ) < (1 / 2) ^ n)
    exact mem_iUnion.2 ⟨k + 1, mem_iUnion₂.2 ⟨k, Nat.lt_succ_self k, by rw [mem_ball]; exact hk⟩⟩
  -- 由可数可加性，`μ(U n N)` 随 `N` 增大趋于 `1`：把开球 `B k = B(e k, 2^{-n})` 换成两两不相交的
  -- `B k \ ⋃_{j<k} B j`（Mathlib 的 `disjointed`），它们的测度之和是 `μ(X) = 1`。
  -- `N n` 是使 `μ(U n N) ≥ 1 - ε 2^{-n-1}` 的最小的 `N`。
  have hN : ∀ n, ∃ N, 1 - δ n ≤ μ (U n N) := by
    intro n
    let B : ℕ → Set X := fun k => ball (e k) ((1 / 2) ^ n)
    have hBm : ∀ k, MeasurableSet (B k) := fun k => isOpen_ball.measurableSet
    have hB : ⋃ k, B k = univ := by
      rw [← hUunion n]
      ext x
      simp only [mem_iUnion, U, B]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, k, Nat.lt_succ_self k, hk⟩
      · rintro ⟨N, k, -, hk⟩
        exact ⟨k, hk⟩
    have h1 : ∑' k, μ (disjointed B k) = 1 := by
      rw [← measure_iUnion (disjoint_disjointed B) (MeasurableSet.disjointed hBm),
        iUnion_disjointed, hB, measure_univ]
    have hlt : 1 - δ n < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (hδ n).ne'
    have hlt' : 1 - δ n < ⨆ N, ∑ k ∈ Finset.range N, μ (disjointed B k) := by
      rw [← ENNReal.tsum_eq_iSup_nat, h1]
      exact hlt
    obtain ⟨N, hN⟩ := lt_iSup_iff.1 hlt'
    refine ⟨N, hN.le.trans ?_⟩
    rw [← measure_biUnion_finset ((disjoint_disjointed B).set_pairwise _)
      fun k _ => MeasurableSet.disjointed hBm k]
    refine measure_mono (iUnion₂_subset fun k hk => (disjointed_subset B k).trans ?_)
    exact subset_biUnion_of_mem (u := fun k => ball (e k) ((1 / 2) ^ n)) (Finset.mem_range.1 hk)
  -- 于是 `μ(X \ U n (N n)) = 1 - μ(U n (N n)) ≤ ε 2^{-n-1}`。
  have hNc : ∀ n N, 1 - δ n ≤ μ (U n N) → μ (U n N)ᶜ ≤ δ n := fun n N h => by
    rw [prob_compl_eq_one_sub (hUopen n N).measurableSet, tsub_le_iff_left]
    calc (1 : ℝ≥0∞) ≤ 1 - δ n + δ n := le_tsub_add
      _ ≤ μ (U n N) + δ n := add_le_add h le_rfl
  let Nn : ℕ → ℕ := fun n => Nat.find (hN n)
  -- `K = ⋂ n, ⋃ k < N n, B̄(e k, 2^{-n})`，它是闭集，由引理 22.2 是紧的。
  let K : Set X := ⋂ n, ⋃ k < Nn n, closedBall (e k) ((1 / 2) ^ n)
  have hKc : IsClosed K := isClosed_iInter fun n =>
    (finite_lt_nat (Nn n)).isClosed_biUnion fun k _ => isClosed_closedBall
  have hK : IsCompact K :=
    isCompact_of_finite_nets hcomp hKc Nn (fun _ k => e k) fun n => iInter_subset _ n
  refine ⟨K, hK, ?_⟩
  -- `X \ K ⊆ ⋃ n, X \ U n (N n)`。
  have hsub : Kᶜ ⊆ ⋃ n, (U n (Nn n))ᶜ := by
    intro x hx
    simp only [K, mem_compl_iff, mem_iInter, not_forall] at hx
    obtain ⟨n, hn⟩ := hx
    refine mem_iUnion.2 ⟨n, fun hxU => hn ?_⟩
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hxU
    exact mem_iUnion₂.2 ⟨k, hk, ball_subset_closedBall hxk⟩
  -- `∑ ε 2^{-n-1} = ε`。
  have hsum : ∑' n, δ n = ENNReal.ofReal ε := by
    simp only [δ]
    rw [ENNReal.tsum_mul_left]
    have : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
      simp_rw [pow_succ']
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    rw [this, mul_one]
  calc μ Kᶜ ≤ μ (⋃ n, (U n (Nn n))ᶜ) := measure_mono hsub
    _ ≤ ∑' n, μ (U n (Nn n))ᶜ := measure_iUnion_le _
    _ ≤ ∑' n, δ n := ENNReal.tsum_le_tsum fun n => hNc n _ (Nat.find_spec (hN n))
    _ = ENNReal.ofReal ε := hsum

end AC.Ch22
