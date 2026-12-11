import AC.Ch14.Hats
import AC.Ch41.Coin

/-!
# 帽子猜谜问题与概率直觉（定理 41.6，推论 41.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 戴法、猜法和"只有有限个人猜错"沿用第 14 章：`AC.Ch14.IsGuessing g`、`AC.Ch14.wrongSet g x`。
  `C_n` 是 `rightSet g n`，`D_k = ⋂_{n ≥ k} C_n` 是 `fromSet g k`，`θ_n` 是第 22 章的 `AC.Ch22.flipAt n`。
* 定理 41.6 的条件是 `IsFlipInvariant 𝒮 μ`：`(ℕ → Bool, 𝒮, μ)` 是概率空间（定义 41.1），每个 `θ_n` 把 `𝒮`
  映到 `𝒮` 并且保持 `μ`。证明照正文；第 2 条的级数 `μ(D_k) + ∑ μ(D_{j+1} \ D_j)` 写成 `∑' i, μ (P i)`，
  它是部分和的上确界（Mathlib 的 `ENNReal.tsum_eq_iSup_nat`），部分和由有限可加性等于 `μ(D_J)`。
* 推论 41.2 以可数选择公理为假设，经定理 41.2 用到它。Lean 的陈述对每个只让有限个人猜错的猜法成立
  （`not_lebesgueMeasurable_of_solves`）；正文关于定理 14.2 的猜法的结论是它用于那个猜法的情形。
  `strategy_not_lebesgueMeasurable` 以 `E₀` 的商集的截面为假设，是一个存在命题：第 14 章的存在命题
  `AC.Ch14.exists_guessing_of_transversal` 给出某个只让有限个人猜错的猜法，陈述没有指明是哪一个。
-/

namespace AC.Ch41

open Set MeasureTheory AC.Sec06
open AC.Ch22 (flipAt flipAt_flipAt)
open AC.Ch14 (IsGuessing wrongSet)
open scoped ENNReal

/-! ## 定义 -/

/-- 41.6 节：`C_n = {x | g_n(x) = x(n)}`，第 `n` 号猜对的戴法组成的集合。 -/
def rightSet (g : ℕ → (ℕ → Bool) → Bool) (n : ℕ) : Set (ℕ → Bool) := {x | g n x = x n}

/-- 41.6 节：`D_k = ⋂_{n ≥ k} C_n`，从第 `k` 号起所有人都猜对的戴法组成的集合。 -/
def fromSet (g : ℕ → (ℕ → Bool) → Bool) (k : ℕ) : Set (ℕ → Bool) := ⋂ n ≥ k, rightSet g n

/-- 定理 41.6 的条件：`Σ` 是 `{0,1}^ℕ` 上的 σ-代数，`μ` 是其上的概率测度，对每个 `n` 和每个 `E ∈ Σ` 都有
`θ_n[E] ∈ Σ` 和 `μ(θ_n[E]) = μ(E)`。 -/
def IsFlipInvariant (𝒮 : Set (Set (ℕ → Bool))) (μ : Set (ℕ → Bool) → ℝ≥0∞) : Prop :=
  IsProbabilitySpace 𝒮 μ ∧ ∀ n, ∀ E ∈ 𝒮, flipAt n '' E ∈ 𝒮 ∧ μ (flipAt n '' E) = μ E

/-! ## 测度的有限可加性 -/

/-- 定理 41.6 的证明所用：σ-代数上的测度对两个不相交的集合可加。 -/
theorem measure_union_of_isMeasureOn {X : Type*} {𝒮 : Set (Set X)} (h𝒮 : IsSigmaAlgebra 𝒮)
    {μ : Set X → ℝ≥0∞} (hμ : IsMeasureOn 𝒮 μ) {A B : Set X} (hA : A ∈ 𝒮) (hB : B ∈ 𝒮)
    (hd : Disjoint A B) : μ (A ∪ B) = μ A + μ B := by
  -- `A`、`B`、`∅`、`∅`、… 两两不相交。
  let E : ℕ → Set X := fun k => if k = 0 then A else if k = 1 then B else ∅
  have hE : ∀ k, E k ∈ 𝒮 := fun k => by
    simp only [E]
    split_ifs
    · exact hA
    · exact hB
    · exact h𝒮.1
  have hEd : Pairwise fun i j => Disjoint (E i) (E j) := by
    intro i j hij
    simp only [E]
    split_ifs <;> simp_all [hd.symm]
  have hU : ⋃ k, E k = A ∪ B := by
    ext x
    simp only [mem_iUnion, mem_union, E]
    constructor
    · rintro ⟨k, hk⟩
      split_ifs at hk
      · exact Or.inl hk
      · exact Or.inr hk
      · exact hk.elim
    · rintro (hx | hx)
      · exact ⟨0, by simpa using hx⟩
      · exact ⟨1, by simpa using hx⟩
  rw [← hU, hμ.2 E hE hEd, tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, E]
  · intro k hk
    have : k ≠ 0 ∧ k ≠ 1 := by simp at hk; omega
    simp [E, this.1, this.2, hμ.1]

/-! ## 定理 41.6 -/

/-- 定理 41.6 的证明：`θ_n(x)` 与 `x` 只在第 `n` 项不同，第 `n` 号的猜测不变，对错互换（图 41.3）。 -/
theorem flipAt_mem_rightSet {g : ℕ → (ℕ → Bool) → Bool} (hg : IsGuessing g) (n : ℕ) (x : ℕ → Bool) :
    flipAt n x ∈ rightSet g n ↔ x ∉ rightSet g n := by
  have hgx : g n (flipAt n x) = g n x :=
    hg n _ _ fun m hm => by simp [flipAt, hm]
  simp only [rightSet, mem_ofPred_eq, hgx, flipAt, ite_true]
  cases g n x <;> cases x n <;> decide

/-- 定理 41.6 的证明：`θ_n[C_n]` 恰好是 `C_n` 的补集。 -/
theorem flipAt_image_rightSet {g : ℕ → (ℕ → Bool) → Bool} (hg : IsGuessing g) (n : ℕ) :
    flipAt n '' rightSet g n = (rightSet g n)ᶜ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact fun h => (flipAt_mem_rightSet hg n x).1 h hx
  · intro hy
    refine ⟨flipAt n y, ?_, flipAt_flipAt n y⟩
    exact (flipAt_mem_rightSet hg n y).2 hy

/-- 定理 41.6 第 1 条：设 `Σ`、`μ` 满足定理 41.6 的条件，`(g_n)` 是猜法。如果 `C_n ∈ Σ`，那么
`μ(C_n) = 1/2`；如果 `D_k ∈ Σ`，那么 `μ(D_k) ≤ 1/2`。 -/
theorem measure_rightSet_fromSet {𝒮 : Set (Set (ℕ → Bool))} {μ : Set (ℕ → Bool) → ℝ≥0∞}
    (h : IsFlipInvariant 𝒮 μ) {g : ℕ → (ℕ → Bool) → Bool} (hg : IsGuessing g) :
    (∀ n, rightSet g n ∈ 𝒮 → μ (rightSet g n) = 2⁻¹) ∧
      ∀ k, fromSet g k ∈ 𝒮 → μ (fromSet g k) ≤ 2⁻¹ := by
  obtain ⟨⟨h𝒮, hμ, h1⟩, hθ⟩ := h
  refine ⟨fun n hC => ?_, fun k hD => ?_⟩
  · -- `μ(C_n) = μ(θ_n[C_n]) = 1 - μ(C_n)`。
    have hc := (hθ n _ hC).2
    rw [flipAt_image_rightSet hg] at hc
    have hsum := measure_union_of_isMeasureOn h𝒮 hμ hC (h𝒮.2.1 _ hC) disjoint_compl_right
    rw [union_compl_self, h1, hc, ← two_mul, mul_comm] at hsum
    exact ENNReal.eq_inv_of_mul_eq_one_left hsum.symm
  · -- 取 `m = k`：`θ_k[D_k]` 与 `D_k` 不相交，所以 `2μ(D_k) ≤ 1`。
    obtain ⟨hθD, hμD⟩ := hθ k _ hD
    have hd : Disjoint (fromSet g k) (flipAt k '' fromSet g k) := by
      rw [Set.disjoint_left]
      rintro y hy ⟨x, hx, rfl⟩
      have hxk : x ∈ rightSet g k := mem_iInter₂.1 hx k le_rfl
      have hyk : flipAt k x ∈ rightSet g k := mem_iInter₂.1 hy k le_rfl
      exact (flipAt_mem_rightSet hg k x).1 hyk hxk
    have hsum := measure_union_of_isMeasureOn h𝒮 hμ hD hθD hd
    rw [hμD, ← two_mul, mul_comm] at hsum
    have huniv : (univ : Set (ℕ → Bool)) ∈ 𝒮 := by
      have := h𝒮.2.1 _ h𝒮.1
      rwa [compl_empty] at this
    have hle : μ (fromSet g k ∪ flipAt k '' fromSet g k) ≤ 1 :=
      h1 ▸ Ch20.measure_mono_of_isMeasureOn h𝒮 hμ (Ch20.union_mem_of_isSigmaAlgebra h𝒮 hD hθD)
        huniv (subset_univ _)
    rw [hsum] at hle
    exact ENNReal.le_inv_iff_mul_le.2 hle

/-- 定理 41.6 第 2 条的证明：`D_j` 属于 `Σ`，如果每个 `C_n`（`n ≥ j`）都属于 `Σ`。 -/
theorem fromSet_mem {𝒮 : Set (Set (ℕ → Bool))} (h𝒮 : IsSigmaAlgebra 𝒮) {g : ℕ → (ℕ → Bool) → Bool}
    {j : ℕ} (hC : ∀ n ≥ j, rightSet g n ∈ 𝒮) : fromSet g j ∈ 𝒮 := by
  have he : fromSet g j = (⋃ i, (rightSet g (j + i))ᶜ)ᶜ := by
    ext x
    simp only [fromSet, mem_iInter₂, mem_compl_iff, mem_iUnion, not_exists, not_not]
    constructor
    · intro h i
      exact h (j + i) (by omega)
    · intro h n hn
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
      exact h i
  rw [he]
  exact h𝒮.2.1 _ (h𝒮.2.2 _ fun i => h𝒮.2.1 _ (hC _ (by omega)))

/-- 定理 41.6 第 2 条：设 `Σ`、`μ` 满足定理 41.6 的条件，`(g_n)` 是猜法，对每种戴法都只有有限个囚犯猜错。
则对每个 `k`，有 `n ≥ k` 使 `C_n ∉ Σ`，也有 `j ≥ k` 使 `D_j ∉ Σ`。 -/
theorem exists_not_mem_of_solves {𝒮 : Set (Set (ℕ → Bool))} {μ : Set (ℕ → Bool) → ℝ≥0∞}
    (h : IsFlipInvariant 𝒮 μ) {g : ℕ → (ℕ → Bool) → Bool} (hg : IsGuessing g)
    (hfin : ∀ x, (wrongSet g x).Finite) (k : ℕ) :
    (∃ n ≥ k, rightSet g n ∉ 𝒮) ∧ ∃ j ≥ k, fromSet g j ∉ 𝒮 := by
  have hh := h
  obtain ⟨⟨h𝒮, hμ, h1⟩, -⟩ := h
  -- 先证有 `j ≥ k` 使 `D_j ∉ Σ`：否则 `D_k ⊆ D_{k+1} ⊆ ⋯` 都属于 `Σ`，并集是整个空间。
  have hD : ∃ j ≥ k, fromSet g j ∉ 𝒮 := by
    by_contra hcon
    push Not at hcon
    let Dk : ℕ → Set (ℕ → Bool) := fun i => fromSet g (k + i)
    have hmono : Monotone Dk := fun i i' hii' x hx =>
      mem_iInter₂.2 fun n hn => mem_iInter₂.1 hx n (by omega)
    have hU : ⋃ i, Dk i = univ := by
      refine eq_univ_of_forall fun x => ?_
      -- 猜错的只有有限个人，所以从某一号起都猜对，这一号可以取得不小于 `k`。
      obtain ⟨N, hN⟩ := (hfin x).bddAbove
      refine mem_iUnion.2 ⟨N + 1, mem_iInter₂.2 fun n hn => ?_⟩
      by_contra hx
      have : n ∈ wrongSet g x := hx
      have := hN this
      omega
    have hDk : ∀ i, Dk i ∈ 𝒮 := fun i => hcon (k + i) (by omega)
    -- `P 0 = D_k`，`P (i + 1) = D_{k+i+1} \ D_{k+i}`：两两不相交，并集是整个空间。
    let P : ℕ → Set (ℕ → Bool) := fun i => match i with
      | 0 => Dk 0
      | i + 1 => Dk (i + 1) \ Dk i
    have hPsub : ∀ i, P i ⊆ Dk i := fun i => by
      cases i with
      | zero => exact subset_rfl
      | succ i => exact sdiff_subset
    have hP : ∀ i, P i ∈ 𝒮 := fun i => by
      cases i with
      | zero => exact hDk 0
      | succ i => exact Ch20.diff_mem_of_isSigmaAlgebra h𝒮 (hDk _) (hDk _)
    have hPd : Pairwise fun i j => Disjoint (P i) (P j) := by
      have key : ∀ i j, i < j → Disjoint (P i) (P j) := by
        intro i j hij
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [Set.disjoint_left]
        intro x hxi hxj
        exact hxj.2 (hmono (by omega : i ≤ j) (hPsub i hxi))
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact key i j h
      · exact (key j i h).symm
    have hPU : ⋃ i, P i = univ := by
      classical
      refine eq_univ_of_forall fun x => ?_
      have hx : ∃ i, x ∈ Dk i := mem_iUnion.1 (hU ▸ mem_univ x)
      refine mem_iUnion.2 ⟨Nat.find hx, ?_⟩
      obtain ⟨i, hi⟩ : ∃ i, Nat.find hx = i := ⟨_, rfl⟩
      have hxi : x ∈ Dk i := hi ▸ Nat.find_spec hx
      rw [hi]
      cases i with
      | zero => exact hxi
      | succ i => exact ⟨hxi, Nat.find_min hx (show i < Nat.find hx by omega)⟩
    -- 由有限可加性，前 `n + 1` 项的和是 `μ(D_{k+n})`。
    have hpart : ∀ n, ∑ i ∈ Finset.range (n + 1), μ (P i) = μ (Dk n) := by
      intro n
      induction n with
      | zero => simp [P]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hu : Dk (n + 1) = Dk n ∪ (Dk (n + 1) \ Dk n) :=
          (union_sdiff_cancel (hmono (Nat.le_succ n))).symm
        show μ (Dk n) + μ (Dk (n + 1) \ Dk n) = μ (Dk (n + 1))
        conv_rhs => rw [hu]
        rw [measure_union_of_isMeasureOn h𝒮 hμ (hDk n)
          (Ch20.diff_mem_of_isSigmaAlgebra h𝒮 (hDk _) (hDk _)) disjoint_sdiff_right]
    -- 由可数可加性，`1 = ∑ μ(P i) = lim μ(D_{k+n}) ≤ 1/2`，矛盾。
    have hsum : (1 : ℝ≥0∞) = ∑' i, μ (P i) := by rw [← h1, ← hPU, hμ.2 P hP hPd]
    have hle : ∑' i, μ (P i) ≤ 2⁻¹ := by
      rw [ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun n => ?_
      cases n with
      | zero => simp
      | succ n =>
        rw [hpart n]
        exact (measure_rightSet_fromSet hh hg).2 _ (hDk n)
    rw [← hsum] at hle
    exact absurd hle (by norm_num)
  refine ⟨?_, hD⟩
  -- 如果每个 `C_n`（`n ≥ k`）都属于 `Σ`，那么每个 `D_j`（`j ≥ k`）也属于 `Σ`。
  by_contra hcon
  push Not at hcon
  obtain ⟨j, hj, hjD⟩ := hD
  exact hjD (fromSet_mem h𝒮 fun n hn => hcon n (by omega))

/-! ## 推论 41.2 -/

/-- 推论 41.2 的证明：设可数选择公理成立，定理 41.2 的 `Σ_λ` 和 `λ` 满足定理 41.6 的条件。 -/
theorem coin_isFlipInvariant (hCC : CountableChoice.{0}) : IsFlipInvariant coinSigma coinMeasure :=
  ⟨(coin_probabilitySpace hCC).1, fun n _ hE => coin_flip hCC n hE⟩

/-- 推论 41.2：设可数选择公理成立，`(g_n)` 是猜法，对每种戴法只有有限个人猜错。对 `t ∈ [0,1)`，让第 `k` 号
囚犯戴颜色为 `b(t)(k)` 的帽子。则有无穷多个 `n`，使第 `n` 号猜对的 `t` 组成的集合 `b⁻¹[C_n]` 不是 Lebesgue
可测集。 -/
theorem not_lebesgueMeasurable_of_solves (hCC : CountableChoice.{0}) {g : ℕ → (ℕ → Bool) → Bool}
    (hg : IsGuessing g) (hfin : ∀ x, (wrongSet g x).Finite) :
    {n | ¬ IsLebesgueMeasurable (Ico 0 1 ∩ binExp ⁻¹' rightSet g n)}.Infinite := by
  refine infinite_of_forall_exists_gt fun k => ?_
  obtain ⟨n, hn, hC⟩ := (exists_not_mem_of_solves (coin_isFlipInvariant hCC) hg hfin (k + 1)).1
  exact ⟨n, hC, by omega⟩

/-- 推论 41.2 的存在形式：设可数选择公理成立，`{0,1}^ℕ/E₀` 有截面 `T`。则有一个只让有限个人猜错的猜法，并且有
无穷多个 `n`，使第 `n` 号猜对的 `t ∈ [0,1)` 组成的集合不是 Lebesgue 可测集。 -/
theorem strategy_not_lebesgueMeasurable (hCC : CountableChoice.{0}) {T : Set (ℕ → Bool)}
    (hT : Ch14.IsTransversal Ch14.E0 T) :
    ∃ g : ℕ → (ℕ → Bool) → Bool, IsGuessing g ∧ (∀ x, (wrongSet g x).Finite) ∧
      {n | ¬ IsLebesgueMeasurable (Ico 0 1 ∩ binExp ⁻¹' rightSet g n)}.Infinite := by
  obtain ⟨g, hg, hfin, -⟩ := Ch14.exists_guessing_of_transversal hT
  exact ⟨g, hg, hfin, not_lebesgueMeasurable_of_solves hCC hg hfin⟩

end AC.Ch41
