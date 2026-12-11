import Mathlib.MeasureTheory.Function.Floor
import AC.Ch41.Kolmogorov
import AC.Ch20.Analysis
import AC.Ch22.Baire
import AC.Ch24.OpenGames

/-!
# 可数可加性与可数选择：公平硬币（定理 41.2、41.3）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* `{0,1}^ℕ` 是 `ℕ → Bool`，`1` 写成 `true`。长为 `n` 的 0-1 串是长为 `n` 的 `List Bool`，`N_s` 是第 24 章的
  `AC.Ch24.basicOpen s`，`θ_k` 是第 22 章的 `AC.Ch22.flipAt k`。Borel 集是 `MeasurableSet[borel (ℕ → Bool)]`。
* `b(t)(k) = ⌊2^{k+1} t⌋ - 2⌊2^k t⌋` 是 `digit t k`，`b` 是 `binExp`；`binExp` 对每个实数有定义，正文的
  `b⁻¹[E] ⊆ [0,1)` 写成 `Ico 0 1 ∩ binExp ⁻¹' E`。`Σ_λ` 是 `coinSigma`，`λ` 是 `coinMeasure`；Lebesgue 可测
  和 `m` 是第 0.6 节的 `IsLebesgueMeasurable` 和 `lebesgueOuter`。`j = ∑_{i<n} s(i) 2^{n-1-i}` 是 `bval s`。
* 定理 41.2 以可数选择公理为假设，经第 0.6 节的定理 0.6.7（`lebesgue_sigmaAlgebra_measure`）用于 Lebesgue
  可测集组成的 σ-代数和 `m` 的可数可加性，照正文证明。第 3 条中 `ρ_k` 是 `flipShift k`：它在 `b(t)(k) = 0`
  的点上是平移 `2^{-k-1}`，在其余点上是平移 `-2^{-k-1}`；正文把这两部分各分成 `2^k` 个区间 `I_j`，这里
  直接用这两部分，它们都是 Lebesgue 可测集与 Borel 集之交。
* 定理 41.3 以"`{0,1}^ℕ` 是可数多个可数集的并"为假设，可数是第 0.5 节的 `IsCountable`。单元素集的测度为
  `0` 照正文证明，其余是第 20 章定理 20.14 的论证，引用 `AC.Ch20.measure_univ_eq_zero`。
-/

namespace AC.Ch41

open Set AC.Sec06 MeasureTheory
open AC.Ch22 (flipAt flipAt_flipAt)
open AC.Ch24 (basicOpen)
open scoped ENNReal

/-! ## 二进制展开 -/

/-- 41.2 节：`b(t)(k) = ⌊2^{k+1} t⌋ - 2⌊2^k t⌋`，`t` 的二进制展开的第 `k+1` 位小数。 -/
noncomputable def digit (t : ℝ) (k : ℕ) : ℤ := ⌊2 ^ (k + 1) * t⌋ - 2 * ⌊2 ^ k * t⌋

/-- 41.2 节：`b : [0,1) → {0,1}^ℕ`，`b(t)(k) = 1` 写作 `binExp t k = true`。 -/
noncomputable def binExp (t : ℝ) : ℕ → Bool := fun k => decide (digit t k = 1)

/-- 41.2 节：`⌊2y⌋` 是 `2⌊y⌋` 或 `2⌊y⌋ + 1`。 -/
theorem floor_two_mul (y : ℝ) : ⌊2 * y⌋ = 2 * ⌊y⌋ ∨ ⌊2 * y⌋ = 2 * ⌊y⌋ + 1 := by
  have h1 : 2 * ⌊y⌋ ≤ ⌊2 * y⌋ := Int.le_floor.2 (by push_cast; linarith [Int.floor_le y])
  have h2 : ⌊2 * y⌋ < 2 * ⌊y⌋ + 2 :=
    Int.floor_lt.2 (by push_cast; linarith [Int.lt_floor_add_one y])
  omega

/-- 41.2 节：`b(t)(k)` 是 `0` 或 `1`。 -/
theorem digit_eq (t : ℝ) (k : ℕ) : digit t k = 0 ∨ digit t k = 1 := by
  have := floor_two_mul (2 ^ k * t)
  rw [← mul_assoc, ← pow_succ'] at this
  unfold digit
  omega

/-- 41.2 节：`⌊2^{k+1} t⌋ = 2⌊2^k t⌋ + b(t)(k)`。 -/
theorem floor_succ (t : ℝ) (k : ℕ) : ⌊2 ^ (k + 1) * t⌋ = 2 * ⌊2 ^ k * t⌋ + digit t k := by
  unfold digit
  ring

/-- 41.2 节：`b(t)(k) = a` 当且仅当 `digit t k` 是 `a` 对应的 `0` 或 `1`。 -/
theorem binExp_eq_iff (t : ℝ) (k : ℕ) (a : Bool) : binExp t k = a ↔ digit t k = (a.toNat : ℤ) := by
  rcases digit_eq t k with h | h <;> cases a <;> simp [binExp, h]

/-- 定理 41.2 的证明所用：0-1 串 `s` 对应的自然数 `j = ∑_{i<n} s(i) 2^{n-1-i}`，按 `j(s⌢a) = 2 j(s) + a`
从左到右算出。 -/
def bval (s : List Bool) : ℕ := s.foldl (fun acc d => 2 * acc + d.toNat) 0

/-- 定理 41.2 的证明所用：`j(s⌢a) = 2 j(s) + a`。 -/
theorem bval_concat (s : List Bool) (a : Bool) : bval (s ++ [a]) = 2 * bval s + a.toNat := by
  simp [bval, List.foldl_append]

/-- 定理 41.2 的证明所用：长为 `n` 的串 `s` 满足 `j(s) < 2^n`。 -/
theorem bval_lt (s : List Bool) : bval s < 2 ^ s.length := by
  induction s using List.reverseRecOn with
  | nil => simp [bval]
  | append_singleton s a ih =>
    rw [bval_concat, List.length_append, List.length_singleton, pow_succ]
    have : a.toNat ≤ 1 := Bool.toNat_le a
    omega

/-- 定理 41.2 的证明：对 `t ∈ [0,1)` 和长为 `n` 的串 `s`，`b(t) ∈ N_s` 当且仅当 `⌊2^n t⌋ = j(s)`。正文由
`⌊2^n t⌋ = ∑_{i<n} b(t)(i) 2^{n-1-i}` 得到，这里对 `n` 归纳。 -/
theorem restrict_binExp_eq_iff {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (s : List Bool) :
    Ch14.restrict (binExp t) s.length = s ↔ ⌊2 ^ s.length * t⌋ = bval s := by
  induction s using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul, bval, List.foldl_nil, Nat.cast_zero]
    exact ⟨fun _ => Int.floor_eq_zero_iff.2 ht, fun _ => by simp [Ch14.restrict]⟩
  | append_singleton s a ih =>
    rw [List.length_append, List.length_singleton, Ch14.restrict_succ, List.append_singleton_inj,
      ih, floor_succ, bval_concat, binExp_eq_iff]
    have hd := digit_eq t s.length
    cases a <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> push_cast <;> omega

/-- 定理 41.2 第 2 条的证明：`b⁻¹[N_s] = [j 2^{-n}, (j+1) 2^{-n})`。 -/
theorem Ico_inter_preimage_basicOpen (s : List Bool) :
    Ico (0 : ℝ) 1 ∩ binExp ⁻¹' basicOpen s =
      Ico ((bval s : ℝ) / 2 ^ s.length) ((bval s + 1) / 2 ^ s.length) := by
  have hpos : (0 : ℝ) < 2 ^ s.length := by positivity
  have hlt : (bval s : ℝ) + 1 ≤ 2 ^ s.length := by exact_mod_cast bval_lt s
  ext t
  simp only [mem_inter_iff, mem_preimage, basicOpen, mem_ofPred_eq, mem_Ico]
  constructor
  · rintro ⟨ht, hs⟩
    have hf := Int.floor_eq_iff.1 ((restrict_binExp_eq_iff ht s).1 hs)
    push_cast at hf
    exact ⟨(div_le_iff₀ hpos).2 (by linarith [hf.1]), (lt_div_iff₀ hpos).2 (by linarith [hf.2])⟩
  · rintro ⟨h1, h2⟩
    rw [div_le_iff₀ hpos] at h1
    rw [lt_div_iff₀ hpos] at h2
    have ht : t ∈ Ico (0 : ℝ) 1 := by
      constructor
      · nlinarith [(Nat.cast_nonneg (bval s) : (0 : ℝ) ≤ bval s)]
      · nlinarith
    refine ⟨ht, (restrict_binExp_eq_iff ht s).2 (Int.floor_eq_iff.2 ?_)⟩
    push_cast
    constructor <;> linarith

/-! ## 定理 41.2 -/

/-- 定理 41.2：`Σ_λ`，使 `b⁻¹[E]` 是 Lebesgue 可测集的 `E ⊆ {0,1}^ℕ` 组成的集合。 -/
def coinSigma : Set (Set (ℕ → Bool)) := {E | IsLebesgueMeasurable (Ico 0 1 ∩ binExp ⁻¹' E)}

/-- 定理 41.2：`λ(E) = m(b⁻¹[E])`。 -/
noncomputable def coinMeasure (E : Set (ℕ → Bool)) : ℝ≥0∞ :=
  lebesgueOuter (Ico 0 1 ∩ binExp ⁻¹' E)

/-- 定理 41.2 第 1 条的证明：设可数选择公理成立，`Σ_λ` 是 σ-代数，`λ` 是其上的测度，`λ({0,1}^ℕ) = 1`。 -/
theorem coin_isProbabilitySpace (hCC : CountableChoice.{0}) :
    IsProbabilitySpace coinSigma coinMeasure := by
  obtain ⟨hσ, hB, hμ⟩ := lebesgue_sigmaAlgebra_measure hCC
  have hIco : IsLebesgueMeasurable (Ico (0 : ℝ) 1) := hB _ measurableSet_Ico
  refine ⟨⟨?_, fun E hE => ?_, fun E hE => ?_⟩, ⟨?_, fun E hE hd => ?_⟩, ?_⟩
  · simpa [coinSigma] using hσ.1
  · -- 取原像与取补集交换。
    have : Ico (0 : ℝ) 1 ∩ binExp ⁻¹' Eᶜ = Ico 0 1 \ (Ico 0 1 ∩ binExp ⁻¹' E) := by
      ext t
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_sdiff]
      tauto
    show IsLebesgueMeasurable _
    rw [this]
    exact Ch10.sigma_diff_mem hσ hIco hE
  · -- 取原像与取可数并交换。
    show IsLebesgueMeasurable _
    rw [preimage_iUnion, inter_iUnion]
    exact hσ.2.2 _ hE
  · simpa [coinMeasure] using lebesgueOuter_empty
  · -- 不相交的集合的原像不相交。
    simp only [coinMeasure]
    rw [preimage_iUnion, inter_iUnion]
    refine hμ.2 _ hE fun i j hij => ?_
    exact ((hd hij).preimage binExp).mono inter_subset_right inter_subset_right
  · simp only [coinMeasure, preimage_univ, inter_univ]
    rw [(lebesgueOuter_Ico_Icc zero_le_one).1]
    simp

/-- 定理 41.2 第 2 条：设可数选择公理成立，则对每个长为 `n` 的 0-1 串 `s`，`N_s ∈ Σ_λ`，`λ(N_s) = 2^{-n}`。 -/
theorem coin_basicOpen (hCC : CountableChoice.{0}) (s : List Bool) :
    basicOpen s ∈ coinSigma ∧ coinMeasure (basicOpen s) = 2⁻¹ ^ s.length := by
  have hpos : (0 : ℝ) < 2 ^ s.length := by positivity
  refine ⟨?_, ?_⟩
  · show IsLebesgueMeasurable _
    rw [Ico_inter_preimage_basicOpen]
    exact (lebesgue_sigmaAlgebra_measure hCC).2.1 _ measurableSet_Ico
  · rw [coinMeasure, Ico_inter_preimage_basicOpen,
      (lebesgueOuter_Ico_Icc (div_le_div_of_nonneg_right (by linarith) hpos.le)).1,
      show ((bval s : ℝ) + 1) / 2 ^ s.length - bval s / 2 ^ s.length = (1 / 2) ^ s.length by
        rw [← sub_div, one_div_pow]; ring,
      ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp

/-- 定理 41.2 第 1 条：设可数选择公理成立，则 `Σ_λ` 包含全部 Borel 集，并且 `({0,1}^ℕ, Σ_λ, λ)` 是概率空间。
每个开集是包含于它的那些 `N_s` 的并（第 24 章的 `AC.Ch24.isOpen_iff_basicOpen`），0-1 串只有可数多个。 -/
theorem coin_probabilitySpace (hCC : CountableChoice.{0}) :
    IsProbabilitySpace coinSigma coinMeasure ∧
      ∀ E : Set (ℕ → Bool), MeasurableSet[borel (ℕ → Bool)] E → E ∈ coinSigma := by
  have hP := coin_isProbabilitySpace hCC
  refine ⟨hP, ?_⟩
  -- `Σ_λ` 作为 Mathlib 的 σ-代数。
  let M : MeasurableSpace (ℕ → Bool) :=
    { MeasurableSet' := (· ∈ coinSigma)
      measurableSet_empty := hP.1.1
      measurableSet_compl := hP.1.2.1
      measurableSet_iUnion := hP.1.2.2 }
  have hle : borel (ℕ → Bool) ≤ M := by
    refine MeasurableSpace.generateFrom_le fun U hU => ?_
    have hU' : U = ⋃ s : {s : List Bool // basicOpen s ⊆ U}, basicOpen s.1 := by
      refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun s => s.2)
      obtain ⟨n, hn⟩ := Ch24.isOpen_iff_basicOpen.1 hU x hx
      exact mem_iUnion.2 ⟨⟨_, hn⟩, Ch24.mem_basicOpen_restrict x n⟩
    rw [hU']
    exact MeasurableSet.iUnion (m := M) fun s => (coin_basicOpen hCC s.1).1
  exact fun E hE => hle E hE

/-! ## 定理 41.2 第 3 条：翻转第 `k` 次 -/

/-- 定理 41.2 第 3 条的证明所用：`⌊2^k s⌋ = ⌊2^k t⌋` 时，对每个 `j ≤ k` 都有 `⌊2^j s⌋ = ⌊2^j t⌋`。 -/
theorem floor_eq_of_floor_eq {s t : ℝ} {k : ℕ} (hk : ⌊2 ^ k * s⌋ = ⌊2 ^ k * t⌋) {j : ℕ}
    (hj : j ≤ k) : ⌊2 ^ j * s⌋ = ⌊2 ^ j * t⌋ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  have e : ∀ u : ℝ, 2 ^ j * u = 2 ^ (j + m) * u / ((2 ^ m : ℕ) : ℝ) := fun u => by
    push_cast
    rw [pow_add]
    field_simp
  rw [e s, e t, Int.floor_div_natCast, Int.floor_div_natCast, hk]

/-- 定理 41.2 第 3 条的证明所用：`⌊2^k s⌋ = ⌊2^k t⌋` 时，`s` 与 `t` 的第 `i < k` 位相同。 -/
theorem digit_eq_of_floor_eq {s t : ℝ} {k : ℕ} (hk : ⌊2 ^ k * s⌋ = ⌊2 ^ k * t⌋) {i : ℕ}
    (hi : i < k) : digit s i = digit t i := by
  unfold digit
  rw [floor_eq_of_floor_eq hk (by omega : i + 1 ≤ k), floor_eq_of_floor_eq hk hi.le]

/-- 定理 41.2 第 3 条的证明所用：加上 `2^{-k-1}` 的整数倍不改变第 `i > k` 位。 -/
theorem digit_add_high (t : ℝ) (c : ℤ) {k i : ℕ} (hi : k < i) :
    digit (t + c * (1 / 2) ^ (k + 1)) i = digit t i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hi
  have hp : ∀ n : ℕ, (2 : ℝ) ^ (k + 1 + n) * (1 / 2) ^ (k + 1) = 2 ^ n := fun n => by
    rw [pow_add, mul_comm ((2 : ℝ) ^ (k + 1)), mul_assoc, ← mul_pow]
    norm_num
  have e1 : (2 : ℝ) ^ (k + m + 1) * (t + c * (1 / 2) ^ (k + 1)) =
      2 ^ (k + m + 1) * t + ((c * 2 ^ m : ℤ) : ℝ) := by
    push_cast
    rw [show k + m + 1 = k + 1 + m by ring, mul_add, mul_left_comm, hp]
  have e2 : (2 : ℝ) ^ (k + m + 1 + 1) * (t + c * (1 / 2) ^ (k + 1)) =
      2 ^ (k + m + 1 + 1) * t + ((c * 2 ^ (m + 1) : ℤ) : ℝ) := by
    push_cast
    rw [show k + m + 1 + 1 = k + 1 + (m + 1) by ring, mul_add, mul_left_comm, hp]
  unfold digit
  rw [e1, e2, Int.floor_add_intCast, Int.floor_add_intCast, pow_succ]
  ring

/-- 定理 41.2 第 3 条的证明所用：`b(t)(k) = 0` 时，`⌊2^k (t + 2^{-k-1})⌋ = ⌊2^k t⌋`，并且 `t + 2^{-k-1}`
的第 `k` 位是 `1`。 -/
theorem digit_add_half {t : ℝ} {k : ℕ} (h0 : digit t k = 0) :
    ⌊2 ^ k * (t + (1 / 2) ^ (k + 1))⌋ = ⌊2 ^ k * t⌋ ∧ digit (t + (1 / 2) ^ (k + 1)) k = 1 := by
  set y := 2 ^ k * t with hy
  have e1 : (2 : ℝ) ^ k * (t + (1 / 2) ^ (k + 1)) = y + 1 / 2 := by
    rw [hy, mul_add, pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  have e2 : (2 : ℝ) ^ (k + 1) * (t + (1 / 2) ^ (k + 1)) = 2 * y + ((1 : ℤ) : ℝ) := by
    rw [hy, mul_add, ← mul_pow]
    push_cast
    ring_nf
  have hf : ⌊2 ^ (k + 1) * t⌋ = 2 * ⌊y⌋ := by rw [floor_succ, h0, add_zero]
  have h2y : ⌊2 * y⌋ = 2 * ⌊y⌋ := by rw [hy, ← mul_assoc, ← pow_succ']; exact hf
  have hlt : 2 * y < 2 * ⌊y⌋ + 1 := by
    have := Int.lt_floor_add_one (2 * y)
    rw [h2y] at this
    push_cast at this
    exact this
  have hk : ⌊y + 1 / 2⌋ = ⌊y⌋ :=
    Int.floor_eq_iff.2 ⟨by linarith [Int.floor_le y], by linarith⟩
  refine ⟨by rw [e1, hk], ?_⟩
  unfold digit
  rw [e1, e2, Int.floor_add_intCast, hk, h2y]
  ring

/-- 定理 41.2 第 3 条的证明所用：`b(t)(k) = 1` 时，`⌊2^k (t - 2^{-k-1})⌋ = ⌊2^k t⌋`，并且 `t - 2^{-k-1}`
的第 `k` 位是 `0`。 -/
theorem digit_sub_half {t : ℝ} {k : ℕ} (h1 : digit t k = 1) :
    ⌊2 ^ k * (t + -(1 / 2) ^ (k + 1))⌋ = ⌊2 ^ k * t⌋ ∧ digit (t + -(1 / 2) ^ (k + 1)) k = 0 := by
  set y := 2 ^ k * t with hy
  have e1 : (2 : ℝ) ^ k * (t + -(1 / 2) ^ (k + 1)) = y - 1 / 2 := by
    rw [hy, mul_add, pow_succ, mul_neg, ← mul_assoc, ← mul_pow]
    norm_num
    ring
  have e2 : (2 : ℝ) ^ (k + 1) * (t + -(1 / 2) ^ (k + 1)) = 2 * y + ((-1 : ℤ) : ℝ) := by
    rw [hy, mul_add, mul_neg, ← mul_pow]
    push_cast
    ring_nf
  have hf : ⌊2 ^ (k + 1) * t⌋ = 2 * ⌊y⌋ + 1 := by rw [floor_succ, h1]
  have h2y : ⌊2 * y⌋ = 2 * ⌊y⌋ + 1 := by rw [hy, ← mul_assoc, ← pow_succ']; exact hf
  have hge : 2 * ⌊y⌋ + 1 ≤ 2 * y := by
    have := Int.floor_le (2 * y)
    rw [h2y] at this
    push_cast at this
    exact this
  have hk : ⌊y - 1 / 2⌋ = ⌊y⌋ :=
    Int.floor_eq_iff.2 ⟨by linarith, by linarith [Int.lt_floor_add_one y]⟩
  refine ⟨by rw [e1, hk], ?_⟩
  unfold digit
  rw [e1, e2, Int.floor_add_intCast, hk, h2y]
  ring

/-- 定理 41.2 第 3 条的证明：`ρ_k(t) = t + 2^{-k-1}`（`b(t)(k) = 0` 时），`ρ_k(t) = t - 2^{-k-1}`（否则）。 -/
noncomputable def flipShift (k : ℕ) (t : ℝ) : ℝ :=
  if digit t k = 0 then t + (1 / 2) ^ (k + 1) else t + -(1 / 2) ^ (k + 1)

/-- 定理 41.2 第 3 条的证明：`b(ρ_k(t)) = θ_k(b(t))`，加减 `2^{-k-1}` 只改变第 `k` 位。 -/
theorem binExp_flipShift (k : ℕ) (t : ℝ) : binExp (flipShift k t) = flipAt k (binExp t) := by
  funext i
  rcases digit_eq t k with h0 | h1
  · obtain ⟨hfl, hdk⟩ := digit_add_half h0
    simp only [flipShift, h0, ite_true, flipAt]
    rcases lt_trichotomy i k with hik | rfl | hik
    · simp only [hik.ne, ite_false, binExp, digit_eq_of_floor_eq hfl hik]
    · simp only [ite_true, binExp]
      rw [hdk, h0]
      decide
    · simp only [hik.ne', ite_false, binExp]
      rw [show t + (1 / 2) ^ (k + 1) = t + ((1 : ℤ) : ℝ) * (1 / 2) ^ (k + 1) by push_cast; ring,
        digit_add_high t 1 hik]
  · have hne : digit t k ≠ 0 := by rw [h1]; norm_num
    obtain ⟨hfl, hdk⟩ := digit_sub_half h1
    simp only [flipShift, hne, ite_false, flipAt]
    rcases lt_trichotomy i k with hik | rfl | hik
    · simp only [hik.ne, ite_false, binExp, digit_eq_of_floor_eq hfl hik]
    · simp only [ite_true, binExp]
      rw [hdk, h1]
      decide
    · simp only [hik.ne', ite_false, binExp]
      rw [show t + -(1 / 2) ^ (k + 1) = t + ((-1 : ℤ) : ℝ) * (1 / 2) ^ (k + 1) by push_cast; ring,
        digit_add_high t (-1) hik]

/-- 定理 41.2 第 3 条的证明：`ρ_k` 把 `[0,1)` 映到自身。第 `k` 位是 `0` 时加上 `2^{-k-1}` 不产生进位，
第 `k` 位是 `1` 时减去 `2^{-k-1}` 不产生借位。 -/
theorem flipShift_mem {k : ℕ} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : flipShift k t ∈ Ico (0 : ℝ) 1 := by
  have hh : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
  have hP : (2 : ℝ) ^ (k + 1) * (1 / 2) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
  have hP0 : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  -- `N = ⌊2^{k+1} t⌋ < 2^{k+1}`。
  have hN : ⌊2 ^ (k + 1) * t⌋ < (2 : ℤ) ^ (k + 1) := by
    rw [Int.floor_lt]
    push_cast
    nlinarith [ht.2]
  have hNlt := Int.lt_floor_add_one (2 ^ (k + 1) * t)
  have hNle := Int.floor_le (2 ^ (k + 1) * t)
  have hfs := floor_succ t k
  set N := ⌊2 ^ (k + 1) * t⌋ with hNdef
  set M := ⌊2 ^ k * t⌋ with hMdef
  have hN' : N < (2 : ℤ) ^ k * 2 := by rw [← pow_succ]; exact hN
  unfold flipShift
  rcases digit_eq t k with h0 | h1
  · simp only [h0, ↓reduceIte]
    -- `N = 2⌊2^k t⌋` 是偶数，所以 `N ≤ 2^{k+1} - 2`。
    have hN2 : N + 2 ≤ (2 : ℤ) ^ k * 2 := by omega
    have hN2' : (N : ℝ) + 2 ≤ 2 ^ (k + 1) := by
      rw [pow_succ]; exact_mod_cast hN2
    refine ⟨by linarith [ht.1], ?_⟩
    by_contra hge
    push Not at hge
    have := mul_le_mul_of_nonneg_left hge hP0.le
    rw [mul_add, hP, mul_one] at this
    linarith
  · simp only [h1, one_ne_zero, ↓reduceIte]
    -- `N = 2⌊2^k t⌋ + 1 ≥ 1`，所以 `t ≥ 2^{-k-1}`。
    have hN1 : (1 : ℤ) ≤ N := by
      have : 0 ≤ M := Int.floor_nonneg.2 (by have := ht.1; positivity)
      omega
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    refine ⟨?_, by linarith [ht.2]⟩
    by_contra hlt
    push Not at hlt
    have := mul_lt_mul_of_pos_left hlt hP0
    rw [mul_add, mul_neg, hP, mul_zero] at this
    linarith

/-- 定理 41.2 第 3 条的证明：`ρ_k` 是自己的逆映射。 -/
theorem flipShift_flipShift (k : ℕ) (t : ℝ) : flipShift k (flipShift k t) = t := by
  rcases digit_eq t k with h0 | h1
  · have hd := (digit_add_half h0).2
    simp only [flipShift, h0, ite_true, hd]
    norm_num
  · have hd := (digit_sub_half h1).2
    have hne : digit t k ≠ 0 := by rw [h1]; norm_num
    simp only [flipShift, hne, ite_false, hd, ite_true]
    ring

/-- 定理 41.2 第 3 条的证明：`b⁻¹[θ_k[E]] = ρ_k[b⁻¹[E]]`。 -/
theorem preimage_flip_eq (k : ℕ) (E : Set (ℕ → Bool)) :
    Ico (0 : ℝ) 1 ∩ binExp ⁻¹' (flipAt k '' E) = flipShift k '' (Ico 0 1 ∩ binExp ⁻¹' E) := by
  ext t
  constructor
  · rintro ⟨ht, x, hx, hxt⟩
    refine ⟨flipShift k t, ⟨flipShift_mem ht, ?_⟩, flipShift_flipShift k t⟩
    show binExp (flipShift k t) ∈ E
    rw [binExp_flipShift, ← hxt, flipAt_flipAt]
    exact hx
  · rintro ⟨s, ⟨hs, hsE⟩, rfl⟩
    exact ⟨flipShift_mem hs, binExp s, hsE, (binExp_flipShift k s).symm⟩

/-- 定理 41.2 第 3 条的证明：`b(t)(k) = 0` 的 `t` 组成 Borel 集。 -/
theorem measurableSet_digit_eq_zero (k : ℕ) : MeasurableSet {t : ℝ | digit t k = 0} := by
  have hm : Measurable fun t : ℝ => digit t k := by
    have h1 : Measurable fun t : ℝ => (⌊2 ^ (k + 1) * t⌋, ⌊2 ^ k * t⌋) :=
      (Int.measurable_floor.comp (measurable_const_mul _)).prodMk
        (Int.measurable_floor.comp (measurable_const_mul _))
    exact (measurable_of_countable fun p : ℤ × ℤ => p.1 - 2 * p.2).comp h1
  exact hm (measurableSet_singleton 0)

/-- 定理 41.2 第 3 条：设可数选择公理成立，则对每个 `k` 和每个 `E ∈ Σ_λ`，`θ_k[E] ∈ Σ_λ`，并且
`λ(θ_k[E]) = λ(E)`。 -/
theorem coin_flip (hCC : CountableChoice.{0}) (k : ℕ) {E : Set (ℕ → Bool)} (hE : E ∈ coinSigma) :
    flipAt k '' E ∈ coinSigma ∧ coinMeasure (flipAt k '' E) = coinMeasure E := by
  have hL := Ch10.lebesgue_solvesMeasureProblem hCC
  have hB := (lebesgue_sigmaAlgebra_measure hCC).2.1
  set A := Ico (0 : ℝ) 1 ∩ binExp ⁻¹' E with hAdef
  have hA : IsLebesgueMeasurable A := hE
  set h : ℝ := (1 / 2) ^ (k + 1)
  -- `Z`：第 `k` 位是 `0` 的点。`ρ_k` 在 `A ∩ Z` 上是平移 `h`，在 `A \ Z` 上是平移 `-h`。
  set Z := {t : ℝ | digit t k = 0}
  have hZ : IsLebesgueMeasurable Z := hB _ (measurableSet_digit_eq_zero k)
  have hA0 : IsLebesgueMeasurable (A ∩ Z) := Ch10.sigma_inter_mem hL.1 hA hZ
  have hA1 : IsLebesgueMeasurable (A \ Z) := Ch10.sigma_diff_mem hL.1 hA hZ
  obtain ⟨hT0, hm0⟩ := isLebesgueMeasurable_translate hA0 h
  obtain ⟨hT1, hm1⟩ := isLebesgueMeasurable_translate hA1 (-h)
  have himg : flipShift k '' A = (· + h) '' (A ∩ Z) ∪ (· + -h) '' (A \ Z) := by
    ext y
    constructor
    · rintro ⟨t, htA, rfl⟩
      by_cases ht : digit t k = 0
      · exact Or.inl ⟨t, ⟨htA, ht⟩, by simp [flipShift, ht, h]⟩
      · exact Or.inr ⟨t, ⟨htA, ht⟩, by simp [flipShift, ht, h]⟩
    · rintro (⟨t, ⟨htA, ht⟩, rfl⟩ | ⟨t, ⟨htA, ht⟩, rfl⟩)
      · exact ⟨t, htA, by simp [flipShift, ht.out, h]⟩
      · exact ⟨t, htA, by simp [flipShift, show ¬ digit t k = 0 from ht, h]⟩
  -- 两部分不相交：前者的点第 `k` 位是 `1`，后者的点第 `k` 位是 `0`。
  have hd : Disjoint ((· + h) '' (A ∩ Z)) ((· + -h) '' (A \ Z)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ⟨-, ht⟩, rfl⟩ ⟨s, ⟨-, hs⟩, hst⟩
    have hs1 : digit s k = 1 := (digit_eq s k).resolve_left hs
    have e1 := (digit_add_half (show digit t k = 0 from ht)).2
    have e2 := (digit_sub_half hs1).2
    simp only at hst
    rw [hst] at e2
    rw [e1] at e2
    exact one_ne_zero e2
  have hAZ : A = (A ∩ Z) ∪ (A \ Z) := (inter_union_sdiff A Z).symm
  have hd' : Disjoint (A ∩ Z) (A \ Z) := disjoint_sdiff_inter.symm
  have hpre : Ico (0 : ℝ) 1 ∩ binExp ⁻¹' (flipAt k '' E) =
      (· + h) '' (A ∩ Z) ∪ (· + -h) '' (A \ Z) := by
    rw [preimage_flip_eq, ← himg]
  refine ⟨?_, ?_⟩
  · show IsLebesgueMeasurable _
    rw [hpre]
    exact Ch10.sigma_union_mem hL.1 hT0 hT1
  · rw [coinMeasure, hpre, Ch10.measure_union hL.1 hL.2.1 hT0 hT1 hd, hm0, hm1, coinMeasure, ← hAdef,
      ← Ch10.measure_union hL.1 hL.2.1 hA0 hA1 hd', ← hAZ]

/-! ## 定理 41.3 -/

/-- 定理 41.3：设 `{0,1}^ℕ` 是可数多个可数集的并。则不存在定义在 `{0,1}^ℕ` 的全体 Borel 集上的概率测度
`λ`，使每个长为 `n` 的 0-1 串 `s` 都满足 `λ(N_s) = 2^{-n}`。 -/
theorem not_exists_fairCoin
    (hA : ∃ A : ℕ → Set (ℕ → Bool), (∀ n, Sec05.IsCountable (A n)) ∧ ⋃ n, A n = univ) :
    ¬ ∃ lam : Set (ℕ → Bool) → ℝ≥0∞,
      IsMeasureOn {E | MeasurableSet[borel (ℕ → Bool)] E} lam ∧ lam univ = 1 ∧
        ∀ s : List Bool, lam (basicOpen s) = 2⁻¹ ^ s.length := by
  rintro ⟨lam, hμ, h1, hN⟩
  obtain ⟨A, hAc, hAU⟩ := hA
  let _ : MeasurableSpace (ℕ → Bool) := borel _
  have _ : BorelSpace (ℕ → Bool) := ⟨rfl⟩
  have hσ : IsSigmaAlgebra {E : Set (ℕ → Bool) | MeasurableSet E} := by
    refine ⟨?_, fun E hE => ?_, fun E hE => ?_⟩
    · show MeasurableSet (∅ : Set (ℕ → Bool))
      exact MeasurableSet.empty
    · have hE' : MeasurableSet E := hE
      exact hE'.compl
    · have hE' : ∀ n, MeasurableSet (E n) := hE
      exact MeasurableSet.iUnion hE'
  -- 单元素集是闭集，即各个开集 `N_{x↾n}` 的交，从而是 Borel 集；`{x} ⊆ N_{x↾n}`，所以 `λ({x}) ≤ 2^{-n}`，
  -- 即 `λ({x}) = 0`。
  have hsing : ∀ x : ℕ → Bool, ({x} : Set (ℕ → Bool)) ∈ {E : Set (ℕ → Bool) | MeasurableSet E} := by
    intro x
    have hx : ({x} : Set (ℕ → Bool)) = ⋂ n, PiNat.cylinder x n := by
      ext y
      simp only [mem_singleton_iff, mem_iInter, PiNat.mem_cylinder_iff]
      constructor
      · rintro rfl n i _
        rfl
      · intro h
        funext i
        exact h (i + 1) i (Nat.lt_succ_self i)
    show MeasurableSet ({x} : Set (ℕ → Bool))
    rw [hx]
    exact MeasurableSet.iInter fun n => (PiNat.isOpen_cylinder _ x n).measurableSet
  have h0 : ∀ x : ℕ → Bool, lam {x} = 0 := by
    intro x
    have hle : ∀ n, lam {x} ≤ 2⁻¹ ^ n := by
      intro n
      have hopen : MeasurableSet (basicOpen (Ch14.restrict x n)) := by
        rw [Ch24.basicOpen_restrict]
        exact (PiNat.isOpen_cylinder _ x n).measurableSet
      have := Ch20.measure_mono_of_isMeasureOn hσ hμ (hsing x) hopen
        (singleton_subset_iff.2 (Ch24.mem_basicOpen_restrict x n))
      rwa [hN, Ch14.length_restrict] at this
    refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.inv_lt_one.2 (by norm_num))) hle) zero_le
  -- 其余是定理 20.14 的论证：`λ` 在整个空间上的值是 `0`。
  have := Ch20.measure_univ_eq_zero A hAc hAU hσ hsing hμ h0
  rw [h1] at this
  exact one_ne_zero this

end AC.Ch41
