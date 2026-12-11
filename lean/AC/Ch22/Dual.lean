import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecificLimits.Basic
import AC.Defs
import AC.Ch07.Principles
import AC.Ch07.Consequences
import AC.Ch09.HahnBanach
import AC.Ch09.BanachLimit
import AC.Ch09.ClosedGraph
import AC.Ch22.Additive

/-!
# `ℓ^∞` 的对偶空间（推论 22.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

`ℓ^∞` 与第 9 章一样写成 `ℕ →ᵇ ℝ`；`ℓ¹` 的元素是满足 `Summable (fun n => |a n|)` 的序列 `a`，
`‖a‖₁ = ∑' n, |a n|`；`φ_a` 是 `phi a ha`。`χ_A` 是 `indicatorSeq A`，`e n = χ_{n}`。
`c₀` 是子空间 `c0`，商空间是 Mathlib 的 `(ℕ →ᵇ ℝ) ⧸ c0`，范数是 `inf {‖x - z‖ : z ∈ c₀}`。
Banach 极限是第 9 章的 `AC.Ch09.IsBanachLimit`，Hahn–Banach 定理是第 7 章的 `AC.Ch07.HahnBanach`。

* 定理 22.4 在 `AC.Ch22.Additive` 中（`finitelyAdditive_of_cantorBaire`）。
* 推论 22.1 按正文的证明。第 1 条的 `‖φ_a‖ = ‖a‖₁` 不用条件；其余部分由定理 22.4 得到。
  商空间的完备性引用第 9 章的 `AC.Ch09.completeSpace_quotient_of_countableChoice`。
* `not_cantorBaire`：推论 22.1 之后的说明，在 `AC` 中 22.5 节的条件不成立。
-/

namespace AC.Ch22

open Set Filter Topology BoundedContinuousFunction

/-! ### `ℓ^∞` 中的特征函数与 `φ_a` -/

/-- 22.5 节：`A ⊆ ℕ` 的特征函数 `χ_A`，作为 `ℓ^∞` 的元素。 -/
noncomputable def indicatorSeq (A : Set ℕ) : ℕ →ᵇ ℝ :=
  ofNormedAddCommGroupDiscrete (A.indicator fun _ => 1) 1 fun n => by
    by_cases h : n ∈ A <;> simp [h]

/-- 22.5 节：`χ_A n` 在 `n ∈ A` 时是 `1`，否则是 `0`。 -/
theorem indicatorSeq_apply (A : Set ℕ) (n : ℕ) : indicatorSeq A n = A.indicator (fun _ => 1) n :=
  rfl

/-- 推论 22.1 的证明：`A`、`B` 不相交时 `χ_{A ∪ B} = χ_A + χ_B`。 -/
theorem indicatorSeq_union {A B : Set ℕ} (h : Disjoint A B) :
    indicatorSeq (A ∪ B) = indicatorSeq A + indicatorSeq B := by
  ext n
  simp only [coe_add, Pi.add_apply, indicatorSeq_apply]
  rw [indicator_union_of_disjoint h]

/-- 推论 22.1 第 1 条的证明：`a ∈ ℓ¹`，`x ∈ ℓ^∞`，则 `|a n x n| ≤ |a n| ‖x‖`。 -/
theorem norm_mul_le (a : ℕ → ℝ) (x : ℕ →ᵇ ℝ) (n : ℕ) : ‖a n * x n‖ ≤ |a n| * ‖x‖ := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm ▸ norm_coe_le_norm x n) (abs_nonneg _)

/-- 推论 22.1 第 1 条的证明：`a ∈ ℓ¹`，`x ∈ ℓ^∞`，则 `∑ |a n x n|` 收敛。 -/
theorem summable_norm_mul (a : ℕ → ℝ) (ha : Summable fun n => |a n|) (x : ℕ →ᵇ ℝ) :
    Summable fun n => ‖a n * x n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_mul_le a x) (ha.mul_right ‖x‖)

/-- 推论 22.1 第 1 条的证明：`a ∈ ℓ¹`，`x ∈ ℓ^∞`，则 `∑ a n x n` 绝对收敛。 -/
theorem summable_mul (a : ℕ → ℝ) (ha : Summable fun n => |a n|) (x : ℕ →ᵇ ℝ) :
    Summable fun n => a n * x n :=
  (summable_norm_mul a ha x).of_norm

/-- 推论 22.1 第 1 条：`a ∈ ℓ¹` 给出 `ℓ^∞` 上的有界线性泛函 `φ_a x = ∑ a n x n`，
`|φ_a x| ≤ ‖a‖₁ ‖x‖`。 -/
noncomputable def phi (a : ℕ → ℝ) (ha : Summable fun n => |a n|) : (ℕ →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' n, a n * x n
      map_add' := fun x y => by
        simp only [coe_add, Pi.add_apply, mul_add]
        exact (summable_mul a ha x).tsum_add (summable_mul a ha y)
      map_smul' := fun c x => by
        simp only [coe_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm (a _) c]
        exact tsum_mul_left }
    (∑' n, |a n|) fun x => by
      show ‖∑' n, a n * x n‖ ≤ (∑' n, |a n|) * ‖x‖
      calc ‖∑' n, a n * x n‖ ≤ ∑' n, ‖a n * x n‖ :=
            norm_tsum_le_tsum_norm (summable_norm_mul a ha x)
        _ ≤ ∑' n, |a n| * ‖x‖ :=
            Summable.tsum_le_tsum (norm_mul_le a x) (summable_norm_mul a ha x) (ha.mul_right _)
        _ = (∑' n, |a n|) * ‖x‖ := tsum_mul_right

/-- 推论 22.1 第 1 条：`φ_a x = ∑ a n x n`。 -/
theorem phi_apply (a : ℕ → ℝ) (ha : Summable fun n => |a n|) (x : ℕ →ᵇ ℝ) :
    phi a ha x = ∑' n, a n * x n :=
  rfl

/-- 推论 22.1 第 1 条（在 ZF 中成立的部分）：对 `a ∈ ℓ¹`，`‖φ_a‖ = ‖a‖₁`。 -/
theorem norm_phi (a : ℕ → ℝ) (ha : Summable fun n => |a n|) : ‖phi a ha‖ = ∑' n, |a n| := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (tsum_nonneg fun n => abs_nonneg _) _) ?_
  -- 对每个 `N`，取 `x n` 为 `a n` 的符号（`n < N`），其余为 `0`，则 `φ_a x = ∑_{n<N} |a n|`。
  refine Real.tsum_le_of_sum_range_le (fun n => abs_nonneg _) fun N => ?_
  let s : ℕ → ℝ := fun n => if n < N then (if 0 ≤ a n then 1 else -1) else 0
  have hs : ∀ n, ‖s n‖ ≤ 1 := fun n => by
    simp only [s]
    split_ifs <;> simp
  let x : ℕ →ᵇ ℝ := ofNormedAddCommGroupDiscrete s 1 hs
  have hx : ‖x‖ ≤ 1 := (norm_le zero_le_one).2 hs
  have hval : phi a ha x = ∑ n ∈ Finset.range N, |a n| := by
    rw [phi_apply, tsum_eq_sum (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n < N := Finset.mem_range.1 hn
      show a n * s n = |a n|
      simp only [s, hn', ↓reduceIte]
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (not_le.1 h)]
    · intro n hn
      have hn' : ¬ n < N := fun h => hn (Finset.mem_range.2 h)
      show a n * s n = 0
      simp [s, hn']
  calc ∑ n ∈ Finset.range N, |a n| = phi a ha x := hval.symm
    _ ≤ ‖phi a ha x‖ := le_abs_self _
    _ ≤ ‖phi a ha‖ * ‖x‖ := (phi a ha).le_opNorm x
    _ ≤ ‖phi a ha‖ * 1 := mul_le_mul_of_nonneg_left hx (phi a ha).opNorm_nonneg
    _ = ‖phi a ha‖ := mul_one _

/-- 推论 22.1 第 1 条的证明：`φ_a (χ_A) = ∑_{n ∈ A} a n`。 -/
theorem phi_indicatorSeq (a : ℕ → ℝ) (ha : Summable fun n => |a n|) (A : Set ℕ) :
    phi a ha (indicatorSeq A) = ∑' n, A.indicator a n := by
  rw [phi_apply]
  refine tsum_congr fun n => ?_
  rw [indicatorSeq_apply]
  by_cases h : n ∈ A <;> simp [h]

/-- 推论 22.1 第 1 条的证明：在每个 `χ_A` 上取 `0` 的有界线性泛函 `ψ` 是 `0`。`x` 与只取有限
多个值的序列 `x^{(k)}`，`x^{(k)}_n = ⌊k x_n⌋ / k`，相差不超过 `1/k`，而 `x^{(k)}` 是有限多个
`χ_A` 的线性组合。 -/
theorem eq_zero_of_indicatorSeq (ψ : (ℕ →ᵇ ℝ) →L[ℝ] ℝ) (h : ∀ A, ψ (indicatorSeq A) = 0)
    (x : ℕ →ᵇ ℝ) : ψ x = 0 := by
  have hk : ∀ k : ℕ, 0 < k → |ψ x| ≤ ‖ψ‖ / k := by
    intro k hk
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
    -- `A j = {n : ⌊k x n⌋ = j}`，`|⌊k x n⌋| ≤ M`。
    let A : ℤ → Set ℕ := fun j => {n | ⌊(k : ℝ) * x n⌋ = j}
    let M : ℤ := ⌈(k : ℝ) * ‖x‖⌉ + 1
    let xk : ℕ →ᵇ ℝ := ∑ j ∈ Finset.Icc (-M) M, ((j : ℝ) / k) • indicatorSeq (A j)
    have hxk : ∀ n, xk n = ⌊(k : ℝ) * x n⌋ / k := by
      intro n
      have hxn : |x n| ≤ ‖x‖ := (Real.norm_eq_abs _).symm ▸ norm_coe_le_norm x n
      have hmem : ⌊(k : ℝ) * x n⌋ ∈ Finset.Icc (-M) M := by
        rw [Finset.mem_Icc]
        have h1 : (k : ℝ) * x n ≤ k * ‖x‖ := mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans hxn)
          hkpos.le
        have h2 : -((k : ℝ) * ‖x‖) ≤ k * x n := by
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_le_of_abs_le hxn) hkpos.le
        have h3 : (k : ℝ) * ‖x‖ ≤ ⌈(k : ℝ) * ‖x‖⌉ := Int.le_ceil _
        constructor
        · have h4 : ((-M : ℤ) : ℝ) < ⌊(k : ℝ) * x n⌋ + 1 := by
            have := Int.lt_floor_add_one ((k : ℝ) * x n)
            push_cast [M]
            linarith
          exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast h4)
        · have h4 : (⌊(k : ℝ) * x n⌋ : ℝ) ≤ M := by
            have := Int.floor_le ((k : ℝ) * x n)
            push_cast [M]
            linarith
          exact_mod_cast h4
      simp only [xk, BoundedContinuousFunction.sum_apply, coe_smul, smul_eq_mul, indicatorSeq_apply]
      rw [Finset.sum_eq_single ⌊(k : ℝ) * x n⌋]
      · have : n ∈ A ⌊(k : ℝ) * x n⌋ := rfl
        simp [this]
      · intro j _ hj
        have : n ∉ A j := fun hn => hj hn.symm
        simp [this]
      · intro hnot
        exact absurd hmem hnot
    -- `ψ x^{(k)} = 0`。
    have hψxk : ψ xk = 0 := by
      simp only [xk, map_sum, map_smul, h, smul_zero, Finset.sum_const_zero]
    -- `‖x - x^{(k)}‖ ≤ 1/k`。
    have hdist : ‖x - xk‖ ≤ 1 / k := by
      refine (norm_le (by positivity)).2 fun n => ?_
      rw [coe_sub, Pi.sub_apply, hxk, Real.norm_eq_abs, abs_le]
      have h1 := Int.floor_le ((k : ℝ) * x n)
      have h2 := Int.lt_floor_add_one ((k : ℝ) * x n)
      have e : x n - ⌊(k : ℝ) * x n⌋ / k = ((k : ℝ) * x n - ⌊(k : ℝ) * x n⌋) / k := by
        field_simp
      rw [e]
      constructor
      · have : 0 ≤ ((k : ℝ) * x n - ⌊(k : ℝ) * x n⌋) / k := div_nonneg (by linarith) hkpos.le
        have : 0 ≤ 1 / (k : ℝ) := by positivity
        linarith
      · exact div_le_div_of_nonneg_right (by linarith) hkpos.le
    calc |ψ x| = |ψ (x - xk)| := by rw [map_sub, hψxk, sub_zero]
      _ = ‖ψ (x - xk)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ψ‖ * ‖x - xk‖ := ψ.le_opNorm _
      _ ≤ ‖ψ‖ * (1 / k) := mul_le_mul_of_nonneg_left hdist ψ.opNorm_nonneg
      _ = ‖ψ‖ / k := by ring
  -- 令 `k` 增大，`ψ x = 0`。
  by_contra hne
  have hpos : 0 < |ψ x| := abs_pos.2 hne
  obtain ⟨k, hk'⟩ := exists_nat_gt (‖ψ‖ / |ψ x|)
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg ψ.opNorm_nonneg hpos.le) hk'
    exact_mod_cast this
  have h1 := hk k hk0
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  rw [div_lt_iff₀ hpos] at hk'
  rw [le_div_iff₀ hkpos] at h1
  linarith

/-! ### 推论 22.1 -/

/-- 推论 22.1 第 1 条：设可数选择公理成立，`{0,1}^ℕ` 的每个子集都有 Baire 性质，则 `ℓ^∞` 上的
每个有界线性泛函 `φ` 都是某个 `φ_a`，`a ∈ ℓ¹`。由定理 22.4 得到。 -/
theorem exists_phi_eq_of_cantorBaire (hCC : CountableChoice.{0}) (hBP : CantorBaire)
    (φ : (ℕ →ᵇ ℝ) →L[ℝ] ℝ) :
    ∃ (a : ℕ → ℝ) (ha : Summable fun n => |a n|), φ = phi a ha := by
  -- `ν A = φ (χ_A)` 有限可加。
  let ν : Set ℕ → ℝ := fun A => φ (indicatorSeq A)
  have hν : FinitelyAdditive ν := fun A B h => by
    simp only [ν, indicatorSeq_union h, map_add]
  -- 由定理 22.4，`a n = φ (e n)` 组成的序列属于 `ℓ¹`，`φ (χ_A) = ∑_{n ∈ A} a n = φ_a (χ_A)`。
  obtain ⟨ha, hrep⟩ := finitelyAdditive_of_cantorBaire hCC hBP ν hν
  refine ⟨fun n => ν {n}, ha, ?_⟩
  -- `φ - φ_a` 在每个 `χ_A` 上取 `0`，所以是 `0`。
  have hzero := eq_zero_of_indicatorSeq (φ - phi (fun n => ν {n}) ha) fun A => by
    rw [_root_.sub_apply, phi_indicatorSeq, ← hrep A, sub_self]
  ext x
  have := hzero x
  rwa [_root_.sub_apply, sub_eq_zero] at this

/-- 推论 22.1 第 1 条的证明：`φ_a (e n) = a n`。 -/
theorem phi_single (a : ℕ → ℝ) (ha : Summable fun n => |a n|) (n : ℕ) :
    phi a ha (indicatorSeq {n}) = a n := by
  rw [phi_indicatorSeq, tsum_eq_single n]
  · simp
  · intro m hm
    simp [hm]

/-- 推论 22.1 第 2 条：在同样的假设下，`ℓ^∞` 上不存在 Banach 极限。 -/
theorem not_exists_banachLimit_of_cantorBaire (hCC : CountableChoice.{0})
    (hBP : CantorBaire) :
    ¬ ∃ L : (ℕ →ᵇ ℝ) →ₗ[ℝ] ℝ, AC.Ch09.IsBanachLimit L := by
  rintro ⟨L, hL⟩
  -- 第 9 章：`|L x| ≤ ‖x‖`，所以 `L` 是有界线性泛函。
  let Lc : (ℕ →ᵇ ℝ) →L[ℝ] ℝ :=
    L.mkContinuous 1 fun x => by rw [one_mul, Real.norm_eq_abs]; exact AC.Ch09.abs_banachLimit_le hL x
  have hLc : ∀ x, Lc x = L x := fun _ => rfl
  -- 由第 1 条，`L = φ_a`，其中 `a n = L (e n) = 0`，因为 `e n` 收敛到 `0`。
  obtain ⟨a, ha, heq⟩ := exists_phi_eq_of_cantorBaire hCC hBP Lc
  have ha0 : ∀ n, a n = 0 := by
    intro n
    have h1 : Lc (indicatorSeq {n}) = a n := by rw [heq, phi_single]
    have h2 : L (indicatorSeq {n}) = 0 := by
      refine AC.Ch09.banachLimit_eq_of_tendsto hL _ (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_gt_atTop n] with m hm
      rw [indicatorSeq_apply, indicator_of_notMem (by simpa using hm.ne')]
    rw [← h1, hLc, h2]
  -- 于是 `L = 0`，与 `L 1 = 1` 矛盾。
  have h1 : Lc 1 = 1 := by rw [hLc]; exact hL.2.1
  rw [heq, phi_apply] at h1
  simp [ha0] at h1

/-- 22.5 节：收敛到 `0` 的实数列组成的子空间 `c₀`。 -/
def c0 : Submodule ℝ (ℕ →ᵇ ℝ) where
  carrier := {x | Tendsto (fun n => x n) atTop (𝓝 0)}
  add_mem' := fun {x y} hx hy => by simpa using hx.add hy
  zero_mem' := by simp
  smul_mem' := fun c x hx => by simpa using hx.const_mul c

/-- 22.5 节：`c₀` 是 `ℓ^∞` 的闭子空间。 -/
instance isClosed_c0 : IsClosed (c0 : Set (ℕ →ᵇ ℝ)) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  show Tendsto (fun n => x n) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.1 hx (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (show Tendsto (fun n => z n) atTop (𝓝 0) from hz)
    (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : dist (x n) (z n) < ε / 2 := (dist_coe_le_dist n).trans_lt hxz
  have h2 := hN n hn
  calc dist (x n) 0 ≤ dist (x n) (z n) + dist (z n) 0 := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := by ring

/-- 推论 22.1 第 3 条：设可数选择公理成立，商空间 `ℓ^∞/c₀` 是 Banach 空间，并且 `‖[1]‖ = 1`，
所以它不是零空间。完备性引用第 9 章的 `AC.Ch09.completeSpace_quotient_of_countableChoice`。 -/
theorem quotient_c0_banach (hCC : CountableChoice.{0}) :
    CompleteSpace ((ℕ →ᵇ ℝ) ⧸ c0) ∧ ‖c0.mkQ 1‖ = 1 := by
  refine ⟨AC.Ch09.completeSpace_quotient_of_countableChoice hCC c0, ?_⟩
  -- `‖[1]‖ = inf {‖1 - z‖ : z ∈ c₀}`；`‖1 - z‖ ≥ lim |1 - z n| = 1`，`z = 0` 时等于 `1`。
  refine le_antisymm ((Submodule.Quotient.norm_mk_le c0 1).trans (by simp)) ?_
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨m, hm, hmlt⟩ := Submodule.Quotient.norm_mk_lt (c0.mkQ 1) (half_pos hε)
  -- `m = 1 - z`，`z ∈ c₀`。
  have hz : 1 - m ∈ c0 := by
    rw [← Submodule.Quotient.eq]
    rw [hm]
    rfl
  have hlim : Tendsto (fun n => (1 - m) n) atTop (𝓝 0) := hz
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
  have h1 := hN N le_rfl
  have h2 : |m N| ≤ ‖m‖ := (Real.norm_eq_abs _).symm ▸ norm_coe_le_norm m N
  rw [coe_sub, Pi.sub_apply, coe_one, Pi.one_apply, Real.dist_eq, sub_zero] at h1
  have h3 : 1 - ε / 2 < m N := by
    rw [abs_lt] at h1
    linarith
  linarith [le_abs_self (m N)]

/-- 推论 22.1 第 3 条：设可数选择公理成立，`{0,1}^ℕ` 的每个子集都有 Baire 性质，则 `ℓ^∞/c₀` 上的
有界线性泛函只有 `0`。 -/
theorem quotient_c0_dual_eq_zero (hCC : CountableChoice.{0}) (hBP : CantorBaire)
    (ψ : ((ℕ →ᵇ ℝ) ⧸ c0) →L[ℝ] ℝ) : ψ = 0 := by
  -- `φ x = ψ [x]` 是 `ℓ^∞` 上的有界线性泛函，由第 1 条 `φ = φ_a`，`a n = ψ [e n] = ψ 0 = 0`。
  let φ : (ℕ →ᵇ ℝ) →L[ℝ] ℝ := ψ.comp c0.mkQL
  obtain ⟨a, ha, heq⟩ := exists_phi_eq_of_cantorBaire hCC hBP φ
  have he : ∀ n, indicatorSeq {n} ∈ c0 := fun n => by
    show Tendsto (fun m => indicatorSeq {n} m) atTop (𝓝 0)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop n] with m hm
    rw [indicatorSeq_apply, indicator_of_notMem (by simpa using hm.ne')]
  have ha0 : ∀ n, a n = 0 := by
    intro n
    rw [← phi_single a ha n, ← heq]
    show ψ (c0.mkQ (indicatorSeq {n})) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero c0).2 (he n), map_zero]
  -- 所以 `φ = 0`；每个 `[x]` 都是某个 `x` 的类，所以 `ψ = 0`。
  ext q
  obtain ⟨x, rfl⟩ := c0.mkQ_surjective q
  have : φ x = 0 := by rw [heq, phi_apply]; simp [ha0]
  exact this

/-- 推论 22.1 第 3 条：在同样的假设下，Hahn–Banach 定理不成立：第 9 章由它推出 `ℓ^∞/c₀` 中的
非零向量 `[1]` 上有取值 `‖[1]‖ = 1` 的有界线性泛函（`AC.Ch09.exists_dual_vector_of_hahnBanach`），
而这里的有界线性泛函只有 `0`。 -/
theorem not_hahnBanach_of_cantorBaire (hCC : CountableChoice.{0}) (hBP : CantorBaire) :
    ¬ AC.Ch07.HahnBanach.{0} := by
  intro hHB
  have hnorm := (quotient_c0_banach hCC).2
  -- `[1] ≠ 0`：否则 `1 ∈ c₀`，常数序列 `1` 收敛到 `0`。
  have hne : c0.mkQ (1 : ℕ →ᵇ ℝ) ≠ 0 := fun h => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    have h1 : Tendsto (fun n => (1 : ℕ →ᵇ ℝ) n) atTop (𝓝 0) := h
    simp only [coe_one, Pi.one_apply] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)
  obtain ⟨F, -, hF⟩ :=
    AC.Ch09.exists_dual_vector_of_hahnBanach (X := (ℕ →ᵇ ℝ) ⧸ c0) hHB _ (by exact hne)
  rw [quotient_c0_dual_eq_zero hCC hBP F, hnorm] at hF
  exact zero_ne_one hF

/-- 推论 22.1 之后的说明：在 ZFC 中 `ℓ^∞` 上有 Banach 极限，所以由推论 22.1 第 2 条，`{0,1}^ℕ`
有没有 Baire 性质的子集。这里可数选择公理由 Lean 内置的选择公理直接得到（`Set.Nonempty.some`），
Banach 极限由第 9 章的定理 9.4 和 Mathlib 的 Hahn–Banach 定理（`AC.Ch07.hahnBanach`）得到。 -/
theorem not_cantorBaire : ¬ CantorBaire := fun hBP =>
  not_exists_banachLimit_of_cantorBaire
    (fun _ hS => ⟨fun n => (hS n).some, fun n => (hS n).some_mem⟩) hBP
    (AC.Ch09.exists_banachLimit_of_hahnBanach AC.Ch07.hahnBanach)

end AC.Ch22
