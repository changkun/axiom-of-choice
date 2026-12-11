import AC.Ch44.Threshold

/-!
# 自然数的有限子集可以 EMX 学会（命题 44.3）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 分布是 Mathlib 的 `PMF ℕ`，`μ^n` 是定义 44.3 的 `pmassPow`。
* 命题 44.3：照正文证明。`t` 由 `Nat.find` 给出；有限的乘积集合的 `μ^n` 测度按分配律展开
  （`Finset.prod_univ_sum`）。不等式对每个自然数 `n` 陈述。
-/

namespace AC.Ch44

open Set MeasureTheory
open scoped ENNReal

universe u

variable {X : Type u}

/-- 定义 44.3 之后：`μ^n` 对集合单调。 -/
theorem pmassPow_mono (p : PMF X) (n : ℕ) {B C : Set (Fin n → X)} (h : B ⊆ C) :
    pmassPow p n B ≤ pmassPow p n C :=
  ENNReal.tsum_le_tsum fun x => indicator_le_indicator_of_subset h (fun _ => zero_le) x

/-- 命题 44.3 的证明所用：对有限集 `s`，`μ^n(s^n) = μ(s)^n`。左边是有限和，按乘法对加法的分配律展开
（Mathlib 的 `Finset.prod_univ_sum`）。 -/
theorem pmassPow_pi_finset (p : PMF X) (n : ℕ) (s : Finset X) :
    pmassPow p n (univ.pi fun _ => (s : Set X)) = p.toOuterMeasure s ^ n := by
  classical
  rw [p.toOuterMeasure_apply_finset, pmassPow]
  have hpi : (univ.pi fun _ : Fin n => (s : Set X)) = ↑(Fintype.piFinset fun _ : Fin n => s) := by
    ext x; simp
  rw [hpi, tsum_eq_sum (s := Fintype.piFinset fun _ : Fin n => s)
    (fun x hx => indicator_of_notMem (by simpa using hx) _)]
  rw [Finset.sum_congr rfl (fun x hx => indicator_of_mem (Finset.mem_coe.2 hx) _)]
  rw [← Finset.prod_univ_sum (fun _ : Fin n => s) (fun _ a => p a)]
  simp [Finset.prod_const]

/-- 命题 44.3：`G(x̄) = {0, 1, …, max xᵢ}`，空序列送到 `∅`。写成"有 `xᵢ ≥ k`"的 `k` 组成的集合。 -/
def natRule : (n : ℕ) → (Fin n → ℕ) → Set ℕ := fun _ x => {k | ∃ i, k ≤ x i}

/-- 命题 44.3 的 `G` 把空序列送到 `∅`。 -/
theorem natRule_zero (x : Fin 0 → ℕ) : natRule 0 x = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨i, _⟩ => i.elim0

/-- 命题 44.3 的 `G`：非空序列 `x̄` 送到 `{0, 1, …, max xᵢ}`。 -/
theorem natRule_eq_Iic {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) :
    natRule n x = Iic (Finset.univ.sup x) := by
  ext k
  simp only [natRule, mem_ofPred_eq, mem_Iic]
  constructor
  · rintro ⟨i, hi⟩
    exact hi.trans (Finset.le_sup (f := x) (Finset.mem_univ i))
  · intro hk
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
    exact ⟨i, hi ▸ hk⟩

/-- 命题 44.3：对 `ℕ` 上每个分布 `p`、每个 `0 < ε < 1` 和每个 `n`，满足 `μ(G(x̄)) ≤ 1 - ε` 的 `x̄ ∈ ℕ^n`
组成的集合的 `μ^n` 测度不超过 `(1 - ε)^n`。照正文：`t` 是使 `μ({0, …, t}) > 1 - ε` 的最小的 `t`，
所说的集合包含于 `{0, …, t - 1}^n`。 -/
theorem natRule_bound (p : PMF ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (n : ℕ) :
    pmassPow p n {x | p.toOuterMeasure (natRule n x) ≤ ENNReal.ofReal (1 - ε)} ≤
      ENNReal.ofReal ((1 - ε) ^ n) := by
  classical
  -- 部分和 `μ({0, …, k})` 趋于 `1`，所以有 `t` 使 `μ({0, …, t}) > 1 - ε`。
  have hex : ∃ t, ENNReal.ofReal (1 - ε) < p.toOuterMeasure (Iic t) := by
    have h1 : ENNReal.ofReal (1 - ε) < ∑' a, p a := by
      rw [p.tsum_coe]; exact ENNReal.ofReal_lt_one.2 (by linarith)
    rw [ENNReal.tsum_eq_iSup_nat] at h1
    obtain ⟨i, hi⟩ := lt_iSup_iff.1 h1
    refine ⟨i, hi.trans_le ?_⟩
    rw [← p.toOuterMeasure_apply_finset]
    exact measure_mono fun k hk => by simpa using (Finset.mem_range.1 hk).le
  set t := Nat.find hex with htdef
  -- 某个 `xᵢ ≥ t` 时 `G(x̄) ⊇ {0, …, t}`；所以所说的集合包含于 `{0, …, t - 1}^n`。
  have hsub : {x | p.toOuterMeasure (natRule n x) ≤ ENNReal.ofReal (1 - ε)} ⊆
      univ.pi fun _ => ((Finset.range t : Finset ℕ) : Set ℕ) := by
    intro x hx i _
    simp only [Finset.coe_range, mem_Iio]
    by_contra h
    push Not at h
    have hG : Iic t ⊆ natRule n x := fun k hk => ⟨i, (mem_Iic.1 hk).trans h⟩
    exact absurd ((Nat.find_spec hex).trans_le (measure_mono hG)) (not_lt.2 hx)
  -- 由 `t` 的最小性，`μ({0, …, t - 1}) ≤ 1 - ε`。
  have hle : p.toOuterMeasure ((Finset.range t : Finset ℕ) : Set ℕ) ≤ ENNReal.ofReal (1 - ε) := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0]; simp
    · have hmin := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      have hrange : ((Finset.range t : Finset ℕ) : Set ℕ) = Iic (t - 1) := by
        ext k; simp only [Finset.coe_range, mem_Iio, mem_Iic]; omega
      rw [hrange]
      exact not_lt.1 hmin
  calc pmassPow p n {x | p.toOuterMeasure (natRule n x) ≤ ENNReal.ofReal (1 - ε)}
      ≤ pmassPow p n (univ.pi fun _ => ((Finset.range t : Finset ℕ) : Set ℕ)) :=
        pmassPow_mono p n hsub
    _ = p.toOuterMeasure ((Finset.range t : Finset ℕ) : Set ℕ) ^ n := pmassPow_pi_finset p n _
    _ ≤ ENNReal.ofReal (1 - ε) ^ n := pow_le_pow_left₀ zero_le hle n
    _ = ENNReal.ofReal ((1 - ε) ^ n) := (ENNReal.ofReal_pow (by linarith) n).symm

/-- 命题 44.3 的证明所用：`ℋ = [ℕ]^{<ω}` 时 `sup_{h ∈ ℋ} μ(h) = 1`：前 `k` 个数的概率之和随 `k` 趋于 `1`。 -/
theorem iSup_finiteSets_nat (p : PMF ℕ) : ⨆ h ∈ finiteSets ℕ, p.toOuterMeasure h = 1 := by
  classical
  refine le_antisymm (iSup₂_le fun h _ => ?_) ?_
  · calc p.toOuterMeasure h ≤ p.toOuterMeasure univ := measure_mono (subset_univ h)
      _ = 1 := by rw [p.toOuterMeasure_apply_eq_one_iff]; exact subset_univ _
  · rw [← p.tsum_coe, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun i => ?_
    rw [← p.toOuterMeasure_apply_finset]
    exact le_iSup₂_of_le ((Finset.range i : Finset ℕ) : Set ℕ) (Finset.finite_toSet _) le_rfl

/-- 命题 44.3：`[ℕ]^{<ω}` 是 EMX 可学习的。对 `(ε, δ)` 取 `n = ⌈ε⁻¹ log(1/δ)⌉`。 -/
theorem emxLearnable_nat : EMXLearnable (finiteSets ℕ) := by
  intro ε δ hε0 hε1 hδ0 _
  refine ⟨natRule, fun n x => ?_, ⌈ε⁻¹ * Real.log (1 / δ)⌉₊, fun p => ?_⟩
  · -- `G(x̄)` 有限。
    exact (finite_Iic (Finset.univ.sup x)).subset fun k ⟨i, hi⟩ =>
      hi.trans (Finset.le_sup (f := x) (Finset.mem_univ i))
  · rw [iSup_finiteSets_nat]
    refine (pmassPow_mono p _ fun x hx => ?_).trans ((natRule_bound p hε0 hε1 _).trans
      (ENNReal.ofReal_le_ofReal (one_sub_pow_ceil_le hε0 hε1 hδ0)))
    -- `μ(G(x̄)) + ε ≤ 1` 即 `μ(G(x̄)) ≤ 1 - ε`。
    simp only [mem_ofPred_eq] at hx ⊢
    rw [ENNReal.ofReal_sub _ hε0.le, ENNReal.ofReal_one]
    exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hx

end AC.Ch44
