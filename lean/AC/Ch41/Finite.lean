import Mathlib.Data.Int.CardIntervalMod
import AC.Ch41.Kolmogorov
import AC.Ch11.Amenable
import AC.Ch12.Ultrafilter
import AC.Ch22.Additive
import AC.Ch26.Applications

/-!
# 有限可加的概率（定义 41.2，定理 41.4，推论 41.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 定义 41.2：`IsFinAddProb Ω ν`，`Ω` 写成类型 `X` 的子集，`ν` 取实数值，只用它在 `Ω` 的子集上的值。
  `ℕ` 上的有限可加的概率测度是 `IsFinAddProb univ ν`；`isFinAddProb_univ_iff` 说明它就是取值在 `[0, 1]` 中、
  `ν(ℕ) = 1` 并且满足第 22 章的 `AC.Ch22.FinitelyAdditive` 的函数。
* 例 41.3：`d_n(A)` 是 `densN A n`，`A` 的密度是 `δ` 写作 `HasDensity A δ`。Mathlib 没有例 41.3 的密度
  （它有另一种，Schnirelmann 密度 `schnirelmannDensity`），这里照正文定义。`A + 1` 是 `(· + 1) '' A`，`{km + r : k ∈ ℕ}` 是 `{x | ∃ k, x = k * m + r}`。
* 定理 41.4 以超滤子引理为假设，由第 12 章的定理 12.2（`AC.Ch12.exists_nonprincipal_nat`）取非主超滤子
  `𝓤`，这是唯一用到假设的地方。`lim_𝓤 a` 是 `ulim 𝓤 a`：使 `{n | c ≤ a n} ∈ 𝓤` 的 `c` 组成的集合的上确界。
  正文用二分法得到这个数；两种做法得到的都是满足 (∗) 的唯一的数（`IsULim`），在 ZF 中都不作选择，在
  Lean 中实数集的上确界经过 `Classical.choose`。性质 (i)、(ii)、
  (iii) 和第二步照正文证明，剩余类的个数用 Mathlib 的 `Nat.count_modEq_card`。
* 推论 41.1：定理 11.8 在第 11 章只有陈述 `AC.Ch11.BanachMeasureTheorem`。推论 41.1 本身写成值为命题的定义
  `FinitelyAdditiveRotation`；`exists_rotation_of_banachMeasure` 以定理 11.8 的陈述为假设照正文证明，那里的
  Lebesgue 测度沿用定理 11.8 的写法，是 Mathlib 的 `volume`，Lebesgue 可测是 `NullMeasurableSet`。
  `ℝ` 与 `EuclideanSpace ℝ (Fin 1)` 之间用 Mathlib 的保测双射 `MeasurableEquiv.toLp` 和
  `MeasurableEquiv.funUnique` 对应。`finitelyAdditiveRotation_of_banachMeasure` 再以可数选择公理为假设，
  经第 26 章的 `lebesgueOuter_eq_volume` 和 `nullMeasurableSet_of_isLebesgueMeasurable` 换成第 0.6 节的写法。
-/

namespace AC.Ch41

open Set Filter Topology MeasureTheory AC.Sec06
open scoped ENNReal

/-! ## 定义 41.2 -/

/-- 定义 41.2：`ν` 是 `Ω` 上的有限可加的概率测度：对 `Ω` 的每个子集取 `[0, 1]` 中的值，`ν(Ω) = 1`，
不相交时 `ν(A ∪ B) = ν(A) + ν(B)`。 -/
def IsFinAddProb {X : Type*} (Ω : Set X) (ν : Set X → ℝ) : Prop :=
  (∀ A ⊆ Ω, 0 ≤ ν A ∧ ν A ≤ 1) ∧ ν Ω = 1 ∧
    ∀ A B, A ⊆ Ω → B ⊆ Ω → Disjoint A B → ν (A ∪ B) = ν A + ν B

/-- 定义 41.2：`ℕ` 上的有限可加的概率测度，就是取值在 `[0, 1]` 中、`ν(ℕ) = 1` 并且满足第 22 章的有限可加
`AC.Ch22.FinitelyAdditive` 的函数（第 38 章的命题 38.5 也这样写）。 -/
theorem isFinAddProb_univ_iff (ν : Set ℕ → ℝ) :
    IsFinAddProb univ ν ↔ (∀ A, ν A ∈ Icc (0 : ℝ) 1) ∧ ν univ = 1 ∧ Ch22.FinitelyAdditive ν :=
  ⟨fun ⟨h01, h1, hadd⟩ => ⟨fun A => h01 A (subset_univ A), h1,
      fun A B hd => hadd A B (subset_univ A) (subset_univ B) hd⟩,
    fun ⟨h01, h1, hadd⟩ => ⟨fun A _ => h01 A, h1, fun A B _ _ hd => hadd A B hd⟩⟩

/-! ## 密度（例 41.3） -/

section Density

open Classical in
/-- 例 41.3：`d_n(A) = |A ∩ {0, 1, …, n-1}| / n`。 -/
noncomputable def densN (A : Set ℕ) (n : ℕ) : ℝ :=
  (((Finset.range n).filter (· ∈ A)).card : ℝ) / n

/-- 例 41.3：`A` 的密度是 `δ`，即 `d_n(A)` 在 `n` 趋于无穷时的极限是 `δ`。 -/
def HasDensity (A : Set ℕ) (δ : ℝ) : Prop := Tendsto (fun n => densN A n) atTop (𝓝 δ)

open Classical

/-- 例 41.3：`d_n(A)` 的定义与所用的可判定性实例无关。 -/
theorem densN_eq (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    densN A n = (((Finset.range n).filter (· ∈ A)).card : ℝ) / n := by
  unfold densN
  congr

/-- 定理 41.4 的证明所用：`0 ≤ d_n(A) ≤ 1`。 -/
theorem densN_mem (A : Set ℕ) (n : ℕ) : densN A n ∈ Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [densN]
  refine ⟨by unfold densN; positivity, ?_⟩
  rw [densN, div_le_one (by exact_mod_cast hn)]
  have := Finset.card_filter_le (Finset.range n) (· ∈ A)
  rw [Finset.card_range] at this
  exact_mod_cast this

/-- 定理 41.4 的证明所用：`A ∩ B = ∅` 时 `d_n(A ∪ B) = d_n(A) + d_n(B)`。 -/
theorem densN_union {A B : Set ℕ} (hd : Disjoint A B) (n : ℕ) :
    densN (A ∪ B) n = densN A n + densN B n := by
  unfold densN
  rw [← add_div]
  congr 1
  norm_cast
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.2 fun x _ hA hB => Set.disjoint_left.1 hd hA hB)]
  congr 1
  ext x
  simp [Finset.mem_filter, and_or_left]

/-- 定理 41.4 的证明所用：`d_n(ℕ) = 1`（`n > 0`）。 -/
theorem densN_univ {n : ℕ} (hn : 0 < n) : densN univ n = 1 := by
  rw [densN_eq]
  simp [hn.ne']

/-- 定理 41.4 第 1 条的证明：有限集 `F` 满足 `d_n(F) ≤ |F|/n`，所以它的密度是 `0`。 -/
theorem hasDensity_of_finite {F : Set ℕ} (hF : F.Finite) : HasDensity F 0 := by
  refine squeeze_zero (fun n => (densN_mem F n).1) (fun n => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (hF.toFinset.card : ℝ))
  unfold densN
  gcongr
  intro x hx
  rw [Finset.mem_filter] at hx
  exact hF.mem_toFinset.2 hx.2

/-- 定理 41.4 第 1 条的证明：`r < m` 时 `{km + r : k ∈ ℕ}` 由模 `m` 余 `r` 的自然数组成。 -/
theorem residue_eq {m r : ℕ} (hr : r < m) : {x : ℕ | ∃ k, x = k * m + r} = {x | x ≡ r [MOD m]} := by
  ext x
  simp only [mem_ofPred_eq, Nat.ModEq]
  constructor
  · rintro ⟨k, rfl⟩
    rw [Nat.mul_add_mod_of_lt hr, Nat.mod_eq_of_lt hr]
  · intro h
    rw [Nat.mod_eq_of_lt hr] at h
    exact ⟨x / m, by rw [← h, Nat.div_add_mod']⟩

/-- 定理 41.4 第 1 条的证明：`{km + r}` 在前 `n` 个数中的个数与 `n/m` 相差不超过 `1`，所以它的密度是 `1/m`。 -/
theorem hasDensity_residue {m r : ℕ} (hm : 0 < m) (hr : r < m) :
    HasDensity {x : ℕ | ∃ k, x = k * m + r} (1 / m) := by
  rw [residue_eq hr]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  -- `|d_n - 1/m| ≤ 1/n`。
  have key : ∀ n : ℕ, 0 < n → |densN {x | x ≡ r [MOD m]} n - 1 / m| ≤ 1 / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hc := Nat.count_modEq_card n hm r
    rw [Nat.count_eq_card_filter_range] at hc
    have hfil : ((Finset.range n).filter (· ∈ {x | x ≡ r [MOD m]})).card =
        n / m + if r % m < n % m then 1 else 0 := by
      rw [← hc]
      congr 1
    rw [densN_eq, hfil]
    have hdm := Nat.div_add_mod n m
    have hlt := Nat.mod_lt n hm
    set q := n / m
    -- `m q ≤ n < m q + m`，个数是 `q` 或 `q + 1`。
    have h1 : (m : ℝ) * q ≤ n := by exact_mod_cast (by omega : m * q ≤ n)
    have h2 : (n : ℝ) < m * q + m := by exact_mod_cast (by omega : n < m * q + m)
    set c : ℕ := q + if r % m < n % m then 1 else 0 with hcdef
    have hc1 : (c : ℝ) * m - n ≤ m := by
      have : c ≤ q + 1 := by rw [hcdef]; split_ifs <;> omega
      have : (c : ℝ) ≤ q + 1 := by exact_mod_cast this
      nlinarith
    have hc2 : -(m : ℝ) ≤ c * m - n := by
      have : q ≤ c := by rw [hcdef]; split_ifs <;> omega
      have : (q : ℝ) ≤ c := by exact_mod_cast this
      nlinarith
    calc |(c : ℝ) / n - 1 / m| = |(c : ℝ) * m - n| / (n * m) := by
          rw [show (c : ℝ) / n - 1 / m = (c * m - n) / (n * m) by field_simp, abs_div,
            abs_of_pos (by positivity : (0 : ℝ) < n * m)]
      _ ≤ m / (n * m) := by gcongr; exact abs_le.2 ⟨hc2, hc1⟩
      _ = 1 / n := by field_simp
  rw [HasDensity, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (key n hn0) ?_
  rw [div_lt_iff₀ (by exact_mod_cast hn0)]
  rw [div_lt_iff₀ hε] at hN
  have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
  nlinarith

/-- 定理 41.4 第 2 条的证明：`|d_{n+1}(A + 1) - d_{n+1}(A)| ≤ 1/(n+1)`。`(A + 1) ∩ {0, …, n}` 由
`A ∩ {0, …, n-1}` 的各元素加 `1` 得到。 -/
theorem densN_shift (A : Set ℕ) (n : ℕ) :
    |densN ((· + 1) '' A) (n + 1) - densN A (n + 1)| ≤ 1 / (n + 1) := by
  have h1 : ((Finset.range (n + 1)).filter (· ∈ (· + 1) '' A)).card =
      ((Finset.range n).filter (· ∈ A)).card := by
    have : (Finset.range (n + 1)).filter (· ∈ (· + 1) '' A) =
        ((Finset.range n).filter (· ∈ A)).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk,
        mem_image]
      constructor
      · rintro ⟨hx, a, ha, rfl⟩
        exact ⟨a, ⟨by omega, ha⟩, rfl⟩
      · rintro ⟨a, ⟨ha, haA⟩, rfl⟩
        exact ⟨by omega, a, haA, rfl⟩
    rw [this, Finset.card_map]
  have h2 : ((Finset.range (n + 1)).filter (· ∈ A)).card =
      ((Finset.range n).filter (· ∈ A)).card + if n ∈ A then 1 else 0 := by
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl
  unfold densN
  rw [h1, h2, ← sub_div, abs_div]
  push_cast
  rw [abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
  gcongr
  split_ifs <;> norm_num

end Density

/-! ## 沿超滤子的极限（定理 41.4 的证明第一步） -/

section ULim

variable {𝓤 : Ultrafilter ℕ} {a b : ℕ → ℝ}

/-- 定理 41.4 的证明：数 `α` 满足 (∗)：对每个 `ε > 0`，`{n | |a n - α| < ε} ∈ 𝓤`。 -/
def IsULim (𝓤 : Ultrafilter ℕ) (a : ℕ → ℝ) (α : ℝ) : Prop :=
  ∀ ε > 0, {n | |a n - α| < ε} ∈ 𝓤

/-- 定理 41.4 的证明：`lim_𝓤 a`，使 `{n | c ≤ a n} ∈ 𝓤` 的 `c` 组成的集合的上确界。 -/
noncomputable def ulim (𝓤 : Ultrafilter ℕ) (a : ℕ → ℝ) : ℝ := sSup {c | {n | c ≤ a n} ∈ 𝓤}

/-- 定理 41.4 的证明：`a` 取值在 `[0, 1]` 中时，`lim_𝓤 a ∈ [0, 1]` 并且满足 (∗)。 -/
theorem ulim_spec (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) : ulim 𝓤 a ∈ Icc (0 : ℝ) 1 ∧ IsULim 𝓤 a (ulim 𝓤 a) := by
  set S := {c : ℝ | {n | c ≤ a n} ∈ 𝓤}
  have h0 : (0 : ℝ) ∈ S := by
    show {n | (0 : ℝ) ≤ a n} ∈ 𝓤
    rw [show {n | (0 : ℝ) ≤ a n} = univ from eq_univ_of_forall fun n => (ha n).1]
    exact univ_mem
  have hb : ∀ c ∈ S, c ≤ 1 := by
    intro c hc
    by_contra h
    push Not at h
    have : {n | c ≤ a n} = ∅ := eq_empty_of_forall_notMem fun n hn => by
      have := (ha n).2
      simp only [mem_ofPred_eq] at hn
      linarith
    exact 𝓤.empty_notMem (this ▸ hc)
  have hbdd : BddAbove S := ⟨1, hb⟩
  refine ⟨⟨le_csSup hbdd h0, csSup_le ⟨0, h0⟩ hb⟩, fun ε hε => ?_⟩
  -- `{n | L - ε < a n} ∈ 𝓤`：有 `c ∈ S` 大于 `L - ε`。
  obtain ⟨c, hc, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (show ulim 𝓤 a - ε < ulim 𝓤 a by linarith)
  have hlow : {n | ulim 𝓤 a - ε < a n} ∈ 𝓤 :=
    Filter.mem_of_superset hc fun n (hn : c ≤ a n) => show ulim 𝓤 a - ε < a n by linarith
  -- `{n | a n < L + ε} ∈ 𝓤`：否则 `L + ε ∈ S`。
  have hup : {n | a n < ulim 𝓤 a + ε} ∈ 𝓤 := by
    by_contra h
    have hc' := Ultrafilter.compl_mem_iff_notMem.2 h
    have : ulim 𝓤 a + ε ∈ S := by
      show {n | ulim 𝓤 a + ε ≤ a n} ∈ 𝓤
      convert hc' using 1
      ext n
      simp
    have hle : ulim 𝓤 a + ε ≤ ulim 𝓤 a := le_csSup hbdd this
    linarith
  refine Filter.mem_of_superset (Filter.inter_mem hlow hup) fun n hn => ?_
  simp only [mem_inter_iff, mem_ofPred_eq] at hn ⊢
  exact abs_sub_lt_iff.2 ⟨by linarith [hn.2], by linarith [hn.1]⟩

/-- 定理 41.4 的证明：满足 (∗) 的数只有一个。 -/
theorem IsULim.unique {α β : ℝ} (hα : IsULim 𝓤 a α) (hβ : IsULim 𝓤 a β) : α = β := by
  by_contra hne
  have hε : 0 < |α - β| / 2 := by
    have := abs_pos.2 (sub_ne_zero.2 hne)
    positivity
  have hinter := Filter.inter_mem (hα _ hε) (hβ _ hε)
  have : {n | |a n - α| < |α - β| / 2} ∩ {n | |a n - β| < |α - β| / 2} = ∅ := by
    refine eq_empty_of_forall_notMem fun n hn => ?_
    have h1 := hn.1
    have h2 := hn.2
    simp only [mem_ofPred_eq] at h1 h2
    have := abs_sub_le α (a n) β
    rw [abs_sub_comm α (a n)] at this
    linarith
  exact 𝓤.empty_notMem (this ▸ hinter)

/-- 定理 41.4 的证明 (i)：`a`、`b` 和 `a + b` 都取值在 `[0, 1]` 中时，`lim_𝓤 (a + b) = lim_𝓤 a + lim_𝓤 b`。 -/
theorem ulim_add (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1)
    (hab : ∀ n, a n + b n ∈ Icc (0 : ℝ) 1) :
    ulim 𝓤 (fun n => a n + b n) = ulim 𝓤 a + ulim 𝓤 b := by
  refine (ulim_spec (𝓤 := 𝓤) hab).2.unique fun ε hε => ?_
  have h := Filter.inter_mem ((ulim_spec (𝓤 := 𝓤) ha).2 _ (half_pos hε)) ((ulim_spec (𝓤 := 𝓤) hb).2 _ (half_pos hε))
  refine Filter.mem_of_superset h fun n hn => ?_
  have h1 := hn.1
  have h2 := hn.2
  simp only [mem_ofPred_eq] at h1 h2 ⊢
  calc |a n + b n - (ulim 𝓤 a + ulim 𝓤 b)| = |(a n - ulim 𝓤 a) + (b n - ulim 𝓤 b)| := by ring_nf
    _ ≤ |a n - ulim 𝓤 a| + |b n - ulim 𝓤 b| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- 定理 41.4 的证明 (ii)：`𝓤` 是非主超滤子，`a n` 收敛到 `α`，则 `lim_𝓤 a = α`。 -/
theorem ulim_eq_of_tendsto (h𝓤 : ¬ Ch12.IsPrincipal 𝓤) (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) {α : ℝ}
    (h : Tendsto a atTop (𝓝 α)) : ulim 𝓤 a = α := by
  refine (ulim_spec (𝓤 := 𝓤) ha).2.unique fun ε hε => ?_
  -- `{n | |a n - α| < ε}` 是余有限集，由定理 12.1 第 3 条属于 `𝓤`。
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h ε hε
  refine Ch12.mem_of_compl_finite 𝓤 h𝓤 ((finite_lt_nat N).subset fun n hn => ?_)
  by_contra hNn
  exact hn (show |a n - α| < ε from hN n (not_lt.1 hNn))

/-- 定理 41.4 的证明 (iii)：`𝓤` 是非主超滤子，`a n - b n` 趋于 `0`，则 `lim_𝓤 a = lim_𝓤 b`。 -/
theorem ulim_eq_of_sub (h𝓤 : ¬ Ch12.IsPrincipal 𝓤) (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1)
    (hb : ∀ n, b n ∈ Icc (0 : ℝ) 1) (h : Tendsto (fun n => a n - b n) atTop (𝓝 0)) :
    ulim 𝓤 a = ulim 𝓤 b := by
  refine ((ulim_spec (𝓤 := 𝓤) hb).2.unique fun ε hε => ?_).symm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h (ε / 2) (half_pos hε)
  have hcof : {n | |a n - b n| < ε / 2} ∈ 𝓤 :=
    Ch12.mem_of_compl_finite 𝓤 h𝓤 ((finite_lt_nat N).subset fun n hn => by
      by_contra hNn
      have := hN n (not_lt.1 hNn)
      rw [Real.dist_eq, sub_zero] at this
      exact hn this)
  refine Filter.mem_of_superset (Filter.inter_mem ((ulim_spec (𝓤 := 𝓤) ha).2 _ (half_pos hε)) hcof)
    fun n hn => ?_
  have h1 := hn.1
  have h2 := hn.2
  simp only [mem_ofPred_eq] at h1 h2 ⊢
  calc |b n - ulim 𝓤 a| = |(a n - ulim 𝓤 a) - (a n - b n)| := by ring_nf
    _ ≤ |a n - ulim 𝓤 a| + |a n - b n| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

end ULim

/-! ## 定理 41.4 -/

/-- 定理 41.4：设超滤子引理成立，则存在 `ℕ` 上的有限可加的概率测度 `ν`，满足：第 1 条，有密度的集合 `A`
满足 `ν(A) = A 的密度`，特别地，有限集的 `ν` 值是 `0`，对正整数 `m` 和 `r < m`，`ν({km + r}) = 1/m`；
第 2 条，对每个 `A ⊆ ℕ`，`ν(A + 1) = ν(A)`。 -/
theorem exists_fairLottery (hUL : UltrafilterLemma.{0}) :
    ∃ ν : Set ℕ → ℝ, IsFinAddProb univ ν ∧
      ((∀ (A : Set ℕ) (δ : ℝ), HasDensity A δ → ν A = δ) ∧
        (∀ F : Set ℕ, F.Finite → ν F = 0) ∧
        (∀ m r : ℕ, 0 < m → r < m → ν {x | ∃ k, x = k * m + r} = 1 / m)) ∧
      ∀ A : Set ℕ, ν ((· + 1) '' A) = ν A := by
  -- 由定理 12.2 取 `ℕ` 上的非主超滤子 `𝓤`，这是证明中唯一用到选择的地方。
  obtain ⟨𝓤, h𝓤⟩ := Ch12.exists_nonprincipal_nat hUL
  -- 第二步：`ν(A) = lim_𝓤 (d_{n+1}(A))`。
  let ν : Set ℕ → ℝ := fun A => ulim 𝓤 fun n => densN A (n + 1)
  have hmem : ∀ A, ∀ n, densN A (n + 1) ∈ Icc (0 : ℝ) 1 := fun A n => densN_mem A (n + 1)
  have hdens : ∀ (A : Set ℕ) (δ : ℝ), HasDensity A δ → ν A = δ := fun A δ h =>
    ulim_eq_of_tendsto h𝓤 (hmem A) ((tendsto_add_atTop_iff_nat 1).2 h)
  refine ⟨ν, ⟨fun A _ => (ulim_spec (hmem A)).1, ?_, fun A B _ _ hd => ?_⟩,
    ⟨hdens, fun F hF => hdens F 0 (hasDensity_of_finite hF),
      fun m r hm hr => hdens _ _ (hasDensity_residue hm hr)⟩, fun A => ?_⟩
  · -- `d_n(ℕ) = 1`，由 (ii)。
    exact hdens univ 1 (tendsto_const_nhds.congr' (eventually_atTop.2
      ⟨1, fun n hn => (densN_univ hn).symm⟩))
  · -- 不相交时 `d_n(A ∪ B) = d_n(A) + d_n(B) ≤ 1`，由 (i)。
    have := ulim_add (𝓤 := 𝓤) (hmem A) (hmem B)
      (fun n => (densN_union hd (n + 1)) ▸ hmem (A ∪ B) n)
    simp only [ν]
    rw [← this]
    congr 1
    funext n
    exact densN_union hd (n + 1)
  · -- `|d_n(A + 1) - d_n(A)| ≤ 1/n`，由 (iii)。
    refine ulim_eq_of_sub h𝓤 (hmem _) (hmem A) ?_
    refine squeeze_zero_norm (fun n => densN_shift A n) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-! ## 推论 41.1 -/

/-- 推论 41.1（转盘上的有限可加均匀概率）的陈述：设超滤子引理成立，则存在 `[0,1)` 上的有限可加的概率测度
`Pr`，对每个 `A ⊆ [0,1)` 和实数 `t` 满足 `Pr(A ⊕ t) = Pr(A)`，并且对每个 Lebesgue 可测的 `A ⊆ [0,1)` 满足
`Pr(A) = m(A)`。 -/
def FinitelyAdditiveRotation : Prop :=
  UltrafilterLemma.{0} → ∃ Pr : Set ℝ → ℝ, IsFinAddProb (Ico 0 1) Pr ∧
    (∀ A ⊆ Ico (0 : ℝ) 1, ∀ t : ℝ, Pr (rotate t A) = Pr A) ∧
    ∀ A ⊆ Ico (0 : ℝ) 1, IsLebesgueMeasurable A → Pr A = (lebesgueOuter A).toReal

/-- 推论 41.1 的证明所用：`ℝ` 与 `EuclideanSpace ℝ (Fin 1)` 之间的保测双射。 -/
noncomputable def toEuclid1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

/-- 推论 41.1 的证明所用：`toEuclid1` 保持 Lebesgue 测度。 -/
theorem toEuclid1_volume : MeasurePreserving toEuclid1 volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

/-- 推论 41.1 的证明所用：`toEuclid1` 的逆把 `r` 送到一维向量 `(r)`。 -/
theorem toEuclid1_symm_apply (r : ℝ) : toEuclid1.symm r = WithLp.toLp 2 (fun _ => r) := rfl

/-- 推论 41.1：设定理 11.8（`AC.Ch11.BanachMeasureTheorem`）成立，则存在 `[0,1)` 上的有限可加的概率测度
`Pr`，旋转不变，并且对每个 Lebesgue 可测（Mathlib 的 `NullMeasurableSet`）的 `A ⊆ [0,1)` 满足
`Pr(A) = m(A)`（Mathlib 的 `volume`）。照正文证明：`Pr` 是定理 11.8 的 `μ`（取 `n = 1`）在 `[0,1)` 的子集上的
限制。 -/
theorem exists_rotation_of_banachMeasure (hB : Ch11.BanachMeasureTheorem) :
    ∃ Pr : Set ℝ → ℝ, IsFinAddProb (Ico 0 1) Pr ∧
      (∀ A ⊆ Ico (0 : ℝ) 1, ∀ t : ℝ, Pr (rotate t A) = Pr A) ∧
      ∀ A ⊆ Ico (0 : ℝ) 1, NullMeasurableSet A volume → Pr A = (volume A).toReal := by
  obtain ⟨μ, hnn, hadd, hiso, hleb⟩ := hB 1 (Or.inl rfl)
  set e : ℝ → EuclideanSpace ℝ (Fin 1) := ⇑toEuclid1.symm with he
  have he_cont : Continuous e := by
    have : e = fun r => WithLp.toLp 2 (fun _ : Fin 1 => r) := funext toEuclid1_symm_apply
    rw [this]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)
  have he_inj : Function.Injective e := toEuclid1.symm.injective
  -- `[0,1)` 的子集的像有界。
  have hbdd : ∀ A ⊆ Ico (0 : ℝ) 1, Bornology.IsBounded (e '' A) := fun A hA =>
    (isCompact_Icc.image he_cont).isBounded.subset (image_mono (hA.trans Ico_subset_Icc_self))
  -- 像的 Lebesgue 测度与零测可测性。
  have himg : ∀ A : Set ℝ, e '' A = toEuclid1 ⁻¹' A := fun A => MeasurableEquiv.image_symm _ _
  have hvol : ∀ A : Set ℝ, volume (e '' A) = volume A := fun A => by
    rw [himg]; exact toEuclid1_volume.measure_preimage_equiv A
  have hnull : ∀ A : Set ℝ, NullMeasurableSet A volume → NullMeasurableSet (e '' A) volume :=
    fun A hA => by rw [himg]; exact hA.preimage toEuclid1_volume.quasiMeasurePreserving
  let Pr : Set ℝ → ℝ := fun A => μ (e '' A)
  have hPadd : ∀ A B, A ⊆ Ico (0 : ℝ) 1 → B ⊆ Ico 0 1 → Disjoint A B → Pr (A ∪ B) = Pr A + Pr B :=
    fun A B hA hB hd => by
      simp only [Pr, image_union]
      exact hadd _ _ (hbdd A hA) (hbdd B hB) ((disjoint_image_iff he_inj).2 hd)
  have hPleb : ∀ A ⊆ Ico (0 : ℝ) 1, NullMeasurableSet A volume → Pr A = (volume A).toReal :=
    fun A hA hm => by
      simp only [Pr]
      rw [hleb _ (hbdd A hA) (hnull A hm), hvol]
  have h1 : Pr (Ico 0 1) = 1 := by
    rw [hPleb _ subset_rfl measurableSet_Ico.nullMeasurableSet, Real.volume_Ico]
    simp
  -- 平移是等距变换。
  have htr : ∀ A ⊆ Ico (0 : ℝ) 1, ∀ c : ℝ, (· + c) '' A ⊆ Ico 0 1 → Pr ((· + c) '' A) = Pr A := by
    intro A hA c _
    simp only [Pr]
    have : e '' ((· + c) '' A) = IsometryEquiv.addRight (e c) '' (e '' A) := by
      rw [image_image, image_image]
      congr 1
    rw [this]
    exact hiso _ _ (hbdd A hA)
  refine ⟨Pr, ⟨fun A hA => ⟨hnn _ (hbdd A hA), ?_⟩, h1, hPadd⟩, fun A hA t => ?_, hPleb⟩
  · -- 由有限可加性，每个值不超过 `1`。
    have := hPadd A (Ico 0 1 \ A) hA sdiff_subset disjoint_sdiff_right
    rw [union_sdiff_cancel hA, h1] at this
    linarith [hnn _ (hbdd _ (sdiff_subset : Ico (0 : ℝ) 1 \ A ⊆ Ico 0 1))]
  · -- 与 41.1 节一样，`A ⊕ t` 是 `A₁ + t'` 与 `A₂ + (t' - 1)` 的不相交并。
    obtain ⟨hrot, hd, hA12, hd'⟩ := rotate_eq_union hA t
    have hsub := rotate_subset t A
    rw [hrot] at hsub ⊢
    rw [hPadd _ _ (subset_union_left.trans hsub) (subset_union_right.trans hsub) hd,
      htr _ (inter_subset_left.trans hA) _ (subset_union_left.trans hsub),
      htr _ (inter_subset_left.trans hA) _ (subset_union_right.trans hsub),
      ← hPadd _ _ (inter_subset_left.trans hA) (inter_subset_left.trans hA) hd', ← hA12]

/-- 推论 41.1：设定理 11.8 和可数选择公理成立，则推论 41.1 的陈述成立。可数选择公理只用于第 26 章的
`lebesgueOuter_eq_volume` 和 `nullMeasurableSet_of_isLebesgueMeasurable`，把 Mathlib 的 Lebesgue 测度换成
第 0.6 节的 `m`；陈述的前提超滤子引理在证明中不用，它在定理 11.8 的证明里用到，而定理 11.8 的陈述是假设。 -/
theorem finitelyAdditiveRotation_of_banachMeasure (hB : Ch11.BanachMeasureTheorem)
    (hCC : CountableChoice.{0}) : FinitelyAdditiveRotation := fun _ => by
  obtain ⟨Pr, hP, hrot, hleb⟩ := exists_rotation_of_banachMeasure hB
  refine ⟨Pr, hP, hrot, fun A hA hm => ?_⟩
  rw [hleb A hA (Ch26.nullMeasurableSet_of_isLebesgueMeasurable hCC hm),
    Ch26.lebesgueOuter_eq_volume hCC]

end AC.Ch41
