import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# 一般均衡（第 42 章 42.6 节：定义 42.5，定理 42.8、42.9）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 价格单纯形 `Δ_l` 是 `simplex l`，价格向量是 `Fin l → ℝ`，下标从 `0` 到 `l - 1`，正文的第 `i` 种
  商品在这里的下标是 `i - 1`。定义在 `Δ_l` 上的映射写成子类型 `simplex l` 上的映射。
* 定理 42.8（单纯形上的 Brouwer 不动点定理）只有陈述 `BrouwerSimplex`：Mathlib 没有 Brouwer 不动点
  定理。`l = 0` 时 `Δ_0` 是空集，陈述要求 `l ≥ 1`，即至少有一种商品。
* 定理 42.9 以定理 42.8 为显式假设，照正文的证明：由超额需求构造映射 `g`，它的不动点是均衡价格。
-/

namespace AC.Ch42

open Set Function

/-- 42.6 节：价格单纯形 `Δ_l = {p ∈ ℝ^l : p_i ≥ 0, p_1 + ⋯ + p_l = 1}`，下标从 `0` 起。 -/
def simplex (l : ℕ) : Set (Fin l → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- 定理 42.8（单纯形上的 Brouwer 不动点定理）：对每个 `l ≥ 1`，每个连续映射 `g : Δ_l → Δ_l` 都有
不动点。只有陈述。 -/
def BrouwerSimplex : Prop :=
  ∀ l : ℕ, 0 < l → ∀ g : simplex l → simplex l, Continuous g → ∃ p, g p = p

/-- 定义 42.5：超额需求函数 `z : Δ_l → ℝ^l` 满足 Walras 法则：每个 `p ∈ Δ_l` 都有 `p · z(p) = 0`。 -/
def Walras {l : ℕ} (z : simplex l → Fin l → ℝ) : Prop :=
  ∀ p : simplex l, ∑ i, (p : Fin l → ℝ) i * z p i = 0

/-- 定义 42.5：`p` 是 `z` 的一般均衡价格：每个 `z_i(p) ≤ 0`。 -/
def IsEquilibrium {l : ℕ} (z : simplex l → Fin l → ℝ) (p : simplex l) : Prop := ∀ i, z p i ≤ 0

/-- 定理 42.9 的证明：映射 `g`，`g_i(p) = (p_i + m_i(p)) / (1 + m_1(p) + ⋯ + m_l(p))`，
`m_i(p) = max {z_i(p), 0}`。它把求过于供的商品的价格调高。 -/
noncomputable def priceMap {l : ℕ} (z : simplex l → Fin l → ℝ) (p : simplex l) : Fin l → ℝ :=
  fun i => ((p : Fin l → ℝ) i + max (z p i) 0) / (1 + ∑ j, max (z p j) 0)

/-- 定理 42.9 的证明：`g` 把 `Δ_l` 映到 `Δ_l`：分母不小于 `1`，各分量非负，和为 `1`。 -/
theorem priceMap_mem {l : ℕ} (z : simplex l → Fin l → ℝ) (p : simplex l) :
    priceMap z p ∈ simplex l := by
  have hM : 0 ≤ ∑ j, max (z p j) 0 := Finset.sum_nonneg fun j _ => le_max_right _ _
  have hD : 0 < 1 + ∑ j, max (z p j) 0 := by linarith
  refine ⟨fun i => div_nonneg (add_nonneg (p.2.1 i) (le_max_right _ _)) hD.le, ?_⟩
  rw [show ∑ i, priceMap z p i = (∑ i, ((p : Fin l → ℝ) i + max (z p i) 0)) / (1 + ∑ j, max (z p j) 0)
    from (Finset.sum_div _ _ _).symm, Finset.sum_add_distrib, p.2.2]
  exact div_self hD.ne'

/-- 定理 42.9 的证明：`g` 连续。 -/
theorem priceMap_continuous {l : ℕ} {z : simplex l → Fin l → ℝ} (hz : Continuous z) :
    Continuous fun p => (⟨priceMap z p, priceMap_mem z p⟩ : simplex l) := by
  have hm : ∀ j, Continuous fun p : simplex l => max (z p j) 0 := fun j =>
    ((continuous_apply j).comp hz).max continuous_const
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine Continuous.div ?_ (continuous_const.add (continuous_finsetSum _ fun j _ => hm j)) ?_
  · exact ((continuous_apply i).comp continuous_subtype_val).add (hm i)
  · intro p
    have : 0 ≤ ∑ j, max (z p j) 0 := Finset.sum_nonneg fun j _ => le_max_right _ _
    linarith

/-- 定理 42.9（均衡价格的存在，由定理 42.8）：设单纯形上的 Brouwer 不动点定理成立，`l ≥ 1`，超额
需求函数 `z : Δ_l → ℝ^l` 连续并满足 Walras 法则，则 `z` 有一般均衡价格。 -/
theorem equilibrium_of_brouwer (hB : BrouwerSimplex) {l : ℕ} (hl : 0 < l)
    (z : simplex l → Fin l → ℝ) (hz : Continuous z) (hW : Walras z) :
    ∃ p, IsEquilibrium z p := by
  -- 由定理 42.8，`g` 有不动点 `p*`。
  obtain ⟨p, hp⟩ := hB l hl _ (priceMap_continuous hz)
  refine ⟨p, fun i => ?_⟩
  set m : Fin l → ℝ := fun j => max (z p j) 0 with hm_def
  set M := ∑ j, m j with hM_def
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => le_max_right _ _
  -- 记 `m_i = m_i(p*)`，`M = m_1 + ⋯ + m_l`，则 `p*_i (1 + M) = p*_i + m_i`，即 `p*_i M = m_i`。
  have hfix : ∀ j, (p : Fin l → ℝ) j * M = m j := by
    intro j
    have h := congrArg (fun q : simplex l => (q : Fin l → ℝ) j) hp
    simp only [priceMap] at h
    have hD : (1 + M) ≠ 0 := by linarith
    rw [div_eq_iff hD] at h
    linarith
  -- 两边乘以 `z_i(p*)` 再求和：左边由 Walras 法则是 `0`，右边是 `∑ m_i²`。
  have hmz : ∀ j, m j * z p j = m j ^ 2 := by
    intro j
    simp only [hm_def]
    rcases le_or_gt (z p j) 0 with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h.le]; ring
  have hsum : ∑ j, m j ^ 2 = 0 := by
    calc ∑ j, m j ^ 2 = ∑ j, m j * z p j := Finset.sum_congr rfl fun j _ => (hmz j).symm
      _ = ∑ j, (p : Fin l → ℝ) j * M * z p j := Finset.sum_congr rfl fun j _ => by rw [hfix j]
      _ = M * ∑ j, (p : Fin l → ℝ) j * z p j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hW p, mul_zero]
  -- 所以每个 `m_i = 0`，即 `z_i(p*) ≤ 0`。
  have hmi : m i = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (m j)).1 hsum i
      (Finset.mem_univ i)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have : max (z p i) 0 = 0 := hmi
  exact (max_eq_right_iff.1 this)

end AC.Ch42
