import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Real.Cardinality
import AC.Defs

/-!
# 从"每个 n 都有一个点"到"有一个序列"（第 2 章 2.2 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

序列是 Lean 的函数 `ℕ → ℝ`，下标从 `0` 起；正文的 `(a_n)_{n ≥ 1}` 把下标减去 `1` 即可。
收敛是 Mathlib 的 `Tendsto a atTop (𝓝 x)`，由 `Metric.tendsto_atTop` 它就是正文的 ε-N 定义；
在一点连续是 Mathlib 的 `ContinuousAt f x`，由 `Metric.continuousAt_iff` 它就是 ε-δ 连续。
实数的距离 `dist y x` 是 `|y - x|`（`Real.dist_eq`）。

* 定理 2.3、2.4：可数选择公理是显式假设 `hCC`，证明按正文。
* 定理 2.5：按正文，用 `ℚ` 的一个取定的枚举和"取编号最小的"规则，不用可数选择。
* 定理 2.6：三条是三个值为命题的定义，四个蕴含都有证明：第 1 条推出第 2、3 条按定理 2.3、2.4
  的论证，第 3 条推出第 2 条按习题 2.3 的提示，第 2 条推出第 1 条按 Herrlich 和 Strecker 的论证。
-/

namespace AC.Ch02

open Filter Topology

/-- 定义 2.1（在一点序列连续）：对每个收敛到 `x` 的实数序列 `y`，`f (y n)` 收敛到 `f x`。 -/
def SeqContinuousAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ y : ℕ → ℝ, Tendsto y atTop (𝓝 x) → Tendsto (fun n => f (y n)) atTop (𝓝 (f x))

/-- 定理 2.3 的证明中不用选择的部分：`|a n - x| < 1/(n+1)` 的序列 `a` 收敛到 `x`。 -/
theorem tendsto_of_dist_lt {a : ℕ → ℝ} {x : ℝ} (ha : ∀ n, dist (a n) x < 1 / ((n : ℝ) + 1)) :
    Tendsto a atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => (ha n).trans_le ?_ |>.trans hN⟩
  gcongr

/-- 定理 2.3 的证明：`y` 属于开区间 `(x - r, x + r)` 当且仅当 `|y - x| < r`。 -/
theorem mem_Ioo_iff_dist {x y r : ℝ} : y ∈ Set.Ioo (x - r) (x + r) ↔ dist y x < r := by
  rw [← Real.ball_eq_Ioo, Metric.mem_ball]

/-- 定理 2.3（由区间中的点得到序列）：设可数选择公理成立，`A ⊆ ℝ`，每个开区间
`(x - 1/n, x + 1/n)`（`n` 是正整数）都与 `A` 相交，则有 `A` 中的序列收敛到 `x`。 -/
theorem exists_seq_tendsto (hCC : CountableChoice.{0}) (A : Set ℝ) (x : ℝ)
    (hA : ∀ n : ℕ, 0 < n → (A ∩ Set.Ioo (x - 1 / n) (x + 1 / n)).Nonempty) :
    ∃ a : ℕ → ℝ, (∀ n, a n ∈ A) ∧ Tendsto a atTop (𝓝 x) := by
  -- 选择只出现在这一步：由可数选择公理，`A_{n+1} = A ∩ (x - 1/(n+1), x + 1/(n+1))`
  -- 组成的集合族有选择函数 `a`。
  obtain ⟨a, ha⟩ := hCC
    (fun n : ℕ => A ∩ Set.Ioo (x - 1 / ((n : ℝ) + 1)) (x + 1 / ((n : ℝ) + 1)))
    (fun n => by simpa using hA (n + 1) n.succ_pos)
  -- `a n ∈ A`，`|a n - x| < 1/(n+1)`，所以 `a` 收敛到 `x`。
  exact ⟨a, fun n => (ha n).1, tendsto_of_dist_lt fun n => mem_Ioo_iff_dist.1 (ha n).2⟩

/-- 定理 2.4 的正方向（在 ZF 中成立）：`f` 在 `x` 处连续，则在 `x` 处序列连续。
引用 Mathlib 的 `Filter.Tendsto.comp`：两个极限的复合。 -/
theorem seqContinuousAt_of_continuousAt {f : ℝ → ℝ} {x : ℝ} (h : ContinuousAt f x) :
    SeqContinuousAt f x :=
  fun _ hy => h.tendsto.comp hy

/-- 定理 2.4 的反方向：设可数选择公理成立，`f` 在 `x` 处序列连续，则在 `x` 处连续。 -/
theorem continuousAt_of_seqContinuousAt (hCC : CountableChoice.{0}) {f : ℝ → ℝ} {x : ℝ}
    (h : SeqContinuousAt f x) : ContinuousAt f x := by
  rw [Metric.continuousAt_iff]
  by_contra hne
  push Not at hne
  -- `f` 在 `x` 处不连续：有 `ε > 0`，每个 `B n` 非空。
  obtain ⟨ε, hε, hbad⟩ := hne
  -- 选择只出现在这一步：由可数选择公理，
  -- `B n = {y : |y - x| < 1/(n+1), |f y - f x| ≥ ε}` 组成的集合族有选择函数 `y`。
  obtain ⟨y, hy⟩ := hCC
    (fun n : ℕ => {z : ℝ | dist z x < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (f z) (f x)})
    (fun n => hbad _ (by positivity))
  -- `y` 收敛到 `x`，而 `|f (y n) - f x| ≥ ε`，`f (y n)` 不收敛到 `f x`。
  have hfy := h y (tendsto_of_dist_lt fun n => (hy n).1)
  rw [Metric.tendsto_atTop] at hfy
  obtain ⟨N, hN⟩ := hfy ε hε
  exact absurd (hN N le_rfl) (not_lt.2 (hy N).2)

/-- 定理 2.4（在一点连续与序列连续等价）：设可数选择公理成立，则 `f` 在 `x` 处连续，
当且仅当 `f` 在 `x` 处序列连续。 -/
theorem continuousAt_iff_seqContinuousAt (hCC : CountableChoice.{0}) (f : ℝ → ℝ) (x : ℝ) :
    ContinuousAt f x ↔ SeqContinuousAt f x :=
  ⟨seqContinuousAt_of_continuousAt, continuousAt_of_seqContinuousAt hCC⟩

/-- 定理 2.5（处处序列连续的函数连续）：`f` 在每一点都序列连续，则 `f` 在每一点都连续。
坏点换成有理数，有理数取编号最小的，不用可数选择。 -/
theorem continuousAt_of_forall_seqContinuousAt {f : ℝ → ℝ} (hf : ∀ y, SeqContinuousAt f y)
    (x : ℝ) : ContinuousAt f x := by
  classical
  -- 取定一个双射 `e : ℕ → ℚ`。
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  have he : ∀ q : ℚ, ∃ j, e j = q := e.surjective
  -- 任何两个不同的实数之间都有有理数，所以每个开区间里有 `e` 的值。
  have hdense : ∀ (y r : ℝ), 0 < r → ∃ j, dist (e j : ℝ) y < r := by
    intro y r hr
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y - r < y + r by linarith)
    obtain ⟨j, rfl⟩ := he q
    exact ⟨j, mem_Ioo_iff_dist.1 ⟨hq1, hq2⟩⟩
  -- `r k y = e j`，`j` 是使 `|e j - y| < 1/(k+1)` 的最小的自然数；`r k y` 收敛到 `y`。
  let r : ℕ → ℝ → ℝ := fun k y => e (Nat.find (hdense y (1 / ((k : ℝ) + 1)) (by positivity)))
  have hr : ∀ y, Tendsto (fun k => r k y) atTop (𝓝 y) := fun y =>
    tendsto_of_dist_lt fun k => Nat.find_spec (hdense y (1 / ((k : ℝ) + 1)) (by positivity))
  rw [Metric.continuousAt_iff]
  by_contra hne
  push Not at hne
  obtain ⟨ε, hε, hbad⟩ := hne
  -- 每个 `C n = {q ∈ ℚ : |q - x| < 1/(n+1), |f q - f x| > ε/2}` 非空：
  -- 取一个坏点 `y`，由 `f` 在 `y` 处序列连续，某个 `r k y` 属于 `C n`。
  have hC : ∀ n : ℕ, ∃ j, dist (e j : ℝ) x < 1 / ((n : ℝ) + 1) ∧
      ε / 2 < dist (f (e j)) (f x) := by
    intro n
    obtain ⟨y, hyx, hfy⟩ := hbad (1 / ((n : ℝ) + 1)) (by positivity)
    have hδ : 0 < 1 / ((n : ℝ) + 1) - dist y x := by linarith
    have h1 := (hr y).eventually (Metric.ball_mem_nhds y hδ)
    have h2 := (hf y _ (hr y)).eventually (Metric.ball_mem_nhds (f y) (half_pos hε))
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    refine ⟨Nat.find (hdense y (1 / ((k : ℝ) + 1)) (by positivity)), ?_, ?_⟩
    · calc dist (r k y) x ≤ dist (r k y) y + dist y x := dist_triangle _ _ _
        _ < 1 / ((n : ℝ) + 1) := by linarith
    · have h3 := dist_triangle (f y) (f (r k y)) (f x)
      rw [dist_comm (f y) (f (r k y))] at h3
      change ε / 2 < dist (f (r k y)) (f x)
      linarith
  -- `q n = e j`，`j` 是使 `e j ∈ C n` 的最小的自然数。序列 `q` 由公式确定，没有选取。
  let q : ℕ → ℝ := fun n => e (Nat.find (hC n))
  -- `q` 收敛到 `x`，而 `|f (q n) - f x| > ε/2`，与 `f` 在 `x` 处序列连续矛盾。
  have hq := hf x q (tendsto_of_dist_lt fun n => (Nat.find_spec (hC n)).1)
  rw [Metric.tendsto_atTop] at hq
  obtain ⟨N, hN⟩ := hq (ε / 2) (half_pos hε)
  exact absurd (hN N le_rfl) (not_lt.2 (Nat.find_spec (hC N)).2.le)

/-! ## 定理 2.6 -/

/-- 定理 2.6 第 1 条：每一族以 `ℕ` 为指标集的 `ℝ` 的非空子集都有选择函数。 -/
def CountableChoiceReal : Prop :=
  ∀ S : ℕ → Set ℝ, (∀ n, (S n).Nonempty) → ∃ f : ℕ → ℝ, ∀ n, f n ∈ S n

/-- 定理 2.6 第 2 条：对每个 `A ⊆ ℝ` 和每个 `x`，如果每个开区间 `(x - 1/n, x + 1/n)`
（`n` 是正整数）都与 `A` 相交，那么有 `A` 中的序列收敛到 `x`。 -/
def SeqLimitReal : Prop :=
  ∀ (A : Set ℝ) (x : ℝ), (∀ n : ℕ, 0 < n → (A ∩ Set.Ioo (x - 1 / n) (x + 1 / n)).Nonempty) →
    ∃ a : ℕ → ℝ, (∀ n, a n ∈ A) ∧ Tendsto a atTop (𝓝 x)

/-- 定理 2.6 第 3 条：对每个 `f : ℝ → ℝ` 和每个 `x`，`f` 在 `x` 处连续当且仅当在 `x` 处
序列连续。 -/
def SeqContinuityReal : Prop :=
  ∀ (f : ℝ → ℝ) (x : ℝ), ContinuousAt f x ↔ SeqContinuousAt f x

/-- 定理 2.6 第 1 条推出第 2 条：定理 2.3 的论证，选取的集合都是 `ℝ` 的子集。 -/
theorem seqLimitReal_of_countableChoiceReal : CountableChoiceReal → SeqLimitReal := by
  intro h A x hA
  -- 第 1 条只用在这一步。
  obtain ⟨a, ha⟩ := h
    (fun n : ℕ => A ∩ Set.Ioo (x - 1 / ((n : ℝ) + 1)) (x + 1 / ((n : ℝ) + 1)))
    (fun n => by simpa using hA (n + 1) n.succ_pos)
  exact ⟨a, fun n => (ha n).1, tendsto_of_dist_lt fun n => mem_Ioo_iff_dist.1 (ha n).2⟩

/-- 定理 2.6 第 1 条推出第 3 条：定理 2.4 的论证，选取的集合都是 `ℝ` 的子集。 -/
theorem seqContinuityReal_of_countableChoiceReal : CountableChoiceReal → SeqContinuityReal := by
  intro h f x
  refine ⟨seqContinuousAt_of_continuousAt, fun hs => ?_⟩
  rw [Metric.continuousAt_iff]
  by_contra hne
  push Not at hne
  obtain ⟨ε, hε, hbad⟩ := hne
  -- 第 1 条只用在这一步。
  obtain ⟨y, hy⟩ := h
    (fun n : ℕ => {z : ℝ | dist z x < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (f z) (f x)})
    (fun n => hbad _ (by positivity))
  have hfy := hs y (tendsto_of_dist_lt fun n => (hy n).1)
  rw [Metric.tendsto_atTop] at hfy
  obtain ⟨N, hN⟩ := hfy ε hε
  exact absurd (hN N le_rfl) (not_lt.2 (hy N).2)

/-- 定理 2.6 第 3 条推出第 2 条（习题 2.3）：用 `A` 的特征函数。 -/
theorem seqLimitReal_of_seqContinuityReal : SeqContinuityReal → SeqLimitReal := by
  intro h3 A x hA
  classical
  by_contra hno
  -- `x ∉ A`：否则常数序列 `x` 就是所要的序列。
  have hxA : x ∉ A := fun hx => hno ⟨fun _ => x, fun _ => hx, tendsto_const_nhds⟩
  -- `f` 在 `A` 上取值 `1`，在其余点取值 `0`。
  let f : ℝ → ℝ := fun y => if y ∈ A then 1 else 0
  -- `f` 在 `x` 处不连续：`x` 的每个邻域中有 `A` 的点。
  have hnc : ¬ ContinuousAt f x := by
    rw [Metric.continuousAt_iff]
    intro hc
    obtain ⟨δ, hδ, hδf⟩ := hc (1 / 2) (by norm_num)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨z, hzA, hz⟩ := hA (n + 1) n.succ_pos
    have hd : dist z x < δ := by
      have := mem_Ioo_iff_dist.1 hz
      push_cast at this
      linarith
    have := hδf hd
    simp only [f, hzA, hxA, ite_true, ite_false, Real.dist_eq] at this
    norm_num at this
  -- 第 3 条只用在这一步：`f` 在 `x` 处也不序列连续，有序列 `y` 收敛到 `x` 而 `f (y n)`
  -- 不收敛到 `f x = 0`。
  have hns : ¬ SeqContinuousAt f x := fun hs => hnc ((h3 f x).2 hs)
  simp only [SeqContinuousAt, not_forall] at hns
  obtain ⟨y, hy, hfy⟩ := hns
  -- 所以 `y` 有无穷多项属于 `A`。
  have hfreq : ∃ᶠ n in atTop, y n ∈ A := by
    intro hev
    apply hfy
    have : (fun n => f (y n)) =ᶠ[atTop] fun _ => f x :=
      hev.mono fun n hn => by simp only [f, hn, hxA, ite_false]
    exact tendsto_const_nhds.congr' this.symm
  -- 按规则取出这些项：第 `k` 项是第 `k` 个属于 `A` 的项（`Nat.nth`），得到 `A` 中收敛到 `x`
  -- 的序列，矛盾。
  have hinf := Nat.frequently_atTop_iff_infinite.1 hfreq
  exact hno ⟨fun k => y (Nat.nth (fun n => y n ∈ A) k), Nat.nth_mem_of_infinite hinf,
    hy.comp (Nat.nth_strictMono hinf).tendsto_atTop⟩

/-- 定理 2.6 第 2 条推出第 1 条（Herrlich 和 Strecker 的论证）：把 `S 0 × ⋯ × S n` 单射进
区间 `(1/(n+2), 1/(n+1))`，对这些像的并在 `0` 处用第 2 条，由所得序列按规则读出选择函数。 -/
theorem countableChoiceReal_of_seqLimitReal : SeqLimitReal → CountableChoiceReal := by
  intro h2 S hS
  classical
  -- 一个从 `ℕ → ℝ` 到开区间 `(0, 1)` 的单射 `E`，由基数的计算得到，只取一次。
  obtain ⟨E⟩ : Nonempty ((ℕ → ℝ) ↪ Set.Ioo (0 : ℝ) 1) := by
    rw [← Cardinal.le_def, Cardinal.mk_Ioo_real zero_lt_one, ← Cardinal.power_def,
      Cardinal.mk_real, Cardinal.mk_nat, Cardinal.continuum_power_aleph0]
  -- `τ n` 由公式给出，把 `ℕ → ℝ` 单射进区间 `(a n, b n) = (1/(n+2), 1/(n+1))`。
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let b : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hab : ∀ n, a n < b n := fun n => by
    simp only [a, b]; gcongr; linarith
  let τ : ℕ → (ℕ → ℝ) → ℝ := fun n t => a n + (b n - a n) * (E t : ℝ)
  have hτ : ∀ n t, a n < τ n t ∧ τ n t < b n := by
    intro n t
    have h0 := (E t).2.1
    have h1 := (E t).2.2
    have hd := sub_pos.2 (hab n)
    constructor
    · simp only [τ]; nlinarith
    · simp only [τ]; nlinarith
  -- `T n`：前 `n + 1` 项依次属于 `S 0, …, S n`、其余各项为 `0` 的序列，即 `S 0 × ⋯ × S n`。
  let T : ℕ → Set (ℕ → ℝ) := fun n => {t | (∀ i ≤ n, t i ∈ S i) ∧ ∀ i, n < i → t i = 0}
  -- 由定理 1.1，`T n` 非空：对 `n` 归纳，每一步只取一个元素。
  have hT : ∀ n, (T n).Nonempty := by
    intro n
    induction n with
    | zero =>
      obtain ⟨x, hx⟩ := hS 0
      refine ⟨fun i => if i = 0 then x else 0, fun i hi => ?_, fun i hi => ?_⟩
      · obtain rfl : i = 0 := Nat.le_zero.1 hi
        simpa using hx
      · simp [Nat.pos_iff_ne_zero.1 hi]
    | succ n ih =>
      obtain ⟨t, ht1, ht2⟩ := ih
      obtain ⟨x, hx⟩ := hS (n + 1)
      refine ⟨Function.update t (n + 1) x, fun i hi => ?_, fun i hi => ?_⟩
      · rcases Nat.lt_or_eq_of_le hi with hlt | rfl
        · rw [Function.update_of_ne (by omega)]
          exact ht1 i (by omega)
        · simpa using hx
      · rw [Function.update_of_ne (by omega)]
        exact ht2 i (by omega)
  -- `Y = ⋃ n, τ n [T n]`。每个开区间 `(-1/m, 1/m)` 都与 `Y` 相交。
  let Y : Set ℝ := ⋃ n, τ n '' T n
  have hY : ∀ m : ℕ, 0 < m → (Y ∩ Set.Ioo (0 - 1 / m) (0 + 1 / m)).Nonempty := by
    intro m hm
    obtain ⟨t, ht⟩ := hT m
    refine ⟨τ m t, Set.mem_iUnion.2 ⟨m, t, ht, rfl⟩, ?_, ?_⟩
    · have := (hτ m t).1
      have : 0 < a m := by positivity
      have : (0 : ℝ) < 1 / m := by positivity
      linarith
    · have h1 := (hτ m t).2
      have h2 : b m ≤ 1 / (m : ℝ) := by
        simp only [b]; gcongr; linarith
      linarith
  -- 第 2 条只用在这一步：有 `Y` 中的序列 `y` 收敛到 `0`。
  obtain ⟨y, hyY, hy0⟩ := h2 Y 0 hY
  -- `y j` 属于唯一的 `τ (ν j) [T (ν j)]`，`t j` 是它在 `T (ν j)` 中的原像。`τ (ν j)` 是单射，
  -- 原像唯一，在 ZF 中由公式确定；Lean 用 `Exists.choose` 取出它。
  have hν : ∀ j, ∃ n, y j ∈ τ n '' T n := fun j => Set.mem_iUnion.1 (hyY j)
  let ν : ℕ → ℕ := fun j => Nat.find (hν j)
  have hνspec : ∀ j, ∃ t ∈ T (ν j), τ (ν j) t = y j := fun j => Nat.find_spec (hν j)
  let t : ℕ → ℕ → ℝ := fun j => (hνspec j).choose
  have ht : ∀ j, t j ∈ T (ν j) ∧ τ (ν j) (t j) = y j := fun j => (hνspec j).choose_spec
  -- `ν` 无界：`y j` 收敛到 `0`，而 `y j > 1/(ν j + 2)`。
  have hunb : ∀ n, ∃ j, n ≤ ν j := by
    intro n
    rw [Metric.tendsto_atTop] at hy0
    obtain ⟨j, hj⟩ := hy0 (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨j, ?_⟩
    have h1 := hj j le_rfl
    have h2 := (hτ (ν j) (t j)).1
    rw [(ht j).2, Real.dist_eq, sub_zero] at *
    by_contra hlt
    push Not at hlt
    have h3 : 1 / ((n : ℝ) + 1) ≤ a (ν j) := by
      have : ((ν j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have := le_abs_self (y j)
    linarith
  -- 选择函数：`m n` 是使 `ν m ≥ n` 的最小的 `m`，取 `t (m n)` 的第 `n` 项，它属于 `S n`。
  let m : ℕ → ℕ := fun n => Nat.find (hunb n)
  exact ⟨fun n => t (m n) n, fun n => (ht (m n)).1.1 n (Nat.find_spec (hunb n))⟩

end AC.Ch02
