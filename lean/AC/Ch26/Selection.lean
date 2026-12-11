import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import AC.Defs

/-!
# 集值映射与可测选择定理（定义 26.2，定理 26.7）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 集值映射 `F` 是函数 `T → Set X`。`T` 上的 σ-代数是 Mathlib 的 `MeasurableSpace T`，作为参数 `𝒜`
  明写出来，`MeasurableSet[𝒜] A` 读作 `A ∈ 𝒜`。
* 定义 26.2：选择函数是 `IsSelection F f`，`𝒜`-可测的函数是 `IsMeasurableFun 𝒜 f`，`𝒜`-可测的
  集值映射是 `IsMeasurableSetValued 𝒜 F`，都照正文用开集写出。
* 定理 26.7 照正文证明。度量空间的版本是 `exists_measurable_selection_of_denseSeq`：`q` 是稠密序列，
  `k_n(t)` 是 `selIndex q F t n`，`x_n(t)` 是 `q (selIndex q F t n)`，`f(t)` 是 `selPoint q F t`。
  `2^(-n)` 写作 `1 / 2 ^ n`。"最小的 `k`"是 `Nat.find`；`k_n(t)` 对 `n` 递归定义，存在性对 `n` 归纳
  证明，所以定义中写成"若存在则取最小者，否则取 `0`"，证明表明后一种情形不出现。
* 正文开头取定的完备度量是 Mathlib 的 `TopologicalSpace.upgradeIsCompletelyMetrizable`，它用 Lean 的
  选择公理从"有这样的度量"取出一个；稠密序列由 `TopologicalSpace.exists_dense_seq` 经存在量词消去得到。
  Lean 的选择公理还出现在两处：极限 `f(t)` 写成 Mathlib 的 `limUnder`，它从收敛的事实中取出一个极限点
  （正文中极限唯一，由 Cauchy 序列确定）；`Nat.find` 所需的可判定性来自 Lean 的经典逻辑。
-/

namespace AC.Ch26

universe u v

open Set Filter Topology Metric MeasureTheory

section Definitions

variable {T : Type u} {X : Type v}

/-- 定义 26.2：`f` 是集值映射 `F` 的选择函数，即每个 `t` 都有 `f t ∈ F t`。 -/
def IsSelection (F : T → Set X) (f : T → X) : Prop := ∀ t, f t ∈ F t

/-- 定义 26.2：函数 `f : T → X` 是 `𝒜`-可测的，即 `X` 的每个开集的原像属于 `𝒜`。 -/
def IsMeasurableFun (𝒜 : MeasurableSpace T) [TopologicalSpace X] (f : T → X) : Prop :=
  ∀ U : Set X, IsOpen U → MeasurableSet[𝒜] (f ⁻¹' U)

/-- 定义 26.2：集值映射 `F` 是 `𝒜`-可测的，即对 `X` 的每个开集 `U`，`{t | F t ∩ U ≠ ∅}` 属于 `𝒜`。 -/
def IsMeasurableSetValued (𝒜 : MeasurableSpace T) [TopologicalSpace X] (F : T → Set X) : Prop :=
  ∀ U : Set X, IsOpen U → MeasurableSet[𝒜] {t | (F t ∩ U).Nonempty}

/-- 定义 26.2 之后：`F(t)` 都是单元素集 `{f t}` 时，两种可测性一致。 -/
theorem isMeasurableSetValued_singleton_iff (𝒜 : MeasurableSpace T) [TopologicalSpace X]
    (f : T → X) : IsMeasurableSetValued 𝒜 (fun t => {f t}) ↔ IsMeasurableFun 𝒜 f := by
  have h : ∀ U : Set X, {t | (({f t} : Set X) ∩ U).Nonempty} = f ⁻¹' U := by
    intro U
    ext t
    simp [singleton_inter_nonempty]
  simp only [IsMeasurableSetValued, IsMeasurableFun, h]

end Definitions

/-! ## 定理 26.7 的证明：逐步逼近 -/

section Construction

variable {T : Type u} {X : Type v} [MetricSpace X]

open Classical in
/-- 定理 26.7 的证明：下标 `k_n(t)`。`k_0(t)` 是使 `F(t) ∩ B(q_k, 1) ≠ ∅` 的最小的 `k`，`k_(n+1)(t)` 是
使 `F(t) ∩ B(q_(k_n(t)), 2^(-n)) ∩ B(q_k, 2^(-(n+1))) ≠ ∅` 的最小的 `k`；这样的 `k` 不存在时取 `0`，
`selIndex_spec` 证明这种情形不出现。 -/
noncomputable def selIndex (q : ℕ → X) (F : T → Set X) (t : T) : ℕ → ℕ
  | 0 => if h : ∃ k, (F t ∩ ball (q k) 1).Nonempty then Nat.find h else 0
  | n + 1 =>
    if h : ∃ k, (F t ∩ (ball (q (selIndex q F t n)) (1 / 2 ^ n) ∩ ball (q k) (1 / 2 ^ (n + 1)))).Nonempty
    then Nat.find h else 0

/-- 定理 26.7 的证明：`x_n(t) = q_(k_n(t))`。 -/
noncomputable def selSeq (q : ℕ → X) (F : T → Set X) (t : T) (n : ℕ) : X := q (selIndex q F t n)

/-- 定理 26.7 的证明：`f(t)`，序列 `x_n(t)` 的极限（Mathlib 的 `limUnder`）。 -/
noncomputable def selPoint [Nonempty X] (q : ℕ → X) (F : T → Set X) (t : T) : X :=
  limUnder atTop (selSeq q F t)

variable {q : ℕ → X} {F : T → Set X}

/-- 定理 26.7 的证明（构造）：对 `n` 归纳，`k_n(t)` 有定义（定义中的"存在"成立），并且
`F(t) ∩ B(x_n(t), 2^(-n)) ≠ ∅`。 -/
theorem selIndex_spec (hq : DenseRange q) (hne : ∀ t, (F t).Nonempty) (t : T) (n : ℕ) :
    (F t ∩ ball (selSeq q F t n) (1 / 2 ^ n)).Nonempty := by
  classical
  induction n with
  | zero =>
    obtain ⟨y, hy⟩ := hne t
    have h : ∃ k, (F t ∩ ball (q k) 1).Nonempty := by
      obtain ⟨k, hk⟩ := hq.exists_dist_lt y one_pos
      exact ⟨k, y, hy, by rw [mem_ball]; exact hk⟩
    have := Nat.find_spec h
    simp only [selSeq, selIndex, dite_eq_left h, pow_zero, div_one]
    exact this
  | succ n ih =>
    obtain ⟨y, hyF, hyb⟩ := ih
    have h : ∃ k, (F t ∩ (ball (q (selIndex q F t n)) (1 / 2 ^ n) ∩
        ball (q k) (1 / 2 ^ (n + 1)))).Nonempty := by
      obtain ⟨k, hk⟩ := hq.exists_dist_lt y (by positivity : (0 : ℝ) < 1 / 2 ^ (n + 1))
      exact ⟨k, y, hyF, hyb, by rw [mem_ball]; exact hk⟩
    obtain ⟨z, hzF, -, hz⟩ := Nat.find_spec h
    refine ⟨z, hzF, ?_⟩
    simp only [selSeq, selIndex, dite_eq_left h]
    exact hz

/-- 定理 26.7 的证明：`k_(n+1)(t) = k`，当且仅当 `F(t) ∩ B(x_n(t), 2^(-n)) ∩ B(q_k, 2^(-(n+1))) ≠ ∅`，
并且对 `j < k` 这个集合是空集。 -/
theorem selIndex_succ_eq_iff (hq : DenseRange q) (hne : ∀ t, (F t).Nonempty) (t : T) (n k : ℕ) :
    selIndex q F t (n + 1) = k ↔
      (F t ∩ (ball (q (selIndex q F t n)) (1 / 2 ^ n) ∩ ball (q k) (1 / 2 ^ (n + 1)))).Nonempty ∧
        ∀ j < k, ¬ (F t ∩ (ball (q (selIndex q F t n)) (1 / 2 ^ n) ∩
          ball (q j) (1 / 2 ^ (n + 1)))).Nonempty := by
  have h : ∃ k, (F t ∩ (ball (q (selIndex q F t n)) (1 / 2 ^ n) ∩
      ball (q k) (1 / 2 ^ (n + 1)))).Nonempty := by
    obtain ⟨y, hyF, hyb⟩ := selIndex_spec hq hne t n
    obtain ⟨k, hk⟩ := hq.exists_dist_lt y (by positivity : (0 : ℝ) < 1 / 2 ^ (n + 1))
    exact ⟨k, y, hyF, hyb, by rw [mem_ball]; exact hk⟩
  classical
  rw [selIndex, dite_eq_left h, Nat.find_eq_iff]

/-- 定理 26.7 的证明：`k_0(t) = k`，当且仅当 `F(t) ∩ B(q_k, 1) ≠ ∅`，并且对 `j < k` 这个集合是空集。 -/
theorem selIndex_zero_eq_iff (hq : DenseRange q) (hne : ∀ t, (F t).Nonempty) (t : T) (k : ℕ) :
    selIndex q F t 0 = k ↔
      (F t ∩ ball (q k) 1).Nonempty ∧ ∀ j < k, ¬ (F t ∩ ball (q j) 1).Nonempty := by
  have h : ∃ k, (F t ∩ ball (q k) 1).Nonempty := by
    obtain ⟨y, hy⟩ := hne t
    obtain ⟨k, hk⟩ := hq.exists_dist_lt y one_pos
    exact ⟨k, y, hy, by rw [mem_ball]; exact hk⟩
  classical
  rw [selIndex, dite_eq_left h, Nat.find_eq_iff]

/-- 定理 26.7 的证明（收敛）：`d(x_n(t), x_(n+1)(t)) < 2^(-n+1)`。 -/
theorem dist_selSeq_succ_le (hq : DenseRange q) (hne : ∀ t, (F t).Nonempty) (t : T) (n : ℕ) :
    dist (selSeq q F t n) (selSeq q F t (n + 1)) ≤ 4 / 2 / 2 ^ n := by
  have h := (selIndex_succ_eq_iff hq hne t n (selIndex q F t (n + 1))).1 rfl
  obtain ⟨z, -, hz1, hz2⟩ := h.1
  rw [mem_ball] at hz1 hz2
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  calc dist (selSeq q F t n) (selSeq q F t (n + 1))
      ≤ dist z (selSeq q F t n) + dist z (selSeq q F t (n + 1)) := dist_triangle_left _ _ _
    _ ≤ 1 / 2 ^ n + 1 / 2 ^ (n + 1) := add_le_add hz1.le hz2.le
    _ ≤ 4 / 2 / 2 ^ n := by
      rw [pow_succ]
      have : (0 : ℝ) < 1 / 2 ^ n := by positivity
      field_simp
      linarith

/-- 定理 26.7 的证明：`(x_n(t))` 是 Cauchy 序列。 -/
theorem cauchySeq_selSeq (hq : DenseRange q) (hne : ∀ t, (F t).Nonempty) (t : T) :
    CauchySeq (selSeq q F t) :=
  cauchySeq_of_le_geometric_two (dist_selSeq_succ_le hq hne t)

variable [CompleteSpace X] [Nonempty X]

/-- 定理 26.7 的证明：`x_n(t)` 收敛到 `f(t)`。 -/
theorem tendsto_selSeq (hq : DenseRange q) (hne : ∀ t, (F t).Nonempty) (t : T) :
    Tendsto (selSeq q F t) atTop (𝓝 (selPoint q F t)) :=
  (cauchySeq_selSeq hq hne t).tendsto_limUnder

/-- 定理 26.7 的证明：`d(x_n(t), f(t)) ≤ 2^(-n+2)`。 -/
theorem dist_selSeq_selPoint_le (hq : DenseRange q) (hne : ∀ t, (F t).Nonempty) (t : T) (n : ℕ) :
    dist (selSeq q F t n) (selPoint q F t) ≤ 4 / 2 ^ n :=
  dist_le_of_le_geometric_two_of_tendsto (dist_selSeq_succ_le hq hne t) (tendsto_selSeq hq hne t) n

/-- 定理 26.7 的证明所用：对正数 `c`、`δ`，有 `n` 使 `c · 2^(-n) < δ`。 -/
theorem exists_div_pow_two_lt {c δ : ℝ} (hδ : 0 < δ) : ∃ n : ℕ, c / 2 ^ n < δ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < δ / (|c| + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, ?_⟩
  have hc : 0 < |c| + 1 := by positivity
  rw [div_pow, one_pow, lt_div_iff₀ hc] at hn
  calc c / 2 ^ n ≤ |c| / 2 ^ n := by gcongr; exact le_abs_self c
    _ ≤ (|c| + 1) / 2 ^ n := by gcongr; linarith
    _ = 1 / 2 ^ n * (|c| + 1) := by ring
    _ < δ := hn

/-- 定理 26.7 的证明：`f(t) ∈ F(t)`。`F(t)` 中有点与 `x_n(t)` 的距离小于 `2^(-n)`，它与 `f(t)` 的距离
小于 `2^(-n) + 2^(-n+2)`；所以 `f(t)` 属于 `F(t)` 的闭包，即 `F(t)`。 -/
theorem selPoint_mem (hq : DenseRange q) (hne : ∀ t, (F t).Nonempty) (hclosed : ∀ t, IsClosed (F t))
    (t : T) : selPoint q F t ∈ F t := by
  rw [← (hclosed t).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_div_pow_two_lt (c := 5) hε
  obtain ⟨z, hzF, hz⟩ := selIndex_spec hq hne t n
  rw [mem_ball] at hz
  refine ⟨z, hzF, ?_⟩
  calc dist (selPoint q F t) z ≤ dist (selPoint q F t) (selSeq q F t n) + dist z (selSeq q F t n) :=
        dist_triangle_right _ _ _
    _ < 4 / 2 ^ n + 1 / 2 ^ n := by
        rw [dist_comm]
        exact add_lt_add_of_le_of_lt (dist_selSeq_selPoint_le hq hne t n) hz
    _ = 5 / 2 ^ n := by ring
    _ < ε := hn

end Construction

section Measurability

variable {T : Type u} {X : Type v} [MetricSpace X] {q : ℕ → X} {F : T → Set X}

/-- 定理 26.7 的证明：每个 `{t | k_n(t) = k}` 属于 `𝒜`。`{t | k_0(t) = k} = A_k \ ⋃_(j<k) A_j`，
`{t | k_(n+1)(t) = k} = ⋃_i ({t | k_n(t) = i} ∩ (C_(i,k) \ ⋃_(j<k) C_(i,j)))`，对 `n` 归纳。 -/
theorem measurableSet_selIndex_eq (𝒜 : MeasurableSpace T) (hF : IsMeasurableSetValued 𝒜 F)
    (hq : DenseRange q) (hne : ∀ t, (F t).Nonempty) (n k : ℕ) :
    MeasurableSet[𝒜] {t | selIndex q F t n = k} := by
  induction n generalizing k with
  | zero =>
    have : {t | selIndex q F t 0 = k} =
        {t | (F t ∩ ball (q k) 1).Nonempty} ∩ ⋂ j ∈ Iio k, {t | (F t ∩ ball (q j) 1).Nonempty}ᶜ := by
      ext t
      simp only [mem_ofPred_eq, selIndex_zero_eq_iff hq hne, mem_inter_iff, mem_iInter, mem_Iio,
        mem_compl_iff]
    rw [this]
    exact (hF _ isOpen_ball).inter
      (MeasurableSet.biInter (to_countable _) fun j _ => (hF _ isOpen_ball).compl)
  | succ n ih =>
    let C : ℕ → ℕ → Set T := fun i j =>
      {t | (F t ∩ (ball (q i) (1 / 2 ^ n) ∩ ball (q j) (1 / 2 ^ (n + 1)))).Nonempty}
    have hC : ∀ i j, MeasurableSet[𝒜] (C i j) := fun i j => hF _ (isOpen_ball.inter isOpen_ball)
    have : {t | selIndex q F t (n + 1) = k} =
        ⋃ i, ({t | selIndex q F t n = i} ∩ (C i k ∩ ⋂ j ∈ Iio k, (C i j)ᶜ)) := by
      ext t
      simp only [mem_ofPred_eq, selIndex_succ_eq_iff hq hne, mem_iUnion, mem_inter_iff,
        mem_iInter, mem_Iio, mem_compl_iff, C]
      constructor
      · rintro h
        exact ⟨_, rfl, h⟩
      · rintro ⟨i, rfl, h⟩
        exact h
    rw [this]
    exact MeasurableSet.iUnion fun i => (ih i).inter ((hC i k).inter
      (MeasurableSet.biInter (to_countable _) fun j _ => (hC i j).compl))

/-- 定理 26.7 的证明：对 `X` 的任何子集 `W`，`{t | x_n(t) ∈ W}` 是可数多个 `{t | k_n(t) = k}`
（`q_k ∈ W`）的并，属于 `𝒜`。 -/
theorem measurableSet_selSeq_mem (𝒜 : MeasurableSpace T) (hF : IsMeasurableSetValued 𝒜 F)
    (hq : DenseRange q) (hne : ∀ t, (F t).Nonempty) (n : ℕ) (W : Set X) :
    MeasurableSet[𝒜] {t | selSeq q F t n ∈ W} := by
  have : {t | selSeq q F t n ∈ W} = ⋃ k ∈ {k | q k ∈ W}, {t | selIndex q F t n = k} := by
    ext t
    simp only [selSeq, mem_ofPred_eq, mem_iUnion, exists_prop]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨k, hk, hk'⟩ => hk' ▸ hk⟩
  rw [this]
  exact MeasurableSet.biUnion (to_countable _) fun k _ =>
    measurableSet_selIndex_eq 𝒜 hF hq hne n k

/-- 定理 26.7 的证明：`f` 是 `𝒜`-可测的。对开集 `U`，令 `W_n = {y | B(y, 2^(-n+3)) ⊆ U}`，则
`f⁻¹[U] = ⋃_n {t | x_n(t) ∈ W_n}`。 -/
theorem isMeasurableFun_selPoint [CompleteSpace X] [Nonempty X] (𝒜 : MeasurableSpace T)
    (hF : IsMeasurableSetValued 𝒜 F) (hq : DenseRange q) (hne : ∀ t, (F t).Nonempty) :
    IsMeasurableFun 𝒜 (selPoint q F) := by
  intro U hU
  let W : ℕ → Set X := fun n => {y | ball y (8 / 2 ^ n) ⊆ U}
  have : selPoint q F ⁻¹' U = ⋃ n, {t | selSeq q F t n ∈ W n} := by
    ext t
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, W]
    constructor
    · intro ht
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU _ ht
      obtain ⟨n, hn⟩ := exists_div_pow_two_lt (c := 12) hδ
      refine ⟨n, fun z hz => hball ?_⟩
      rw [mem_ball] at hz ⊢
      calc dist z (selPoint q F t) ≤ dist z (selSeq q F t n) + dist (selSeq q F t n) (selPoint q F t) :=
            dist_triangle _ _ _
        _ < 8 / 2 ^ n + 4 / 2 ^ n :=
            add_lt_add_of_lt_of_le hz (dist_selSeq_selPoint_le hq hne t n)
        _ = 12 / 2 ^ n := by ring
        _ < δ := hn
    · rintro ⟨n, hn⟩
      apply hn
      rw [mem_ball, dist_comm]
      calc dist (selSeq q F t n) (selPoint q F t) ≤ 4 / 2 ^ n := dist_selSeq_selPoint_le hq hne t n
        _ < 8 / 2 ^ n := by gcongr; norm_num
  rw [this]
  exact MeasurableSet.iUnion fun n => measurableSet_selSeq_mem 𝒜 hF hq hne n (W n)

/-- 定理 26.7 在完备度量空间中的形式：`q` 是 `X` 的稠密序列，`F` 是 `𝒜`-可测的集值映射，每个 `F(t)` 是
非空闭集。则 `f = selPoint q F` 是 `F` 的 `𝒜`-可测的选择函数。 -/
theorem exists_measurable_selection_of_denseSeq [CompleteSpace X] [Nonempty X]
    (𝒜 : MeasurableSpace T) (q : ℕ → X) (hq : DenseRange q) (F : T → Set X)
    (hF : IsMeasurableSetValued 𝒜 F) (hclosed : ∀ t, IsClosed (F t)) (hne : ∀ t, (F t).Nonempty) :
    IsSelection F (selPoint q F) ∧ IsMeasurableFun 𝒜 (selPoint q F) :=
  ⟨selPoint_mem hq hne hclosed, isMeasurableFun_selPoint 𝒜 hF hq hne⟩

end Measurability

/-- 定理 26.7（Kuratowski–Ryll-Nardzewski 可测选择定理）：设 `𝒜` 是集合 `T` 上的 σ-代数，`X` 是波兰
空间，`F` 是从 `T` 到 `X` 的 `𝒜`-可测的集值映射，每个 `F(t)` 都是非空闭集。则 `F` 有 `𝒜`-可测的
选择函数。 -/
theorem exists_measurable_selection {T : Type u} (𝒜 : MeasurableSpace T) {X : Type v}
    [TopologicalSpace X] [PolishSpace X] (F : T → Set X) (hF : IsMeasurableSetValued 𝒜 F)
    (hclosed : ∀ t, IsClosed (F t)) (hne : ∀ t, (F t).Nonempty) :
    ∃ f : T → X, IsSelection F f ∧ IsMeasurableFun 𝒜 f := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t₀⟩⟩
  · -- `T` 为空：空函数就是所求的选择函数。
    refine ⟨fun t => isEmptyElim t, fun t => isEmptyElim t, fun U _ => ?_⟩
    rw [eq_empty_of_isEmpty (_ ⁻¹' U)]
    exact MeasurableSet.empty
  · -- 取定给出拓扑的完备度量和稠密序列。
    obtain ⟨y₀, -⟩ := hne t₀
    have : Nonempty X := ⟨y₀⟩
    let := TopologicalSpace.upgradeIsCompletelyMetrizable X
    obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq X
    exact ⟨selPoint q F, exists_measurable_selection_of_denseSeq 𝒜 q hq F hF hclosed hne⟩

end AC.Ch26
