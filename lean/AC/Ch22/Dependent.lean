import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import AC.Defs
import AC.Ch07.Dependent
import AC.Sec06.Measure
import AC.Ch09.BanachSpace
import AC.Ch09.ClosedGraph

/-!
# 依赖选择公理给出的分析（定理 22.3 第 2 至 4 条）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

正文的证明思路是：依赖选择公理推出可数选择公理（定理 7.4，`AC.Ch07.countableChoice_of_dependentChoice`），
而各条都有只用可数选择公理的证明。这里的每个定理都以 `AC.DependentChoice` 为假设，照这个思路
把它换成可数选择公理，再引用前面各章只用可数选择公理的证明：

* 第 1 条是第 7 章的定理 7.6（`AC.Ch07.baire_of_dependentChoice`），这里没有新的声明。
* 第 2 条引用第 0.6 节定理 0.6.7 第 1、2 条的 `AC.Sec06.isOuterMeasure_lebesgueOuter` 和
  `AC.Sec06.lebesgue_sigmaAlgebra_measure`，`ℝ` 在第 `0` 层。
* 第 3 条：第 0.6 节对一般的度量空间只有说明，没有编号的定理，所以这里按那里的论证证明：
  可数选择公理从每个 `A ∩ B(x, 2^{-n})` 中取一个点；函数不连续时，从每个 `B(x, 2^{-n})` 中取一个
  像离 `f x` 不近的点。另一个方向在 ZF 中成立。
* 第 4 条引用第 9 章的 `AC.Ch09.uniformBoundedness_of_countableChoice`、
  `AC.Ch09.openMapping_of_countableChoice` 和 `AC.Ch09.closedGraph_of_countableChoice`，
  假设所在的层与那里相同。
* 第 5 条在 `AC.Ch22.Hilbert` 中。
-/

namespace AC.Ch22

universe u v w

open Set Filter Topology Metric MeasureTheory

/-! ### 第 2 条：Lebesgue 测度 -/

/-- 定理 22.3 第 2 条：设依赖选择公理成立，则 Lebesgue 外测度 `m*` 可数次可加，Lebesgue 可测集
组成包含全部 Borel 集的 σ-代数，Lebesgue 测度在其上可数可加。 -/
theorem lebesgue_of_dependentChoice (hDC : DependentChoice.{0}) :
    Sec06.IsOuterMeasure Sec06.lebesgueOuter ∧
      Sec06.IsSigmaAlgebra {E : Set ℝ | Sec06.IsLebesgueMeasurable E} ∧
      (∀ E : Set ℝ, MeasurableSet[borel ℝ] E → Sec06.IsLebesgueMeasurable E) ∧
      Sec06.IsMeasureOn {E : Set ℝ | Sec06.IsLebesgueMeasurable E} Sec06.lebesgueOuter := by
  -- 依赖选择公理推出可数选择公理（定理 7.4）。
  have hCC : CountableChoice.{0} := AC.Ch07.countableChoice_of_dependentChoice hDC
  exact ⟨Sec06.isOuterMeasure_lebesgueOuter hCC, Sec06.lebesgue_sigmaAlgebra_measure hCC⟩

/-! ### 第 3 条：序列与闭包、序列与连续 -/

/-- 定理 22.3 第 3 条的证明所用：设可数选择公理成立，在度量空间 `X` 中，`x` 属于 `A` 的闭包
当且仅当 `A` 中有序列收敛到 `x`。 -/
theorem mem_closure_iff_seq_of_countableChoice (hCC : CountableChoice.{u}) {X : Type u}
    [MetricSpace X] (A : Set X) (x : X) :
    x ∈ closure A ↔ ∃ s : ℕ → X, (∀ n, s n ∈ A) ∧ Tendsto s atTop (𝓝 x) := by
  constructor
  · intro hx
    -- 可数选择公理只用在这一步：从每个 `A ∩ B(x, 2^{-n})` 中取一个点。
    obtain ⟨s, hs⟩ := hCC (fun n => A ∩ ball x ((1 / 2) ^ n)) fun n => by
      obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx _ (by positivity : (0 : ℝ) < (1 / 2) ^ n)
      exact ⟨y, hy, by rw [mem_ball, dist_comm]; exact hxy⟩
    refine ⟨s, fun n => (hs n).1, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨N, fun n hn => (mem_ball.1 (hs n).2).trans_le
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans hN.le)⟩
  · -- `A` 中的序列的极限属于 `cl A`，这在 ZF 中成立。
    rintro ⟨s, hs, hlim⟩
    exact mem_closure_of_tendsto hlim (Eventually.of_forall hs)

/-- 定理 22.3 第 3 条的证明所用：设可数选择公理成立，度量空间之间的映射 `f` 连续，当且仅当它
序列连续：每个收敛到 `x` 的序列 `s`，`f (s n)` 收敛到 `f x`。 -/
theorem continuous_iff_seqContinuous_of_countableChoice (hCC : CountableChoice.{u}) {X : Type u}
    {Y : Type v} [MetricSpace X] [MetricSpace Y] (f : X → Y) :
    Continuous f ↔ ∀ (s : ℕ → X) (x : X), Tendsto s atTop (𝓝 x) →
      Tendsto (fun n => f (s n)) atTop (𝓝 (f x)) := by
  constructor
  · -- 连续映射序列连续，这在 ZF 中成立。
    intro hf s x hs
    exact (hf.tendsto x).comp hs
  · intro hseq
    rw [Metric.continuous_iff]
    intro x ε hε
    by_contra h
    push Not at h
    -- 可数选择公理只用在这一步：对每个 `n` 取 `s n`，`d(s n, x) < 2^{-n}`，`d(f (s n), f x) ≥ ε`。
    obtain ⟨s, hs⟩ := hCC (fun n => {a | dist a x < (1 / 2) ^ n ∧ ε ≤ dist (f a) (f x)})
      fun n => h _ (by positivity)
    have hlim : Tendsto s atTop (𝓝 x) := by
      refine Metric.tendsto_atTop.2 fun δ hδ => ?_
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨N, fun n hn => (hs n).1.trans_le
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans hN.le)⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hseq s x hlim) ε hε
    exact absurd (hN N le_rfl) (not_lt.2 (hs N).2)

/-- 定理 22.3 第 3 条：设依赖选择公理成立，在度量空间 `X` 中，`x` 属于 `A` 的闭包当且仅当 `A`
中有序列收敛到 `x`。 -/
theorem mem_closure_iff_seq_of_dependentChoice (hDC : DependentChoice.{u}) {X : Type u}
    [MetricSpace X] (A : Set X) (x : X) :
    x ∈ closure A ↔ ∃ s : ℕ → X, (∀ n, s n ∈ A) ∧ Tendsto s atTop (𝓝 x) :=
  mem_closure_iff_seq_of_countableChoice (AC.Ch07.countableChoice_of_dependentChoice hDC) A x

/-- 定理 22.3 第 3 条：设依赖选择公理成立，度量空间之间的映射连续当且仅当它序列连续。 -/
theorem continuous_iff_seqContinuous_of_dependentChoice (hDC : DependentChoice.{u}) {X : Type u}
    {Y : Type v} [MetricSpace X] [MetricSpace Y] (f : X → Y) :
    Continuous f ↔ ∀ (s : ℕ → X) (x : X), Tendsto s atTop (𝓝 x) →
      Tendsto (fun n => f (s n)) atTop (𝓝 (f x)) :=
  continuous_iff_seqContinuous_of_countableChoice (AC.Ch07.countableChoice_of_dependentChoice hDC) f

/-! ### 第 4 条：第 9 章的三个定理 -/

/-- 定理 22.3 第 4 条（定理 9.5，一致有界原理）：设依赖选择公理成立，`X` 是 Banach 空间，`Y` 是
赋范空间，一族有界线性算子 `T α` 在每个点上有界，则它们的范数有界。 -/
theorem uniformBoundedness_of_dependentChoice {𝕜 : Type w} [RCLike 𝕜]
    (hDC : DependentChoice.{max u v}) {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {A : Type u}
    (T : A → X →L[𝕜] Y) (h : ∀ x, BddAbove (range fun α => ‖T α x‖)) :
    BddAbove (range fun α => ‖T α‖) :=
  AC.Ch09.uniformBoundedness_of_countableChoice (AC.Ch07.countableChoice_of_dependentChoice hDC) T h

/-- 定理 22.3 第 4 条（定理 9.6，开映射定理）：设依赖选择公理成立，`X`、`Y` 是 Banach 空间，
`T : X → Y` 是满射的有界线性算子，则 `T` 把开集映成开集。 -/
theorem openMapping_of_dependentChoice {𝕜 : Type*} [RCLike 𝕜] (hDC : DependentChoice.{max u v})
    {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (T : X →L[𝕜] Y) (hsurj : Function.Surjective T) : IsOpenMap T :=
  AC.Ch09.openMapping_of_countableChoice (AC.Ch07.countableChoice_of_dependentChoice hDC) T hsurj

/-- 定理 22.3 第 4 条（定理 9.7，闭图像定理）：设依赖选择公理成立，`X`、`Y` 是 Banach 空间，
线性算子 `T : X → Y` 的图像是闭集，则 `T` 是有界线性算子。 -/
theorem closedGraph_of_dependentChoice {𝕜 : Type*} [RCLike 𝕜] (hDC : DependentChoice.{u})
    {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (T : X →ₗ[𝕜] Y) (hT : IsClosed (T.graph : Set (X × Y))) :
    ∃ c : ℝ, ∀ x, ‖T x‖ ≤ c * ‖x‖ :=
  AC.Ch09.closedGraph_of_countableChoice (AC.Ch07.countableChoice_of_dependentChoice hDC) T hT

end AC.Ch22
