import Mathlib.Probability.Kernel.Defs
import AC.Ch26.Applications

/-!
# 随机控制与可测的决策规则（命题 41.2，定理 41.5）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 截线、决策规则、`g*`、普遍可测沿用第 26 章：`AC.Ch26.slice`、`AC.Ch26.IsDecisionRule`、
  `AC.Ch26.optimalCost`、`AC.Ch26.IsUniversallyMeasurable` 和 `AC.Ch26.IsUniversallyMeasurableFun`；后者要求定义域
  与值域在同一层，`g*` 取实数值，所以命题 41.2 的空间取在 `Type` 中。解析集是第 25 章的 `AC.Ch25.IsAnalytic`。`g` 写成定义在
  `X × Y` 上、只用它在 `D` 上的值的函数，与第 26 章相同。
* 积分：`μ` 是 `X` 的 Borel 集上的概率测度（Mathlib 的 `Measure X`，`[BorelSpace X]`）。有下界 `c` 的函数 `h`
  的积分 `∫ h dμ` 是 `c + ∫⁻ (h - c) dμ`，`∫⁻` 是 Mathlib 的 `lintegral`；它对每个函数都有定义，对普遍可测的
  函数等于正文按 `μ` 在普遍可测集上的延拓算出的积分。陈述中不等式两边都减去同一个 `c`，与正文的不等式等价。
* 命题 41.2 第 2 条照正文证明：逐点不等式加上 Mathlib 的 `lintegral_mono`，只用到下界 `hc` 和决策规则 `hφ`；
  正文这一条的其余四个假设（`D` 是 Borel 集、截线非空、`g` 是 Borel 函数、`x ↦ g(x, φ(x))` 普遍可测）写在
  陈述中而不用。把 `g*` 的 `∫⁻` 读作正文的积分要用到第 1 条。第 2 条没有依赖选择公理的前提。第 1 条和第 3 条
  只有陈述，写成以依赖选择公理为前提的蕴含，与第 26 章的命题 26.2 相同。
* 空间取在 `Type` 中，前提是 `DependentChoice.{0}`；定理 41.5 没有同层的限制，取在 `Type` 中只是为了与
  命题 41.2 一致。每个波兰空间同胚于 `ℝ^ℕ` 的一个闭子空间，Borel、解析、
  普遍可测和积分在同胚下不变，所以这不损失内容。
* 定理 41.5 只有陈述。转移概率 `p(· | x, u)` 是 Mathlib 的 `ProbabilityTheory.Kernel (S × C) W`，带
  `IsMarkovKernel`；Mathlib 要求 `(x, u) ↦ p(· | x, u)` 对 Giry σ-代数可测，由 `Measure.measurable_of_measurable_coe`
  和 `ProbabilityTheory.Kernel.measurable_coe`，这与正文的"对每个 Borel 集 `B`，`(x, u) ↦ p(B | x, u)` 是 Borel
  函数"等价；这里还用到 `S × C` 上的乘积 σ-代数就是它的 Borel σ-代数（两个空间都是波兰空间）。`f`、`g` 的
  可测性也对乘积 σ-代数而言。`J_K` 减去 `K c` 后是 `dpValue … K`，取值在 `[0, ∞]` 中；决策方案 `φ` 从初始状态
  出发的期望代价减去 `N c` 后是 `planCost … φ N N`，写成从最后一步往前逐步取积分的递推，它等于总代价的期望
  是迭代积分的性质，不是正文的步骤。实例参数 `[Nonempty C]` 是正文的假设"`C` 非空"。
-/

namespace AC.Ch41

open Set MeasureTheory ProbabilityTheory
open AC.Ch26 (slice IsDecisionRule optimalCost IsUniversallyMeasurableFun)
open scoped ENNReal

/-! ## 命题 41.2 -/

/-- 命题 41.2 的证明所用：`g` 在 `D` 上有下界 `c` 时，`g*(x) ≤ g(x, y)` 对每个 `y ∈ D_x` 成立。 -/
theorem optimalCost_le {X Y : Type} {D : Set (X × Y)} {g : X × Y → ℝ} {c : ℝ}
    (hc : ∀ p ∈ D, c ≤ g p) {x : X} {y : Y} (hy : (x, y) ∈ D) : optimalCost D g x ≤ g (x, y) :=
  csInf_le ⟨c, by rintro _ ⟨y', hy', rfl⟩; exact hc _ hy'⟩ ⟨y, hy, rfl⟩

/-- 命题 41.2 第 1 条的陈述：设依赖选择公理成立，`X`、`Y` 是波兰空间，`D ⊆ X × Y` 是 Borel 集，每条截线 `D_x`
非空，`g : D → ℝ` 是有下界的 Borel 函数。则 `g*` 普遍可测。 -/
def OptimalCostUniversallyMeasurable : Prop :=
  AC.DependentChoice.{0} →
    ∀ (X Y : Type) [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
      (D : Set (X × Y)) (g : X × Y → ℝ), MeasurableSet[borel (X × Y)] D →
      (∀ x, (slice D x).Nonempty) →
      (∀ V : Set ℝ, IsOpen V → MeasurableSet[borel (X × Y)] (D ∩ g ⁻¹' V)) →
      (∃ c, ∀ p ∈ D, c ≤ g p) → IsUniversallyMeasurableFun (optimalCost D g)

/-- 命题 41.2 第 2 条：在命题 41.2 的假设下，`μ` 是 `X` 的 Borel 集上的概率测度，`c` 是 `g` 在 `D` 上的下界。
对每个决策规则 `φ`，如果 `x ↦ g(x, φ(x))` 普遍可测，那么 `∫ g(x, φ(x)) μ(dx) ≥ ∫ g* dμ`（两边都减去 `c`）。 -/
theorem lintegral_optimalCost_le {X Y : Type} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y]
    (D : Set (X × Y)) (g : X × Y → ℝ) (_hD : MeasurableSet[borel (X × Y)] D)
    (_hne : ∀ x, (slice D x).Nonempty)
    (_hg : ∀ V : Set ℝ, IsOpen V → MeasurableSet[borel (X × Y)] (D ∩ g ⁻¹' V))
    {c : ℝ} (hc : ∀ p ∈ D, c ≤ g p) (μ : Measure X) [IsProbabilityMeasure μ]
    (φ : X → Y) (hφ : IsDecisionRule D φ) (_hm : IsUniversallyMeasurableFun fun x => g (x, φ x)) :
    ∫⁻ x, ENNReal.ofReal (optimalCost D g x - c) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (g (x, φ x) - c) ∂μ :=
  -- 每个 `x` 都满足 `g(x, φ(x)) ≥ g*(x)`，积分保持不等式。
  lintegral_mono fun x => ENNReal.ofReal_le_ofReal (sub_le_sub_right (optimalCost_le hc (hφ x)) c)

/-- 命题 41.2 第 3 条的陈述：设依赖选择公理成立，在命题 41.2 的假设下，`μ` 是 `X` 的 Borel 集上的概率测度，
`c` 是 `g` 在 `D` 上的下界。则对每个 `ε > 0`，有决策规则 `φ`，使 `x ↦ g(x, φ(x))` 普遍可测，并且
`∫ g(x, φ(x)) μ(dx) ≤ ∫ g* dμ + ε`（两边都减去 `c`）。 -/
def MeasurableRuleNearOptimal : Prop :=
  AC.DependentChoice.{0} →
    ∀ (X Y : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      [TopologicalSpace Y] [PolishSpace Y]
      (D : Set (X × Y)) (g : X × Y → ℝ), MeasurableSet[borel (X × Y)] D →
      (∀ x, (slice D x).Nonempty) →
      (∀ V : Set ℝ, IsOpen V → MeasurableSet[borel (X × Y)] (D ∩ g ⁻¹' V)) →
      ∀ c : ℝ, (∀ p ∈ D, c ≤ g p) → ∀ μ : Measure X, IsProbabilityMeasure μ → ∀ ε > 0,
        ∃ φ : X → Y, IsDecisionRule D φ ∧ IsUniversallyMeasurableFun (fun x => g (x, φ x)) ∧
          ∫⁻ x, ENNReal.ofReal (g (x, φ x) - c) ∂μ ≤
            ∫⁻ x, ENNReal.ofReal (optimalCost D g x - c) ∂μ + ENNReal.ofReal ε

/-! ## 定理 41.5 -/

section DynamicProgramming

variable {S C W : Type} [MeasurableSpace S] [MeasurableSpace C] [MeasurableSpace W]

/-- 定理 41.5：`J_K - K c`，`J_0 = 0`，`J_{K+1}(x) = inf_u ∫ (g(x, u, w) + J_K(f(x, u, w))) p(dw | x, u)`；
每一步的代价减去下界 `c`。 -/
noncomputable def dpValue (f : S × C × W → S) (g : S × C × W → ℝ) (c : ℝ) (p : Kernel (S × C) W) :
    ℕ → S → ℝ≥0∞
  | 0 => fun _ => 0
  | K + 1 => fun x => ⨅ u : C,
      ∫⁻ w, (ENNReal.ofReal (g (x, u, w) - c) + dpValue f g c p K (f (x, u, w))) ∂(p (x, u))

/-- 定理 41.5：第 `K + 1` 个式子中在行动 `u` 处的积分，`J_{K+1}(x)` 是它对 `u` 的下确界。 -/
noncomputable def dpIntegrand (f : S × C × W → S) (g : S × C × W → ℝ) (c : ℝ) (p : Kernel (S × C) W)
    (K : ℕ) (x : S) (u : C) : ℝ≥0∞ :=
  ∫⁻ w, (ENNReal.ofReal (g (x, u, w) - c) + dpValue f g c p K (f (x, u, w))) ∂(p (x, u))

/-- 定理 41.5：决策方案 `φ_0, …, φ_{N-1}` 在还剩 `K` 步时从状态 `x` 出发的期望代价（减去 `K c`）。第 `N - K`
步采取行动 `u = φ_{N-K}(x)`，代价 `g(x, u, w)`，转到 `f(x, u, w)`，`w` 按 `p(· | x, u)` 产生。`K = N` 时是从
初始状态 `x` 出发的期望代价。 -/
noncomputable def planCost (f : S × C × W → S) (g : S × C × W → ℝ) (c : ℝ) (p : Kernel (S × C) W)
    (φ : ℕ → S → C) (N : ℕ) : ℕ → S → ℝ≥0∞
  | 0 => fun _ => 0
  | K + 1 => fun x =>
      ∫⁻ w, (ENNReal.ofReal (g (x, φ (N - (K + 1)) x, w) - c) +
        planCost f g c p φ N K (f (x, φ (N - (K + 1)) x, w))) ∂(p (x, φ (N - (K + 1)) x))

end DynamicProgramming

/-- 定理 41.5 第 1 条的陈述：设依赖选择公理成立，`S`、`C`、`W` 是波兰空间（`C` 非空），`f`、`g` 是 Borel 函数，
`g` 有下界 `c`，`p` 是 Borel 的转移概率，`N` 是正整数。则对每个 `K ≤ N` 和实数 `r`，`{x | J_K(x) < r}` 是
解析集；`J_N(x)` 等于从 `x` 出发、对全体（各步都普遍可测的）决策方案取下确界得到的期望代价。 -/
def DynamicProgrammingValue : Prop :=
  AC.DependentChoice.{0} →
    ∀ (S C W : Type) [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
      [TopologicalSpace C] [PolishSpace C] [MeasurableSpace C] [BorelSpace C] [Nonempty C]
      [TopologicalSpace W] [PolishSpace W] [MeasurableSpace W] [BorelSpace W]
      (f : S × C × W → S) (g : S × C × W → ℝ) (c : ℝ) (p : Kernel (S × C) W) [IsMarkovKernel p]
      (N : ℕ), Measurable f → Measurable g → (∀ z, c ≤ g z) → 0 < N →
      (∀ K ≤ N, ∀ r : ℝ, Ch25.IsAnalytic {x | dpValue f g c p K x < ENNReal.ofReal r}) ∧
      ∀ x, dpValue f g c p N x =
        ⨅ (φ : ℕ → S → C) (_ : ∀ k < N, IsUniversallyMeasurableFun (φ k)), planCost f g c p φ N N x

/-- 定理 41.5 第 2 条的陈述：在第 1 条的假设下，对每个 `ε > 0`，有各步都普遍可测的决策方案，从每个初始状态
`x` 出发的期望代价都不超过 `J_N(x) + ε`。 -/
def DynamicProgrammingNearOptimal : Prop :=
  AC.DependentChoice.{0} →
    ∀ (S C W : Type) [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
      [TopologicalSpace C] [PolishSpace C] [MeasurableSpace C] [BorelSpace C] [Nonempty C]
      [TopologicalSpace W] [PolishSpace W] [MeasurableSpace W] [BorelSpace W]
      (f : S × C × W → S) (g : S × C × W → ℝ) (c : ℝ) (p : Kernel (S × C) W) [IsMarkovKernel p]
      (N : ℕ), Measurable f → Measurable g → (∀ z, c ≤ g z) → 0 < N →
      ∀ ε > 0, ∃ φ : ℕ → S → C, (∀ k < N, IsUniversallyMeasurableFun (φ k)) ∧
        ∀ x, planCost f g c p φ N N x ≤ dpValue f g c p N x + ENNReal.ofReal ε

/-- 定理 41.5 第 3 条的陈述：在第 1 条的假设下，如果每个下确界都能达到，就有各步都普遍可测的决策方案，对每个
`K` 和 `x`，`φ_{N-K}(x)` 达到第 `K` 个式子中的下确界；它从每个初始状态出发的期望代价都是 `J_N(x)`。 -/
def DynamicProgrammingOptimal : Prop :=
  AC.DependentChoice.{0} →
    ∀ (S C W : Type) [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
      [TopologicalSpace C] [PolishSpace C] [MeasurableSpace C] [BorelSpace C] [Nonempty C]
      [TopologicalSpace W] [PolishSpace W] [MeasurableSpace W] [BorelSpace W]
      (f : S × C × W → S) (g : S × C × W → ℝ) (c : ℝ) (p : Kernel (S × C) W) [IsMarkovKernel p]
      (N : ℕ), Measurable f → Measurable g → (∀ z, c ≤ g z) → 0 < N →
      (∀ K < N, ∀ x, ∃ u, dpIntegrand f g c p K x u = dpValue f g c p (K + 1) x) →
      ∃ φ : ℕ → S → C, (∀ k < N, IsUniversallyMeasurableFun (φ k)) ∧
        (∀ K < N, ∀ x, dpIntegrand f g c p K x (φ (N - (K + 1)) x) = dpValue f g c p (K + 1) x) ∧
        ∀ x, planCost f g c p φ N N x = dpValue f g c p N x

end AC.Ch41
