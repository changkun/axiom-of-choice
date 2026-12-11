import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Combinatorics.SetFamily.Shatter
import AC.Defs
import AC.Sec05

/-!
# 假设类、可学习性、VC 维、EMX 问题与压缩方案（定义 44.1 至 44.4）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 集合 `X` 写成类型，它的子集是 `Set X`，假设类是 `Set (Set X)` 的元素。
* 定义 44.1：`X` 上的 σ-代数是 Mathlib 的 `MeasurableSpace X`，概率测度是带 `IsProbabilityMeasure`
  的 `Measure X`；Mathlib 的测度对每个子集都有值，在 σ-代数的成员上它就是正文的测度。
  `X^n` 是 `Fin n → X`，它的乘积 σ-代数是 Mathlib 的 `MeasurableSpace.pi`，`μ^n` 是 Mathlib 的
  `Measure.pi (fun _ => μ)`：在每个乘积 `B₁ × ⋯ × Bₙ` 上取值 `μ(B₁)⋯μ(Bₙ)` 的测度
  （`Measure.pi_pi`）。样本的标签 `1`、`0` 写成 `true`、`false`。学习规则 `A` 只看带标签的样本，
  `A n S` 是它在长为 `n` 的样本 `S` 上的值，`A(x̄, c)` 是 `A n (labeled c x)`。对称差是 Mathlib 的 `∆`。
* 定义 44.2：Mathlib 的 `Finset.Shatters` 和 `Finset.vcDim` 只对有限多个有限集组成的族定义；
  正文的类是无穷的族，这里按正文另写 `Shatters` 和 `HasVCDim`，`shatters_iff_finset` 和
  `hasVCDim_iff_vcDim` 说明对有限的族两者一致。
* 定义 44.3：有可数支撑的分布是 Mathlib 的 `PMF X`：函数 `p : X → [0, ∞]`，总和为 `1`；它的值不超过 `1`
  （`PMF.coe_le_one`），支撑可数（`PMF.support_countable`），所以它就是正文的分布。`μ(B)` 是
  `p.toOuterMeasure B`，即 `∑_{x ∈ B} p(x)`（`PMF.toOuterMeasure_apply`），`μ^n` 照正文写成 `pmassPow`。
  `μ(G(x̄)) ≤ sup μ(h) - ε` 移项写成 `μ(G(x̄)) + ε ≤ sup μ(h)`，两边都是有限的数，两者等价。
* 定义 44.4：序列写成 Mathlib 的 `List X`，有限子集写成 `Finset X`。`ρ` 对每个列表都有定义，
  只有长度不超过 `d` 的列表上的值起作用。
-/

namespace AC.Ch44

open MeasureTheory Set
open scoped ENNReal symmDiff

universe u

variable {X : Type u}

/-! ## 定义 44.1 -/

/-- 定义 44.1：由目标 `c` 标注的样本，第 `i` 项是 `(xᵢ, χ_c(xᵢ))`，标签 `1`、`0` 写成 `true`、`false`。 -/
noncomputable def labeled (c : Set X) {n : ℕ} (x : Fin n → X) : Fin n → X × Bool :=
  fun i => (x i, @decide (x i ∈ c) (Classical.propDecidable _))

/-- 定义 44.1：`labeled c x` 的第 `i` 个标签是 `true`，当且仅当 `xᵢ ∈ c`。 -/
theorem labeled_snd (c : Set X) {n : ℕ} (x : Fin n → X) (i : Fin n) :
    (labeled c x i).2 = true ↔ x i ∈ c := by
  simp [labeled]

/-- 定义 44.1：学习规则的类型：把长为 `n` 的带标签样本送到 `X` 的一个子集。 -/
abbrev Rule (X : Type u) := (n : ℕ) → (Fin n → X × Bool) → Set X

/-- 定义 44.1：假设类，即由可测集组成的非空族。 -/
def IsHypothesisClass [MeasurableSpace X] (ℋ : Set (Set X)) : Prop :=
  ℋ.Nonempty ∧ ∀ h ∈ ℋ, MeasurableSet h

/-- 定义 44.1：`A` 是 `ℋ` 的学习规则：在由 `ℋ` 的成员标注的每个样本上，`A` 的值属于 `ℋ`。 -/
def IsLearningRule (ℋ : Set (Set X)) (A : Rule X) : Prop :=
  ∀ c ∈ ℋ, ∀ (n : ℕ) (x : Fin n → X), A n (labeled c x) ∈ ℋ

/-- 定义 44.1：`A` 以样本量 `N ε δ` 学会 `ℋ`：对每对 `0 < ε, δ < 1`、每个概率测度 `μ` 和每个 `c ∈ ℋ`，
误差大于 `ε` 的样本组成的集合包含于 `X^{N ε δ}` 的一个 `μ^{N ε δ}` 测度不超过 `δ` 的可测集。 -/
def LearnsWith [MeasurableSpace X] (ℋ : Set (Set X)) (A : Rule X) (N : ℝ → ℝ → ℕ) : Prop :=
  IsLearningRule ℋ A ∧
    ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      ∀ (μ : Measure X) [IsProbabilityMeasure μ], ∀ c ∈ ℋ,
        ∃ Q : Set (Fin (N ε δ) → X), MeasurableSet Q ∧
          Measure.pi (fun _ => μ) Q ≤ ENNReal.ofReal δ ∧
          {x | ENNReal.ofReal ε < μ (A _ (labeled c x) ∆ c)} ⊆ Q

/-- 定义 44.1：`ℋ` 是可学习的：有学习规则以某个样本量学会它。 -/
def Learnable [MeasurableSpace X] (ℋ : Set (Set X)) : Prop :=
  ∃ (A : Rule X) (N : ℝ → ℝ → ℕ), LearnsWith ℋ A N

/-! ## 定义 44.2 -/

/-- 定义 44.2：`ℋ` 打散有限集 `S`：`S` 的每个子集 `T` 都能写成 `S ∩ h`（`h ∈ ℋ`）。 -/
def Shatters (ℋ : Set (Set X)) (S : Finset X) : Prop :=
  ∀ T : Finset X, T ⊆ S → ∃ h ∈ ℋ, (S : Set X) ∩ h = T

/-- 定义 44.2：`VC(ℋ) = d`：有被 `ℋ` 打散的 `d` 元集，被打散的有限集至多有 `d` 个元素。 -/
def HasVCDim (ℋ : Set (Set X)) (d : ℕ) : Prop :=
  (∃ S : Finset X, Shatters ℋ S ∧ S.card = d) ∧ ∀ S : Finset X, Shatters ℋ S → S.card ≤ d

/-- 定义 44.2：`VC(ℋ)` 无穷：`ℋ` 打散任意大的有限集。 -/
def InfiniteVCDim (ℋ : Set (Set X)) : Prop :=
  ∀ n : ℕ, ∃ S : Finset X, Shatters ℋ S ∧ n ≤ S.card

/-- 定义 44.2：对有限多个有限集组成的族 `𝒜`，`Shatters` 就是 Mathlib 的 `Finset.Shatters`。 -/
theorem shatters_iff_finset [DecidableEq X] (𝒜 : Finset (Finset X)) (S : Finset X) :
    Shatters {h : Set X | ∃ u ∈ 𝒜, h = ↑u} S ↔ 𝒜.Shatters S := by
  constructor
  · intro h T hT
    obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := h T hT
    exact ⟨u, hu, by exact_mod_cast he⟩
  · intro h T hT
    obtain ⟨u, hu, he⟩ := h hT
    exact ⟨(u : Set X), ⟨u, hu, rfl⟩, by rw [← he]; push_cast; rfl⟩

/-- 定义 44.2：对有限多个有限集组成的非空族 `𝒜`，`HasVCDim` 就是 Mathlib 的 `Finset.vcDim`。 -/
theorem hasVCDim_iff_vcDim [DecidableEq X] (𝒜 : Finset (Finset X)) (h𝒜 : 𝒜.Nonempty) (d : ℕ) :
    HasVCDim {h : Set X | ∃ u ∈ 𝒜, h = ↑u} d ↔ 𝒜.vcDim = d := by
  simp only [HasVCDim, shatters_iff_finset]
  have hne : 𝒜.shatterer.Nonempty := ⟨∅, Finset.mem_shatterer.2 (Finset.shatters_empty.2 h𝒜)⟩
  obtain ⟨S₀, hS₀, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  have hvc : 𝒜.vcDim = S₀.card := hmax
  constructor
  · rintro ⟨⟨S, hS, rfl⟩, hle⟩
    exact le_antisymm (hvc ▸ hle S₀ (Finset.mem_shatterer.1 hS₀)) (hS.card_le_vcDim)
  · intro h
    refine ⟨⟨S₀, Finset.mem_shatterer.1 hS₀, hvc ▸ h⟩, fun S hS => h ▸ hS.card_le_vcDim⟩

/-! ## 相符的学习规则与普遍可分（44.1 节） -/

/-- 44.1 节：`A` 是 `ℋ` 的相符的学习规则：对每个目标 `c ∈ ℋ` 和每个样本，`A(x̄, c)` 与 `c` 在样本点上
相同，即 `A(x̄, c) ∩ {x₁, …, xₙ} = c ∩ {x₁, …, xₙ}`。 -/
def IsConsistent (ℋ : Set (Set X)) (A : Rule X) : Prop :=
  ∀ c ∈ ℋ, ∀ (n : ℕ) (x : Fin n → X), A n (labeled c x) ∩ range x = c ∩ range x

/-- 44.1 节：`ℋ` 普遍可分：有可数的 `ℋ₀ ⊆ ℋ`，使每个 `h ∈ ℋ` 是 `ℋ₀` 中某一列 `h₀, h₁, …` 的逐点极限：
对每个 `x`，从某一项起 `x ∈ hᵢ` 当且仅当 `x ∈ h`。可数是第 0.5 节的 `IsCountable`。 -/
def UniversallySeparable (ℋ : Set (Set X)) : Prop :=
  ∃ ℋ₀ ⊆ ℋ, AC.Sec05.IsCountable ℋ₀ ∧ ∀ h ∈ ℋ, ∃ s : ℕ → Set X, (∀ i, s i ∈ ℋ₀) ∧
    ∀ x, ∃ N, ∀ i, N ≤ i → (x ∈ s i ↔ x ∈ h)

/-! ## 定义 44.3 -/

/-- 定义 44.3：`X` 的全体有限子集组成的类 `[X]^{<ω}`。 -/
def finiteSets (X : Type u) : Set (Set X) := {h | h.Finite}

/-- 定义 44.3：分布 `p` 的 `n` 次幂在 `B ⊆ X^n` 上的值 `μ^n(B) = ∑_{x̄ ∈ B} p(x₁)⋯p(xₙ)`。 -/
noncomputable def pmassPow (p : PMF X) (n : ℕ) (B : Set (Fin n → X)) : ℝ≥0∞ :=
  ∑' x, B.indicator (fun x => ∏ i, p (x i)) x

/-- 定义 44.3：`G` 对 `(ε, δ)` 解决了 `ℋ` 的 EMX 问题：`G` 把每个有限序列送到 `ℋ` 的成员，
并且有 `n`，使每个有可数支撑的分布 `p` 都满足 `μ^n({x̄ | μ(G(x̄)) ≤ sup_{h ∈ ℋ} μ(h) - ε}) ≤ δ`。 -/
def SolvesEMX (ℋ : Set (Set X)) (G : (n : ℕ) → (Fin n → X) → Set X) (ε δ : ℝ) : Prop :=
  (∀ (n : ℕ) (x : Fin n → X), G n x ∈ ℋ) ∧
    ∃ n : ℕ, ∀ p : PMF X,
      pmassPow p n {x | p.toOuterMeasure (G n x) + ENNReal.ofReal ε ≤ ⨆ h ∈ ℋ, p.toOuterMeasure h}
        ≤ ENNReal.ofReal δ

/-- 定义 44.3：`ℋ` 是 EMX 可学习的：对每对 `0 < ε, δ < 1` 都有对 `(ε, δ)` 解决 EMX 问题的 `G`。 -/
def EMXLearnable (ℋ : Set (Set X)) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 → ∃ G, SolvesEMX ℋ G ε δ

/-- 定义 44.3：`ℋ` 是弱 EMX 可学习的：有对 `(1/3, 1/3)` 解决 EMX 问题的 `G`。 -/
def WeakEMXLearnable (ℋ : Set (Set X)) : Prop :=
  ∃ G, SolvesEMX ℋ G (1 / 3) (1 / 3)

/-! ## 定义 44.4 -/

/-- 定义 44.4：`ρ` 是 `[X]^{<ω}` 的大小为 `d` 的单调压缩方案：`ρ` 在长度不超过 `d` 的序列上的值是有限集；
对 `X` 的每个有限子集 `S`，有由 `S` 的元素组成、长度不超过 `d` 的序列 `σ` 使 `S ⊆ ρ(σ)`。 -/
def IsMonotoneScheme (d : ℕ) (ρ : List X → Set X) : Prop :=
  (∀ σ : List X, σ.length ≤ d → (ρ σ).Finite) ∧
    ∀ S : Finset X, ∃ σ : List X, σ.length ≤ d ∧ (∀ a ∈ σ, a ∈ S) ∧ (S : Set X) ⊆ ρ σ

/-- 定义 44.4：`ρ` 是 `[X]^{<ω}` 的 `k → d` 方案：只对元素不超过 `k` 个的有限集 `S` 要求有这样的 `σ`。 -/
def IsScheme (k d : ℕ) (ρ : List X → Set X) : Prop :=
  (∀ σ : List X, σ.length ≤ d → (ρ σ).Finite) ∧
    ∀ S : Finset X, S.card ≤ k → ∃ σ : List X, σ.length ≤ d ∧ (∀ a ∈ σ, a ∈ S) ∧ (S : Set X) ⊆ ρ σ

end AC.Ch44
