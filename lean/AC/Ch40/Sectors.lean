import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.Bases
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# 不可分的空间与不等价的扇区（命题 40.2、命题 40.3 证明中的两步）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

Mathlib 没有 von Neumann 的无穷张量积，命题 40.2 本身没有 Lean 声明；命题 40.3 在
`AC.Ch40.Spin` 中，那里的两个扇区写成基的指标集上的 `ℓ²`。这里证明的是两个证明中的一步，
它们对任意的内积空间成立：

* 命题 40.2 证明中的"因此"一步：内积空间中如果有一族以 `{0,1}^ℕ`（`ℕ → Bool`）为指标的
  规范正交的向量，这个空间就不可分。证明照正文：两个不同的向量距离为 `√2`，对每个 `s` 取
  稠密序列中离 `u s` 小于 `√2/2` 的编号最小的点，得到 `ℕ → Bool` 到 `ℕ` 的单射，与 Cantor 定理
  矛盾。
* 命题 40.3 证明的第二段：两族算子 `A n`、`B n` 的前 `k` 个的平均在一个空间上趋于恒等映射，
  在另一个空间上趋于恒等映射的相反数，第一个空间非零，则两族算子不酉等价。
-/

namespace AC.Ch40

universe u v

open Filter Topology

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ## 命题 40.2 证明中的"因此"一步 -/

/-- 命题 40.2 的证明：规范正交的两个不同向量的距离是 `√2`。 -/
theorem dist_of_orthonormal {E : Type u} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {ι : Type v} {u : ι → E} (hu : Orthonormal 𝕜 u) {s t : ι} (hst : s ≠ t) :
    dist (u s) (u t) = √2 := by
  rw [dist_eq_norm]
  have h2 : ‖u s - u t‖ ^ 2 = 2 := by
    rw [@norm_sub_sq 𝕜, hu.norm_eq_one, hu.norm_eq_one, hu.inner_eq_zero hst]
    simp
    norm_num
  rw [← h2, Real.sqrt_sq (norm_nonneg _)]

/-- 命题 40.2 证明中的"因此"一步：内积空间 `E` 中有一族以 `{0,1}^ℕ` 为指标的两两正交的单位向量
`u s`，则 `E` 不可分。 -/
theorem not_separableSpace_of_orthonormal {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (u : (ℕ → Bool) → E) (hu : Orthonormal 𝕜 u) :
    ¬ TopologicalSpace.SeparableSpace E := by
  classical
  intro hsep
  -- 取一个值域稠密的序列 `e`。
  have : Nonempty E := ⟨0⟩
  obtain ⟨e, he⟩ := TopologicalSpace.exists_dense_seq E
  have hr : (0 : ℝ) < √2 / 2 := by positivity
  have hex : ∀ s, ∃ k, dist (e k) (u s) < √2 / 2 := fun s => by
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.1 he (u s) _ hr
    exact ⟨k, by rwa [dist_comm]⟩
  -- `h s` 是使 `‖e k - u s‖ < √2/2` 的最小的 `k`。
  let h : (ℕ → Bool) → ℕ := fun s => Nat.find (hex s)
  have hinj : Function.Injective h := by
    intro s t hst
    by_contra hne
    have h1 : dist (e (h s)) (u s) < √2 / 2 := Nat.find_spec (hex s)
    have h2 : dist (e (h t)) (u t) < √2 / 2 := Nat.find_spec (hex t)
    rw [← hst] at h2
    have : dist (u s) (u t) < √2 := by
      calc dist (u s) (u t) ≤ dist (u s) (e (h s)) + dist (e (h s)) (u t) := dist_triangle _ _ _
        _ < √2 / 2 + √2 / 2 := by rw [dist_comm] at h1; exact add_lt_add h1 h2
        _ = √2 := by ring
    rw [dist_of_orthonormal hu hne] at this
    exact lt_irrefl _ this
  -- 由此得到从 `ℕ` 的子集到 `ℕ` 的单射，与 Cantor 定理矛盾（第 0.5 节）。
  have hset : Function.Injective fun S : Set ℕ => h fun n => decide (n ∈ S) := by
    intro S T hST
    have := hinj hST
    ext n
    simpa using congrFun this n
  exact Function.cantor_injective _ hset

/-! ## 命题 40.3 证明的第二段 -/

section Unitary

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

variable (𝕜) in
/-- 40.3 节：`H` 上的一族算子 `A i` 与 `K` 上的一族算子 `B i` 酉等价，即有酉算子 `U : H → K`，
使每个 `i` 都满足 `U A_i = B_i U`。酉算子是保持内积的线性双射，写成 Mathlib 的 `H ≃ₗᵢ[𝕜] K`。 -/
def UnitarilyEquivalent {I : Type*} (A : I → H →ₗ[𝕜] H) (B : I → K →ₗ[𝕜] K) : Prop :=
  ∃ U : H ≃ₗᵢ[𝕜] K, ∀ i x, U (A i x) = B i (U x)

/-- 命题 40.3 的证明：前 `k` 个算子的平均 `M_k = (1/k) ∑_{n<k} A_n`。 -/
noncomputable def average {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (A : ℕ → E →ₗ[𝕜] E) (k : ℕ) (x : E) : E :=
  ((k : 𝕜)⁻¹) • ∑ n ∈ Finset.range k, A n x

/-- 命题 40.3 证明的第二段：`H` 非零，`H` 上的 `M_k x` 趋于 `x`，`K` 上的 `M_k y` 趋于 `-y`，则
`H` 上的 `(A n)` 与 `K` 上的 `(B n)` 不酉等价。 -/
theorem not_unitarilyEquivalent_of_average [Nontrivial H] (A : ℕ → H →ₗ[𝕜] H)
    (B : ℕ → K →ₗ[𝕜] K) (hA : ∀ x, Tendsto (fun k => average A k x) atTop (𝓝 x))
    (hB : ∀ y, Tendsto (fun k => average B k y) atTop (𝓝 (-y))) :
    ¬ UnitarilyEquivalent 𝕜 A B := by
  rintro ⟨U, hU⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  -- `U M_k = M_k U`。
  have hcomm : ∀ k, U (average A k x) = average B k (U x) := by
    intro k
    simp only [average, map_smul, map_sum, hU]
  -- `U` 保持距离，所以 `U M_k x → U x`；另一方面 `M_k U x → -U x`。
  have h1 : Tendsto (fun k => U (average A k x)) atTop (𝓝 (U x)) :=
    (U.continuous.tendsto x).comp (hA x)
  simp only [hcomm] at h1
  have h2 := tendsto_nhds_unique h1 (hB (U x))
  -- 于是 `U x = -U x`，`U x = 0`，与 `‖U x‖ = ‖x‖ ≠ 0` 矛盾。
  have h3 : U x = 0 := by
    have : (2 : 𝕜) • U x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h2]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  exact hx (U.map_eq_zero_iff.1 h3)

end Unitary

end AC.Ch40
