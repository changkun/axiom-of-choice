import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import AC.Ch09.BanachSpace
import AC.Ch22.Nested

/-!
# 无界算子与 Hellinger–Toeplitz 定理（命题 40.1，定理 40.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* `ℓ²(ℕ, ℂ)` 是 Mathlib 的 `lp (fun _ : ℕ => ℂ) 2`，即平方可和的复数列，内积
  `inner ℂ x y = ∑ conj (x n) * y n` 对第二个变元线性；正文的 `⟨x, y⟩` 是这里的 `inner ℂ y x`。
* 定义 40.1 的线性算子是 Mathlib 的部分线性映射 `E →ₗ.[𝕜] E`：定义域 `T.domain` 是子空间，
  `T x` 对 `x : T.domain` 有定义。Mathlib 的伴随算子 `T†` 的定义域是使 `x ↦ ⟪y, T x⟫` 在
  `T.domain` 上连续的 `y`；`mem_adjoint_domain_iff_exists` 证明 `T.domain` 稠密时它就是正文的
  定义域，即有 `z` 使每个 `x ∈ D(T)` 满足 `⟪z, x⟫ = ⟪y, T x⟫`，并且 `T† y = z`。这一步经过
  Mathlib 的 Riesz 表示定理；Mathlib 的伴随只对它意义下完备的空间有定义，所以这个定理以
  `CompleteSpace E` 为假设。`IsSelfAdjoint T` 是 Mathlib 的 `T† = T`：两个部分线性映射相等，
  即定义域相同、在定义域上的值相同，这正是正文的自伴。
* 命题 40.1：`numberOp` 的定义域 `numberDomain` 是使 `(n x_n)_n` 属于 `ℓ²` 的 `x`，
  `mem_numberDomain_iff` 证明它就是正文的 `{x : ∑ n² |x_n|² < ∞}`。证明照正文。
* 定理 40.2：完备照第 22 章写成 `IsSeqComplete H`，对称写成 `∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫`，
  这与正文的条件相同（交换两个变元的名字）。证明照正文：`f_y = ⟪A y, ·⟫`，再用定理 9.5 的
  `AC.Ch09.uniformBoundedness`，它引用 Mathlib 的 `banach_steinhaus`。
-/

namespace AC.Ch40

universe u

open Filter Topology
open scoped lp ComplexConjugate

/-! ## 定义 40.1 之后：伴随算子 -/

section Adjoint

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

open LinearPMap in
/-- 定义 40.1 之后的伴随算子：`T` 稠定时，Mathlib 的 `T†` 的定义域是正文的 `D(T*)`，即有 `z` 使
每个 `x ∈ D(T)` 满足 `⟨Tx, y⟩ = ⟨x, z⟩`（这里写作 `inner 𝕜 z x = inner 𝕜 y (T x)`）的 `y`，
并且 `T† y` 就是这个 `z`。 -/
theorem mem_adjoint_domain_iff_exists {T : E →ₗ.[𝕜] E} (hT : Dense (T.domain : Set E)) (y : E) :
    (y ∈ T†.domain ↔ ∃ z : E, ∀ x : T.domain, inner 𝕜 z (x : E) = inner 𝕜 y (T x)) ∧
      ∀ (hy : y ∈ T†.domain) (z : E), (∀ x : T.domain, inner 𝕜 z (x : E) = inner 𝕜 y (T x)) →
        T† ⟨y, hy⟩ = z := by
  refine ⟨⟨fun hy => ⟨T† ⟨y, hy⟩, fun x => adjoint_isFormalAdjoint hT ⟨y, hy⟩ x⟩,
    fun h => mem_adjoint_domain_of_exists y h⟩, fun hy z hz => adjoint_apply_eq hT ⟨y, hy⟩ hz⟩

end Adjoint

/-! ## 命题 40.1 -/

section Number

/-- 命题 40.1：定义域 `D(N)`，即使 `(n x_n)_n` 属于 `ℓ²` 的 `x ∈ ℓ²`。 -/
noncomputable def numberDomain : Submodule ℂ ℓ²(ℕ, ℂ) where
  carrier := {x | Memℓp (fun n : ℕ => (n : ℂ) * x n) 2}
  zero_mem' := by
    show Memℓp (fun n : ℕ => (n : ℂ) * (0 : ℓ²(ℕ, ℂ)) n) 2
    convert (zero_memℓp : Memℓp (0 : ℕ → ℂ) 2) using 1
    funext n
    simp
  add_mem' {x y} hx hy := by
    show Memℓp (fun n : ℕ => (n : ℂ) * (x + y : ℓ²(ℕ, ℂ)) n) 2
    have := Memℓp.add hx hy
    convert this using 1
    funext n
    simp [mul_add]
  smul_mem' c x hx := by
    show Memℓp (fun n : ℕ => (n : ℂ) * (c • x : ℓ²(ℕ, ℂ)) n) 2
    have := Memℓp.const_smul hx c
    convert this using 1
    funext n
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- 命题 40.1：`D(N)` 就是正文的 `{x ∈ ℓ² : ∑ n² |x_n|² < ∞}`。 -/
theorem mem_numberDomain_iff (x : ℓ²(ℕ, ℂ)) :
    x ∈ numberDomain ↔ Summable fun n : ℕ => (n : ℝ) ^ 2 * ‖x n‖ ^ 2 := by
  show Memℓp (fun n : ℕ => (n : ℂ) * x n) 2 ↔ _
  rw [memℓp_gen_iff (by norm_num)]
  have e : ∀ n : ℕ, ‖(n : ℂ) * x n‖ ^ (2 : ENNReal).toReal = (n : ℝ) ^ 2 * ‖x n‖ ^ 2 := by
    intro n
    rw [norm_mul, Complex.norm_natCast, show (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, mul_pow]
  simp only [e]

/-- 命题 40.1：`N` 在 `D(N)` 上的值 `(N x)_n = n x_n`。 -/
noncomputable def numberLin : numberDomain →ₗ[ℂ] ℓ²(ℕ, ℂ) where
  toFun x := ⟨fun n : ℕ => (n : ℂ) * (x : ℓ²(ℕ, ℂ)) n, x.2⟩
  map_add' x y := by
    ext n
    simp only [Submodule.coe_add, lp.coeFn_add, Pi.add_apply]
    show (n : ℂ) * ((x : ℓ²(ℕ, ℂ)) n + (y : ℓ²(ℕ, ℂ)) n) = (n : ℂ) * (x : ℓ²(ℕ, ℂ)) n + (n : ℂ) * (y : ℓ²(ℕ, ℂ)) n
    ring
  map_smul' c x := by
    ext n
    simp only [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- 命题 40.1：能级编号的算子 `N`，定义域是 `D(N)`。 -/
noncomputable def numberOp : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ) := ⟨numberDomain, numberLin⟩

/-- 命题 40.1：`(N x)_n = n x_n`。 -/
theorem numberOp_apply (x : numberOp.domain) (n : ℕ) :
    (numberOp x : ℓ²(ℕ, ℂ)) n = (n : ℂ) * (x : ℓ²(ℕ, ℂ)) n := rfl

/-- 命题 40.1 的证明：`D(N)` 包含 `lp.single 2 i a`，即第 `i` 项为 `a`、其余为 `0` 的序列。 -/
theorem single_mem_numberDomain (i : ℕ) (a : ℂ) : lp.single 2 i a ∈ numberDomain := by
  show Memℓp (fun n : ℕ => (n : ℂ) * (lp.single 2 i a : ℓ²(ℕ, ℂ)) n) 2
  have : (fun n : ℕ => (n : ℂ) * (lp.single 2 i a : ℓ²(ℕ, ℂ)) n) =
      ⇑(lp.single 2 i ((i : ℂ) * a) : ℓ²(ℕ, ℂ)) := by
    funext n
    by_cases h : n = i
    · subst h
      simp
    · simp [h]
  rw [this]
  exact lp.memℓp _

/-- 命题 40.1：`N` 稠定。由 `lp.hasSum_single`，`x` 是只有有限多项不为 `0` 的序列
`∑_{j<m} x_j e_j` 的极限，它们属于 `D(N)`。 -/
theorem dense_numberDomain : Dense (numberDomain : Set ℓ²(ℕ, ℂ)) := by
  intro x
  have hx := (lp.hasSum_single (p := 2) (by norm_num) x).tendsto_sum_nat
  refine mem_closure_of_tendsto hx (Eventually.of_forall fun m => ?_)
  exact numberDomain.sum_mem fun i _ => single_mem_numberDomain i _

/-- 命题 40.1：`N` 无界：`N e_n = n e_n`，`‖e_n‖ = 1`，`‖N e_n‖ = n`。 -/
theorem numberOp_unbounded :
    ¬ ∃ c : ℝ, ∀ x : numberOp.domain, ‖numberOp x‖ ≤ c * ‖(x : ℓ²(ℕ, ℂ))‖ := by
  rintro ⟨c, hc⟩
  obtain ⟨n, hn⟩ := exists_nat_gt c
  have h := hc ⟨lp.single 2 n 1, single_mem_numberDomain n 1⟩
  have hN : (numberOp ⟨lp.single 2 n 1, single_mem_numberDomain n 1⟩ : ℓ²(ℕ, ℂ)) =
      lp.single 2 n (n : ℂ) := by
    ext k
    rw [numberOp_apply]
    by_cases hk : k = n
    · subst hk
      simp
    · simp [hk]
  rw [hN, lp.norm_single (by norm_num), lp.norm_single (by norm_num)] at h
  simp at h
  linarith

/-- 命题 40.1：`N` 是对称算子，`⟪N x, y⟫ = ⟪x, N y⟫`。两边的级数逐项相等。 -/
theorem numberOp_isFormalAdjoint : numberOp.IsFormalAdjoint numberOp := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [numberOp_apply, numberOp_apply, ← smul_eq_mul (a := (n : ℂ)), ← smul_eq_mul (a := (n : ℂ)),
    inner_smul_left, inner_smul_right]
  simp

/-- 命题 40.1：`N` 是自伴算子，`N† = N`。照正文：由对称性 `N ≤ N†`；反过来，`y ∈ D(N†)`，
`z = N† y`，取 `x = e_n` 得 `z_n = n y_n`，所以 `y ∈ D(N)`。 -/
theorem numberOp_isSelfAdjoint : IsSelfAdjoint numberOp := by
  rw [LinearPMap.isSelfAdjoint_def]
  have hle : numberOp ≤ numberOp.adjoint :=
    LinearPMap.IsFormalAdjoint.le_adjoint dense_numberDomain numberOp_isFormalAdjoint
  refine (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 ?_)).symm
  intro y hy
  have hfa := LinearPMap.adjoint_isFormalAdjoint dense_numberDomain (T := numberOp)
  set z : ℓ²(ℕ, ℂ) := numberOp.adjoint ⟨y, hy⟩ with hz_def
  -- 对每个 `n`，`z_n = n y_n`。
  have hz : ∀ n : ℕ, z n = (n : ℂ) * y n := by
    intro n
    have h := hfa ⟨y, hy⟩ ⟨lp.single 2 n 1, single_mem_numberDomain n 1⟩
    have hN : (numberOp ⟨lp.single 2 n 1, single_mem_numberDomain n 1⟩ : ℓ²(ℕ, ℂ)) =
        lp.single 2 n (n : ℂ) := by
      ext k
      rw [numberOp_apply]
      by_cases hk : k = n
      · subst hk
        simp
      · simp [hk]
    rw [hN] at h
    simp only [lp.inner_single_right] at h
    rw [← hz_def] at h
    simp only [RCLike.inner_apply] at h
    have h' := congrArg (starRingEnd ℂ) h
    simp only [map_mul, one_mul, Complex.conj_conj, Complex.conj_natCast] at h'
    exact h'
  show Memℓp (fun n : ℕ => (n : ℂ) * y n) 2
  have : (fun n : ℕ => (n : ℂ) * y n) = ⇑z := funext fun n => (hz n).symm
  rw [this]
  exact lp.memℓp z

/-- 命题 40.1：`N` 是稠定的、无界的自伴算子。 -/
theorem numberOp_dense_unbounded_selfAdjoint :
    Dense (numberOp.domain : Set ℓ²(ℕ, ℂ)) ∧
      (¬ ∃ c : ℝ, ∀ x : numberOp.domain, ‖numberOp x‖ ≤ c * ‖(x : ℓ²(ℕ, ℂ))‖) ∧
      IsSelfAdjoint numberOp :=
  ⟨dense_numberDomain, numberOp_unbounded, numberOp_isSelfAdjoint⟩

end Number

/-! ## 定理 40.2 -/

/-- 定理 40.2（Hellinger–Toeplitz 定理）：`H` 是可分的 Hilbert 空间，`A : H → H` 是线性映射，对
所有 `x`、`y` 满足 `⟨Ax, y⟩ = ⟨x, Ay⟩`，则 `A` 是有界线性算子。证明照正文：`f_y = ⟪A y, ·⟫`
（`‖y‖ ≤ 1`）是一族有界线性泛函，`‖f_y‖ = ‖A y‖`，在每个点上有界；由一致有界原理（定理 9.5），
`‖A y‖` 有界。 -/
theorem hellinger_toeplitz {𝕜 : Type*} [RCLike 𝕜] {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [TopologicalSpace.SeparableSpace H] (hcomp : AC.Ch22.IsSeqComplete H)
    (A : H →ₗ[𝕜] H) (hA : ∀ x y, inner 𝕜 (A x) y = inner 𝕜 x (A y)) :
    ∃ c : ℝ, ∀ x, ‖A x‖ ≤ c * ‖x‖ := by
  -- 每个 Cauchy 序列收敛，所以 `H` 是 Mathlib 意义下的完备空间。
  have : CompleteSpace H := Metric.complete_of_cauchySeq_tendsto hcomp
  -- `f_y(x) = ⟨x, A y⟩`，这里写作 `inner 𝕜 (A y) x`。
  let f : {y : H // ‖y‖ ≤ 1} → H →L[𝕜] 𝕜 := fun y => innerSL 𝕜 (A y)
  -- 每个点上有界：`|f_y(x)| = |⟨A x, y⟩| ≤ ‖A x‖`。
  have hpt : ∀ x, BddAbove (Set.range fun y => ‖f y x‖) := by
    intro x
    refine ⟨‖A x‖, ?_⟩
    rintro _ ⟨y, rfl⟩
    show ‖inner 𝕜 (A y) x‖ ≤ ‖A x‖
    rw [hA]
    calc ‖inner 𝕜 (y : H) (A x)‖ ≤ ‖(y : H)‖ * ‖A x‖ := norm_inner_le_norm _ _
      _ ≤ 1 * ‖A x‖ := mul_le_mul_of_nonneg_right y.2 (norm_nonneg _)
      _ = ‖A x‖ := one_mul _
  obtain ⟨C, hC⟩ := AC.Ch09.uniformBoundedness f hpt
  -- `‖y‖ ≤ 1` 时 `‖A y‖ = ‖f_y‖ ≤ C`。
  have hAy : ∀ y : H, ‖y‖ ≤ 1 → ‖A y‖ ≤ C := by
    intro y hy
    have := hC ⟨⟨y, hy⟩, rfl⟩
    simpa [f, innerSL_apply_norm] using this
  refine ⟨C, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : ‖((‖x‖⁻¹ : ℝ) : 𝕜) • x‖ ≤ 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hxpos), inv_mul_cancel₀ hxpos.ne']
  have h2 := hAy _ h1
  rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hxpos)] at h2
  rw [inv_mul_le_iff₀ hxpos] at h2
  linarith [mul_comm C ‖x‖]

end AC.Ch40
