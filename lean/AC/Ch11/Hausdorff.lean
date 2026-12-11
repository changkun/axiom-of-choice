import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import AC.Ch11.BanachTarski

/-!
# Hausdorff 悖论的证明（定理 11.4）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

定理 11.4 按正文证明，假设 `AxiomOfChoice` 只用在定理 11.3 中，即取轨道的截面。引用的
Mathlib 定理（可数个可数集之并可数，可数集的 Lebesgue 测度为零）另外经过 Lean 内置的选择公理。
`D` 是 `fixedSet`。
* `D` 可数：`F₂` 可数；非恒等的旋转固定单位向量 `u`、`v` 时，它也固定 `u × v`
  （`SO3_mulVec_cross`），所以 `v = ±u`，否则它固定三个线性无关的向量，是恒等变换。
* `S² \ D` 非空：赤道上的点的第一个坐标取遍 `[-1, 1]`，它不可数（Lebesgue 测度是 `2`）。
* `F₂` 通过 `H` 自由地作用在 `S² \ D` 上（`sphereAction`），由定理 11.3 得到它的 `F₂`-悖论分解，
  再沿 `rotHom` 搬到 `SO(3)` 在 `ℝ³` 上的作用（`IsParadoxicalDecomp.image`）。
-/

namespace AC.Ch11

open Set Pointwise Function Matrix Sec06

/-! ## 把分解沿群同态和单射搬过去 -/

/-- 定理 11.4 的证明所用：`f` 是单射，`f (g • x) = φ g • f x`，则 `A ∼_G B` 推出
`f[A] ∼_H f[B]`。命题 11.1 第 4 条是 `f` 为恒等映射、`φ` 为子群的包含映射的情形。 -/
theorem Equidecomposable.image {G H X Y : Type*} [Group G] [Group H] [MulAction G X]
    [MulAction H Y] (φ : G → H) (f : X → Y) (hf : Injective f)
    (hφ : ∀ (g : G) (x : X), f (g • x) = φ g • f x) {A B : Set X}
    (h : Equidecomposable G A B) : Equidecomposable H (f '' A) (f '' B) := by
  obtain ⟨k, P, g, h1, h2, h3, h4⟩ := h
  have himg : ∀ i, f '' (g i • P i) = φ (g i) • (f '' P i) := by
    intro i
    rw [← image_smul, ← image_smul, image_image, image_image]
    simp only [hφ]
  refine ⟨k, fun i => f '' P i, fun i => φ (g i), fun i j hij => (disjoint_image_iff hf).2 (h1 hij),
    by rw [← image_iUnion, h2], fun i j hij => ?_, ?_⟩
  · change Disjoint (φ (g i) • (f '' P i)) (φ (g j) • (f '' P j))
    rw [← himg, ← himg]
    exact (disjoint_image_iff hf).2 (h3 hij)
  · simp only [← himg]
    rw [← image_iUnion, h4]

/-- 定理 11.4 的证明所用：悖论分解沿同样的 `φ`、`f` 搬过去。 -/
theorem IsParadoxicalDecomp.image {G H X Y : Type*} [Group G] [Group H] [MulAction G X]
    [MulAction H Y] (φ : G → H) (f : X → Y) (hf : Injective f)
    (hφ : ∀ (g : G) (x : X), f (g • x) = φ g • f x) {E A A' : Set X}
    (h : IsParadoxicalDecomp G E A A') : IsParadoxicalDecomp H (f '' E) (f '' A) (f '' A') := by
  obtain ⟨hne, hA, hA', hdisj, hAE, hA'E⟩ := h
  exact ⟨hne.image f, image_mono hA, image_mono hA', (disjoint_image_iff hf).2 hdisj,
    hAE.image φ f hf hφ, hA'E.image φ f hf hφ⟩

/-! ## 旋转的性质 -/

/-- 定理 11.4 的证明所用：`AᵀA = I`。 -/
theorem SO3_transpose_mul (A : SO3) : A.1ᵀ * A.1 = 1 :=
  (mem_orthogonalGroup_iff' (Fin 3) ℝ).1 (mem_specialOrthogonalGroup_iff.1 A.2).1

/-- 定理 11.4 的证明所用：旋转保持点积。 -/
theorem SO3_dot (A : SO3) (v w : Fin 3 → ℝ) : (A.1 *ᵥ v) ⬝ᵥ (A.1 *ᵥ w) = v ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, SO3_transpose_mul, vecMul_one]

/-- 定理 11.4 的证明所用：`SO(3)` 中矩阵的伴随矩阵是它的转置。 -/
theorem SO3_adjugate (A : SO3) : adjugate A.1 = A.1ᵀ := by
  have h1 : A.1 * adjugate A.1 = 1 := by
    rw [mul_adjugate, (mem_specialOrthogonalGroup_iff.1 A.2).2, one_smul]
  calc adjugate A.1 = (A.1ᵀ * A.1) * adjugate A.1 := by rw [SO3_transpose_mul, Matrix.one_mul]
    _ = A.1ᵀ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

/-- 定理 11.4 的证明所用：对任意 `3 × 3` 矩阵，`Au × Av = (adj A)ᵀ (u × v)`。 -/
theorem cross_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    crossProduct (A *ᵥ u) (A *ᵥ v) = (adjugate A)ᵀ *ᵥ crossProduct u v := by
  ext i
  fin_cases i <;>
    simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, adjugate_fin_three] <;> ring

/-- 定理 11.4 的证明所用：旋转保持叉积，`A (u × v) = Au × Av`。 -/
theorem SO3_mulVec_cross (A : SO3) (u v : Fin 3 → ℝ) :
    A.1 *ᵥ crossProduct u v = crossProduct (A.1 *ᵥ u) (A.1 *ᵥ v) := by
  rw [cross_mulVec, SO3_adjugate, transpose_transpose]

/-- 定理 11.4 的证明：旋转 `A` 固定单位向量 `u`、`v`，则 `A` 是恒等变换，或者 `v = ±u`。
所以非恒等的旋转在 `S²` 上至多有两个不动点。 -/
theorem SO3_fix_unit (A : SO3) (u v : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (hAu : A.1 *ᵥ u = u) (hAv : A.1 *ᵥ v = v) : A = 1 ∨ v = u ∨ v = -u := by
  set w := crossProduct u v with hw
  have hAw : A.1 *ᵥ w = w := by rw [hw, SO3_mulVec_cross, hAu, hAv]
  have hww : w ⬝ᵥ w = 1 - (u ⬝ᵥ v) ^ 2 := by
    rw [hw, cross_dot_cross, hu, hv, dotProduct_comm v u]
    ring
  by_cases hw0 : w ⬝ᵥ w = 0
  · -- `(u·v)² = 1`，所以 `|v - u|² = 0` 或 `|v + u|² = 0`。
    right
    have h2 : (u ⬝ᵥ v) ^ 2 = 1 := by linarith
    rcases (sq_eq_one_iff (a := u ⬝ᵥ v)).1 h2 with h | h
    · left
      have : (v - u) ⬝ᵥ (v - u) = 0 := by
        simp only [sub_dotProduct, dotProduct_sub, hu, hv, dotProduct_comm v u, h]
        ring
      exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 this)
    · right
      have : (v + u) ⬝ᵥ (v + u) = 0 := by
        simp only [add_dotProduct, dotProduct_add, hu, hv, dotProduct_comm v u, h]
        ring
      exact eq_neg_of_add_eq_zero_left (dotProduct_self_eq_zero.1 this)
  · -- `A` 固定 `u`、`v`、`w`，行列式 `det [u, v, w] = |w|² ≠ 0`，所以 `A = I`。
    left
    let P : Matrix (Fin 3) (Fin 3) ℝ := of ![u, v, w]
    have hdet : P.det = w ⬝ᵥ w := by
      change det ![u, v, w] = w ⬝ᵥ w
      rw [← triple_product_eq_det, triple_product_permutation, triple_product_permutation]
    have hrow : ∀ i, A.1 *ᵥ P i = P i := by
      intro i
      fin_cases i
      · exact hAu
      · exact hAv
      · exact hAw
    have hPA : P * A.1ᵀ = P := by
      ext i j
      rw [mul_apply]
      conv_rhs => rw [← hrow i]
      simp only [mulVec, dotProduct, transpose_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hunit : IsUnit P.det := by
      rw [hdet]
      exact Ne.isUnit hw0
    have hT : A.1ᵀ = 1 := by
      calc A.1ᵀ = (P⁻¹ * P) * A.1ᵀ := by rw [nonsing_inv_mul P hunit, Matrix.one_mul]
        _ = 1 := by rw [Matrix.mul_assoc, hPA, nonsing_inv_mul P hunit]
    apply Subtype.ext
    rw [← transpose_transpose A.1, hT, transpose_one]
    rfl

/-! ## `S²` 与 `D` -/

/-- 定理 11.4 的证明所用：`‖x‖² = x · x`。 -/
theorem norm_sq_E3 (x : E3) : ‖x‖ ^ 2 = WithLp.ofLp x ⬝ᵥ WithLp.ofLp x := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [dotProduct, sq]

/-- 定理 11.4 的证明所用：`x ∈ S²` 当且仅当 `x · x = 1`。 -/
theorem mem_sphere2 (x : E3) : x ∈ sphere2 ↔ WithLp.ofLp x ⬝ᵥ WithLp.ofLp x = 1 := by
  rw [sphere2, mem_sphere_zero_iff_norm, ← norm_sq_E3]
  constructor
  · intro h
    rw [h, one_pow]
  · intro h
    have h0 := norm_nonneg x
    nlinarith

/-- 定理 11.4 的证明所用：旋转把 `S²` 映到 `S²`。 -/
theorem SO3_smul_mem_sphere (A : SO3) {x : E3} (hx : x ∈ sphere2) : A • x ∈ sphere2 := by
  rw [mem_sphere2] at hx ⊢
  change (A.1 *ᵥ WithLp.ofLp x) ⬝ᵥ (A.1 *ᵥ WithLp.ofLp x) = 1
  rw [SO3_dot, hx]

/-- 定理 11.4 的证明：非恒等的旋转在 `S²` 上的不动点组成可数集。 -/
theorem fixedSphere_countable (A : SO3) (hA : A ≠ 1) :
    {x | x ∈ sphere2 ∧ A • x = x}.Countable := by
  rcases eq_empty_or_nonempty {x | x ∈ sphere2 ∧ A • x = x} with h | ⟨x₀, hx₀, hAx₀⟩
  · rw [h]
    exact countable_empty
  refine ((finite_singleton x₀).insert (-x₀)).countable.mono ?_
  rintro y ⟨hy, hAy⟩
  rcases SO3_fix_unit A _ _ ((mem_sphere2 x₀).1 hx₀) ((mem_sphere2 y).1 hy)
    (congrArg WithLp.ofLp hAx₀) (congrArg WithLp.ofLp hAy) with h | h | h
  · exact absurd h hA
  · exact Or.inr (WithLp.ofLp_injective 2 h)
  · exact Or.inl (WithLp.ofLp_injective 2 (by rw [h, WithLp.ofLp_neg]))

/-- 定理 11.4 的证明：约化字只有可数多个。 -/
instance : Countable F₂ :=
  inferInstanceAs (Countable {L : List (Fin 2 × Bool) // FreeGroup.IsReduced L})

/-- 定理 11.4 的证明中的 `D`：`S²` 中被 `H` 的某个非恒等元素固定的点。 -/
def fixedSet : Set E3 := {x | x ∈ sphere2 ∧ ∃ h ∈ rotHom.range, h ≠ 1 ∧ h • x = x}

/-- 定理 11.4 的证明：`D` 可数。 -/
theorem fixedSet_countable : fixedSet.Countable := by
  have hsub : fixedSet ⊆ ⋃ g : F₂, {x | x ∈ sphere2 ∧ rotHom g ≠ 1 ∧ rotHom g • x = x} := by
    rintro x ⟨hx, _, ⟨g, rfl⟩, hne, hfix⟩
    exact mem_iUnion.2 ⟨g, hx, hne, hfix⟩
  refine (countable_iUnion fun g => ?_).mono hsub
  by_cases hg : rotHom g = 1
  · simp [hg]
  · refine (fixedSphere_countable _ hg).mono ?_
    rintro x ⟨hx, -, hfix⟩
    exact ⟨hx, hfix⟩

/-- 定理 11.4 的证明：`S²` 去掉一个可数集以后非空。赤道附近的点 `(t, √(1 - t²), 0)` 的第一个坐标
取遍 `[-1, 1]`，而 `[-1, 1]` 不可数。 -/
theorem sphere2_diff_nonempty {D : Set E3} (hD : D.Countable) : (sphere2 \ D).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
  let f : ℝ → E3 := fun t => WithLp.toLp 2 ![t, √(1 - t ^ 2), 0]
  have hf : ∀ t ∈ Icc (-1 : ℝ) 1, f t ∈ sphere2 := by
    intro t ht
    rw [mem_sphere2]
    change ![t, √(1 - t ^ 2), 0] ⬝ᵥ ![t, √(1 - t ^ 2), 0] = 1
    have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [← sq, ← sq, Real.sq_sqrt h1]
    ring
  have hsub : Icc (-1 : ℝ) 1 ⊆ (fun x : E3 => WithLp.ofLp x 0) '' D :=
    fun t ht => ⟨f t, h (hf t ht), rfl⟩
  have hzero := ((hD.image _).mono hsub).measure_zero MeasureTheory.volume
  rw [Real.volume_Icc] at hzero
  norm_num at hzero

/-- 定理 11.4 的证明：`H` 把 `S² \ D` 映到自身。 -/
theorem rotHom_smul_mem (g : F₂) {x : E3} (hx : x ∈ sphere2 \ fixedSet) :
    rotHom g • x ∈ sphere2 \ fixedSet := by
  refine ⟨SO3_smul_mem_sphere _ hx.1, ?_⟩
  rintro ⟨-, _, ⟨g', rfl⟩, hne, hfix⟩
  -- `h g x = g x` 推出 `g⁻¹ h g` 固定 `x`。
  apply hx.2
  refine ⟨hx.1, rotHom (g⁻¹ * g' * g), ⟨_, rfl⟩, fun h1 => hne ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv] at h1
    have := congrArg (fun k => rotHom g * k * (rotHom g)⁻¹) h1
    simpa [mul_assoc] using this
  · rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, hfix, inv_smul_smul]

/-- 定理 11.4 的证明：`F₂` 通过 `H` 作用在 `S² \ D` 上，`w • x = rotHom w • x`。 -/
@[instance_reducible] noncomputable def sphereAction : MulAction F₂ ↥(sphere2 \ fixedSet) where
  smul g y := ⟨rotHom g • y.1, rotHom_smul_mem g y.2⟩
  one_smul y := Subtype.ext (by
    change rotHom 1 • y.1 = y.1
    rw [map_one, one_smul])
  mul_smul g h y := Subtype.ext (by
    change rotHom (g * h) • y.1 = rotHom g • rotHom h • y.1
    rw [map_mul, mul_smul])

/-- 定理 11.4（Hausdorff 悖论）：设选择公理成立，则有可数集 `D ⊆ S²`，使 `S² \ D` 有
`SO(3)`-悖论分解。假设 `AxiomOfChoice` 只在定理 11.3 中用到。 -/
theorem hausdorffParadox_of_ac (hAC : AxiomOfChoice.{0}) : HausdorffParadox := by
  refine ⟨fixedSet, fun x hx => hx.1, fixedSet_countable, ?_⟩
  let _ := sphereAction
  have : Nonempty ↥(sphere2 \ fixedSet) := (sphere2_diff_nonempty fixedSet_countable).to_subtype
  -- 去掉 `D` 以后作用是自由的。
  have hfree : IsFreeAction F₂ ↥(sphere2 \ fixedSet) := by
    intro g y hy
    by_contra hg
    apply y.2.2
    refine ⟨y.2.1, rotHom g, ⟨g, rfl⟩, fun h1 => hg ?_, congrArg Subtype.val hy⟩
    exact twoRotationsFree.2.1 (h1.trans (map_one rotHom).symm)
  -- 由定理 11.3 得到 `F₂`-悖论分解，再搬到 `SO(3)` 的作用上。
  obtain ⟨A, A', hA⟩ := hasParadoxicalDecomp_of_free_of_ac hAC hfree
  have h := hA.image rotHom Subtype.val Subtype.val_injective (fun _ _ => rfl)
  rw [image_univ, Subtype.range_coe] at h
  exact ⟨_, _, h⟩

end AC.Ch11
