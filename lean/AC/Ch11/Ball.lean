import AC.Ch11.Hausdorff

/-!
# 从球面到实心球（定理 11.5 由定理 11.4 和引理 11.3 推出）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

按定理 11.5 的证明：由定理 11.4、引理 11.3 第 1 条和命题 11.1 第 3 条，`S²` 有 `SO(3)`-悖论分解；
`Y ↦ Y*` 把它延伸成 `B \ {0}` 的悖论分解；每个旋转是一个等距变换，再由引理 11.3 第 2 条和
命题 11.1 第 3 条得到 `B` 的悖论分解。引理 11.3 的两条是假设。
-/

namespace AC.Ch11

open Set Pointwise Function Matrix

/-- 定理 11.5 的证明所用：旋转保持范数。 -/
theorem SO3_norm_smul (A : SO3) (x : E3) : ‖A • x‖ = ‖x‖ := by
  have h : ‖A • x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_E3, norm_sq_E3]
    exact SO3_dot A _ _
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- 定理 11.5 的证明所用：旋转与数乘交换，`A (t x) = t (A x)`。 -/
theorem SO3_smul_comm (A : SO3) (t : ℝ) (x : E3) : A • (t • x) = t • (A • x) := by
  apply WithLp.ofLp_injective 2
  change A.1 *ᵥ WithLp.ofLp (t • x) = WithLp.ofLp (t • (A • x))
  rw [WithLp.ofLp_smul, WithLp.ofLp_smul, mulVec_smul]
  rfl

/-- 定理 11.5 的证明所用：旋转与减法交换。 -/
theorem SO3_smul_sub (A : SO3) (x y : E3) : A • (x - y) = A • x - A • y := by
  apply WithLp.ofLp_injective 2
  change A.1 *ᵥ WithLp.ofLp (x - y) = WithLp.ofLp (A • x - A • y)
  rw [WithLp.ofLp_sub, WithLp.ofLp_sub, mulVec_sub]
  rfl

/-- 定理 11.5 的证明所用：`SO(3)` 中的旋转作为 `ℝ³` 的等距变换。 -/
noncomputable def SO3.toIsom (A : SO3) : E3 ≃ᵢ E3 where
  toFun x := A • x
  invFun x := A⁻¹ • x
  left_inv x := inv_smul_smul A x
  right_inv x := smul_inv_smul A x
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    change dist (A • x) (A • y) = dist x y
    rw [dist_eq_norm, dist_eq_norm, ← SO3_smul_sub, SO3_norm_smul]

/-- 定理 11.5 的证明中的 `Y*`：`{t x | x ∈ Y, 0 < t ≤ 1}`。 -/
def radial (Y : Set E3) : Set E3 := {z | ∃ x ∈ Y, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ z = t • x}

/-- 定理 11.5 的证明：`(g Y)* = g (Y*)`。 -/
theorem radial_smul (A : SO3) (Y : Set E3) : radial (A • Y) = A • radial Y := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, t, ht0, ht1, rfl⟩
    exact ⟨t • x, ⟨x, hx, t, ht0, ht1, rfl⟩, SO3_smul_comm A t x⟩
  · rintro ⟨_, ⟨x, hx, t, ht0, ht1, rfl⟩, rfl⟩
    exact ⟨A • x, ⟨x, hx, rfl⟩, t, ht0, ht1, SO3_smul_comm A t x⟩

/-- 定理 11.5 的证明：`Y ↦ Y*` 保持并集。 -/
theorem radial_iUnion {ι : Type*} (Y : ι → Set E3) : radial (⋃ i, Y i) = ⋃ i, radial (Y i) := by
  ext z
  simp only [radial, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨i, hx⟩, t, ht⟩
    exact ⟨i, x, hx, t, ht⟩
  · rintro ⟨i, x, hx, t, ht⟩
    exact ⟨x, ⟨i, hx⟩, t, ht⟩

/-- 定理 11.5 的证明：`Y ↦ Y*` 把 `S²` 的不相交子集送到不相交的集合。 -/
theorem radial_disjoint {Y Y' : Set E3} (hY : Y ⊆ sphere2) (hY' : Y' ⊆ sphere2)
    (h : Disjoint Y Y') : Disjoint (radial Y) (radial Y') := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, t, ht0, -, rfl⟩ ⟨x', hx', t', ht0', -, heq⟩
  have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 (hY hx)
  have hn' : ‖x'‖ = 1 := mem_sphere_zero_iff_norm.1 (hY' hx')
  -- 比较范数得 `t = t'`，再约去 `t`。
  have htt : t = t' := by
    have := congrArg norm heq
    rwa [norm_smul, norm_smul, hn, hn', Real.norm_of_nonneg ht0.le,
      Real.norm_of_nonneg ht0'.le, mul_one, mul_one] at this
  subst htt
  have hxx : x = x' := smul_right_injective E3 ht0.ne' heq
  exact Set.disjoint_left.1 h hx (hxx ▸ hx')

/-- 定理 11.5 的证明：`(S²)* = B \ {0}`。 -/
theorem radial_sphere2 : radial sphere2 = ball3 \ {0} := by
  ext z
  constructor
  · rintro ⟨x, hx, t, ht0, ht1, rfl⟩
    have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    refine ⟨?_, ?_⟩
    · rw [ball3, mem_closedBall_zero_iff, norm_smul, hn, mul_one, Real.norm_of_nonneg ht0.le]
      exact ht1
    · intro h0
      have := congrArg norm (h0 : t • x = 0)
      rw [norm_smul, hn, mul_one, Real.norm_of_nonneg ht0.le, norm_zero] at this
      exact ht0.ne' this
  · rintro ⟨hz, hz0⟩
    have hz0' : z ≠ 0 := hz0
    have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz0'
    refine ⟨‖z‖⁻¹ • z, ?_, ‖z‖, hnz, mem_closedBall_zero_iff.1 hz, ?_⟩
    · rw [sphere2, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnz.ne']
    · rw [smul_smul, mul_inv_cancel₀ hnz.ne', one_smul]

/-- 定理 11.5 的证明：`A ∼ B`（`A`、`B ⊆ S²`）推出 `A* ∼ B*`：把每一块 `Y` 换成 `Y*`。 -/
theorem Equidecomposable.radial {A B : Set E3} (hA : A ⊆ sphere2) (hB : B ⊆ sphere2)
    (h : Equidecomposable SO3 A B) : Equidecomposable SO3 (radial A) (radial B) := by
  obtain ⟨k, P, g, h1, h2, h3, h4⟩ := h
  have hP : ∀ i, P i ⊆ sphere2 := fun i => (h2 ▸ subset_iUnion P i).trans hA
  have hgP : ∀ i, g i • P i ⊆ sphere2 :=
    fun i => (h4 ▸ subset_iUnion (fun i => g i • P i) i).trans hB
  refine ⟨k, fun i => AC.Ch11.radial (P i), g,
    fun i j hij => radial_disjoint (hP i) (hP j) (h1 hij), by rw [← radial_iUnion, h2],
    fun i j hij => ?_, ?_⟩
  · change Disjoint (g i • AC.Ch11.radial (P i)) (g j • AC.Ch11.radial (P j))
    rw [← radial_smul, ← radial_smul]
    exact radial_disjoint (hgP i) (hgP j) (h3 hij)
  · simp only [← radial_smul]
    rw [← radial_iUnion, h4]

/-- 定理 11.5 由定理 11.4 和引理 11.3 推出：设选择公理成立，引理 11.3 的两条成立，则闭单位球
`B` 有 `ℝ³` 的等距变换群下的悖论分解。 -/
theorem banachTarski_of_absorb (hAC : AxiomOfChoice.{0}) (h1 : AbsorbCountable) (h2 : AbsorbCenter) :
    BanachTarski := by
  -- `S²` 有 `SO(3)`-悖论分解：定理 11.4、引理 11.3 第 1 条、命题 11.1 第 3 条。
  obtain ⟨D, hDS, hDc, hD⟩ := hausdorffParadox_of_ac hAC
  have hS : HasParadoxicalDecomp SO3 sphere2 :=
    hD.of_equidecomposable (h1 D hDS hDc).symm
  obtain ⟨A₀, A₀', hne, hA₀, hA₀', hdisj, hA₀S, hA₀'S⟩ := hS
  -- 沿半径延伸成 `B \ {0}` 的悖论分解。
  have hball : IsParadoxicalDecomp SO3 (ball3 \ {0}) (radial A₀) (radial A₀') := by
    rw [← radial_sphere2]
    obtain ⟨x, hx⟩ := hne
    refine ⟨⟨x, x, hx, 1, one_pos, le_rfl, (one_smul ℝ x).symm⟩, ?_, ?_,
      radial_disjoint hA₀ hA₀' hdisj, hA₀S.radial hA₀ le_rfl, hA₀'S.radial hA₀' le_rfl⟩
    · rintro _ ⟨y, hy, t, ht⟩
      exact ⟨y, hA₀ hy, t, ht⟩
    · rintro _ ⟨y, hy, t, ht⟩
      exact ⟨y, hA₀' hy, t, ht⟩
  -- 每个旋转是等距变换，再补回球心：引理 11.3 第 2 条、命题 11.1 第 3 条。
  have hiso := hball.image SO3.toIsom id injective_id (fun _ _ => rfl)
  simp only [image_id] at hiso
  exact HasParadoxicalDecomp.of_equidecomposable h2.symm ⟨_, _, hiso⟩

end AC.Ch11
