import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Pi.Irrational
import AC.Ch11.Ball

/-!
# 吸收可数集（引理 11.3）与 Banach–Tarski 定理（定理 11.5）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* `equidecomposable_absorb` 是引理 11.3 两条共用的论证：块 `E \ U` 和 `U = ⋃ ρⁿ D`，群元素 `1` 和 `ρ`。
* 第 2 条：`ρ'` 是先平移 `-(0, 0, 1/2)`、再绕 `x` 轴转 `1` 弧度、再平移回去的等距变换。
* 第 1 条：绕过原点的轴 `p` 的旋转写成 `Q Rz(θ) Q⁻¹`，`Rz(θ)` 是绕 `z` 轴的旋转，
  `Q` 是绕 `x` 轴的旋转，`p = Q(0, 0, 1)`，取 `Q` 使 `±p ∉ D`。
* 定理 11.5：由定理 11.4 和引理 11.3，以选择公理为假设。
-/

namespace AC.Ch11

open Set Pointwise Function Matrix

/-! ## 共用的论证 -/

/-- 引理 11.3 的证明：设对每个 `n` 有 `ρⁿ D ⊆ E`，`n ≥ 1` 时 `ρⁿ D` 与 `D` 不相交，则 `E ∼ E \ D`。
块是 `E \ U` 和 `U = ⋃ₙ ρⁿ D`，群元素是 `1` 和 `ρ`，`ρ U = U \ D`。 -/
theorem equidecomposable_absorb {G X : Type*} [Group G] [MulAction G X] (ρ : G) {E D : Set X}
    (hsub : ∀ n : ℕ, ρ ^ n • D ⊆ E) (hdisj : ∀ n : ℕ, Disjoint (ρ ^ (n + 1) • D) D) :
    Equidecomposable G E (E \ D) := by
  set U := ⋃ n : ℕ, ρ ^ n • D with hU
  have hUE : U ⊆ E := iUnion_subset hsub
  have hDU : D ⊆ U := fun x hx => mem_iUnion.2 ⟨0, by simpa using hx⟩
  have hρU : ρ • U = ⋃ n : ℕ, ρ ^ (n + 1) • D := by
    rw [hU, smul_set_iUnion]
    refine iUnion_congr fun n => ?_
    rw [smul_smul, ← pow_succ']
  have hρUU : ρ • U ⊆ U := by
    rw [hρU]
    exact iUnion_subset fun n => subset_iUnion (fun m => ρ ^ m • D) (n + 1)
  refine equidecomposable_of_finite (fun b : Bool => cond b U (E \ U)) (fun b => cond b ρ 1)
    ?_ ?_ ?_ ?_
  · rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · exact disjoint_sdiff_left
    · exact disjoint_sdiff_right
    · exact absurd rfl h
  · ext x
    simp only [mem_iUnion, Bool.exists_bool, Bool.cond_false, Bool.cond_true, mem_sdiff]
    constructor
    · rintro (⟨hx, -⟩ | hx)
      · exact hx
      · exact hUE hx
    · intro hx
      by_cases hxU : x ∈ U
      · exact Or.inr hxU
      · exact Or.inl ⟨hx, hxU⟩
  · rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · change Disjoint ((1 : G) • (E \ U)) (ρ • U)
      rw [one_smul]
      exact disjoint_sdiff_left.mono_right hρUU
    · change Disjoint (ρ • U) ((1 : G) • (E \ U))
      rw [one_smul]
      exact disjoint_sdiff_right.mono_left hρUU
    · exact absurd rfl h
  · ext x
    simp only [mem_iUnion, Bool.exists_bool, Bool.cond_false, Bool.cond_true, one_smul, mem_sdiff]
    constructor
    · rintro (⟨hx, hxU⟩ | hx)
      · exact ⟨hx, fun hxD => hxU (hDU hxD)⟩
      · rw [hρU] at hx
        obtain ⟨n, hn⟩ := mem_iUnion.1 hx
        exact ⟨hsub _ hn, fun hxD => Set.disjoint_left.1 (hdisj n) hn hxD⟩
    · rintro ⟨hx, hxD⟩
      by_cases hxU : x ∈ U
      · right
        obtain ⟨n, hn⟩ := mem_iUnion.1 hxU
        cases n with
        | zero => exact absurd (by simpa using hn) hxD
        | succ m => exact hρU ▸ mem_iUnion.2 ⟨m, hn⟩
      · exact Or.inl ⟨hx, hxU⟩

/-! ## 绕坐标轴的旋转 -/

/-- 引理 11.3 的证明所用：绕 `x` 轴转角 `a` 的旋转的矩阵。 -/
noncomputable def RxMat (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos a, -Real.sin a; 0, Real.sin a, Real.cos a]

/-- 引理 11.3 的证明所用：绕 `z` 轴转角 `a` 的旋转的矩阵。 -/
noncomputable def RzMat (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos a, -Real.sin a, 0; Real.sin a, Real.cos a, 0; 0, 0, 1]

/-- 引理 11.3 的证明所用：`Rx(a) ∈ SO(3)`。 -/
theorem RxMat_mem (a : ℝ) : RxMat a ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [RxMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | ring1 | linear_combination Real.cos_sq_add_sin_sq a
  · simp [RxMat, det_fin_three]
    linear_combination Real.cos_sq_add_sin_sq a

/-- 引理 11.3 的证明所用：`Rz(a) ∈ SO(3)`。 -/
theorem RzMat_mem (a : ℝ) : RzMat a ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [RzMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | ring1 | linear_combination Real.cos_sq_add_sin_sq a
  · simp [RzMat, det_fin_three]
    linear_combination Real.cos_sq_add_sin_sq a

/-- 引理 11.3 的证明所用：绕 `x` 轴的旋转。 -/
noncomputable def Rx (a : ℝ) : SO3 := ⟨RxMat a, RxMat_mem a⟩

/-- 引理 11.3 的证明所用：绕 `z` 轴的旋转。 -/
noncomputable def Rz (a : ℝ) : SO3 := ⟨RzMat a, RzMat_mem a⟩

/-- 引理 11.3 的证明所用：`Rx(a) Rx(b) = Rx(a + b)`。 -/
theorem Rx_mul (a b : ℝ) : Rx a * Rx b = Rx (a + b) := by
  apply Subtype.ext
  change RxMat a * RxMat b = RxMat (a + b)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RxMat, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

/-- 引理 11.3 的证明所用：`Rz(a) Rz(b) = Rz(a + b)`。 -/
theorem Rz_mul (a b : ℝ) : Rz a * Rz b = Rz (a + b) := by
  apply Subtype.ext
  change RzMat a * RzMat b = RzMat (a + b)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RzMat, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

/-- 引理 11.3 的证明所用：`Rx(a)ⁿ = Rx(n a)`。 -/
theorem Rx_pow (a : ℝ) (n : ℕ) : Rx a ^ n = Rx (n * a) := by
  induction n with
  | zero =>
    apply Subtype.ext
    change (1 : Matrix (Fin 3) (Fin 3) ℝ) = RxMat (((0 : ℕ) : ℝ) * a)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [RxMat]
  | succ n ih => rw [pow_succ, ih, Rx_mul]; push_cast; ring_nf

/-- 引理 11.3 的证明所用：`Rz(a)ⁿ = Rz(n a)`。 -/
theorem Rz_pow (a : ℝ) (n : ℕ) : Rz a ^ n = Rz (n * a) := by
  induction n with
  | zero =>
    apply Subtype.ext
    change (1 : Matrix (Fin 3) (Fin 3) ℝ) = RzMat (((0 : ℕ) : ℝ) * a)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [RzMat]
  | succ n ih => rw [pow_succ, ih, Rz_mul]; push_cast; ring_nf

/-- 引理 11.3 的证明所用：`n ≥ 1` 时 `cos n ≠ 1`，因为 `π` 是无理数。 -/
theorem cos_nat_ne_one {n : ℕ} (hn : n ≠ 0) : Real.cos n ≠ 1 := by
  rw [Ne, Real.cos_eq_one_iff]
  rintro ⟨k, hk⟩
  have hk0 : (k : ℝ) ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hk
    exact hn (by exact_mod_cast hk.symm)
  apply irrational_pi
  refine ⟨(n : ℚ) / (2 * k), ?_⟩
  push_cast
  rw [← hk]
  field_simp

/-! ## 引理 11.3 第 2 条 -/

/-- 引理 11.3 第 2 条的证明：直线 `L'` 上的点 `(0, 0, 1/2)`。 -/
noncomputable def cvec : E3 := WithLp.toLp 2 ![0, 0, 1 / 2]

/-- 引理 11.3 第 2 条的证明：绕过点 `(0, 0, 1/2)`、平行于 `x` 轴的直线 `L'` 转 `1` 弧度的旋转 `ρ'`。 -/
noncomputable def rhoCenter : E3 ≃ᵢ E3 :=
  IsometryEquiv.addRight cvec * SO3.toIsom (Rx 1) * IsometryEquiv.addRight (-cvec)

/-- 引理 11.3 第 2 条的证明：`ρ'ⁿ(0) = Rx(n)(-c) + c`。 -/
theorem rhoCenter_pow_zero (n : ℕ) : (rhoCenter ^ n) 0 = Rx n • (-cvec) + cvec := by
  induction n with
  | zero =>
    have h1 : Rx ((0 : ℕ) : ℝ) = 1 := by simpa using (Rx_pow 1 0).symm
    rw [pow_zero, h1, one_smul, neg_add_cancel]
    rfl
  | succ n ih =>
    rw [pow_succ', IsometryEquiv.mul_apply, ih]
    change Rx 1 • ((Rx n • (-cvec) + cvec) + -cvec) + cvec = Rx ((n + 1 : ℕ) : ℝ) • (-cvec) + cvec
    rw [add_neg_cancel_right, smul_smul, Rx_mul]
    push_cast
    ring_nf

/-- 引理 11.3 第 2 条的证明：`‖c‖ = 1/2`。 -/
theorem norm_cvec : ‖cvec‖ = 1 / 2 := by
  have h : ‖cvec‖ ^ 2 = (1 / 2) ^ 2 := by
    rw [norm_sq_E3]
    simp [cvec, dotProduct, Fin.sum_univ_three]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 h

/-- 引理 11.3 第 2 条：闭单位球 `B` 与 `B \ {0}` 分解等价。 -/
theorem absorbCenter : AbsorbCenter := by
  refine equidecomposable_absorb rhoCenter (fun n => ?_) (fun n => ?_)
  · -- `ρ'ⁿ(0)` 在 `B` 中：`‖Rx(n)(-c) + c‖ ≤ ‖c‖ + ‖c‖ = 1`。
    rw [isometry_smul_set, image_singleton, singleton_subset_iff, rhoCenter_pow_zero, ball3,
      mem_closedBall_zero_iff]
    calc ‖Rx n • (-cvec) + cvec‖ ≤ ‖Rx n • (-cvec)‖ + ‖cvec‖ := norm_add_le _ _
      _ = 1 := by rw [SO3_norm_smul, norm_neg, norm_cvec]; norm_num
  · -- `n ≥ 1` 时 `ρ'ⁿ(0) ≠ 0`：它的第三个坐标是 `(1 - cos n)/2`。
    rw [isometry_smul_set, image_singleton, disjoint_singleton]
    intro h0
    rw [rhoCenter_pow_zero] at h0
    have h2 := congrArg (fun z : E3 => WithLp.ofLp z 2) h0
    change (RxMat ((n + 1 : ℕ) : ℝ) *ᵥ WithLp.ofLp (-cvec)) 2 + WithLp.ofLp cvec 2 = 0 at h2
    simp [RxMat, cvec, mulVec, dotProduct, Fin.sum_univ_three] at h2
    exact cos_nat_ne_one (Nat.succ_ne_zero n) (by push_cast; linarith)

/-! ## 引理 11.3 第 1 条 -/

/-- 引理 11.3 第 1 条的证明：`z` 轴与 `S²` 的交点 `(0, 0, 1)`。 -/
noncomputable def e3 : E3 := WithLp.toLp 2 ![0, 0, 1]

/-- 引理 11.3 第 1 条的证明所用：旋转与取负交换。 -/
theorem SO3_smul_neg (A : SO3) (x : E3) : A • (-x) = -(A • x) := by
  apply WithLp.ofLp_injective 2
  change A.1 *ᵥ WithLp.ofLp (-x) = WithLp.ofLp (-(A • x))
  rw [WithLp.ofLp_neg, WithLp.ofLp_neg, mulVec_neg]
  rfl

/-- 引理 11.3 第 1 条的证明：`Rz(α)` 固定不在 `z` 轴上的向量 `y` 时，`cos α = 1`。 -/
theorem Rz_fix {α : ℝ} {y : Fin 3 → ℝ} (hy : y 0 ≠ 0 ∨ y 1 ≠ 0) (h : RzMat α *ᵥ y = y) :
    Real.cos α = 1 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  simp [RzMat, mulVec, dotProduct, Fin.sum_univ_three] at e0 e1
  have hc : (Real.cos α - 1) * (y 0 ^ 2 + y 1 ^ 2) = 0 := by
    linear_combination y 0 * e0 + y 1 * e1
  have hpos : 0 < y 0 ^ 2 + y 1 ^ 2 := by
    rcases hy with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (y 1)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (y 0)]
  have := (mul_eq_zero.1 hc).resolve_right hpos.ne'
  linarith

/-- 引理 11.3 第 1 条的证明：`S²` 中不等于 `±(0, 0, 1)` 的点不在 `z` 轴上。 -/
theorem off_axis {y : E3} (hy : y ∈ sphere2) (h1 : y ≠ e3) (h2 : y ≠ -e3) :
    WithLp.ofLp y 0 ≠ 0 ∨ WithLp.ofLp y 1 ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h0, h1'⟩ := h
  have hs := (mem_sphere2 y).1 hy
  simp only [dotProduct, Fin.sum_univ_three, h0, h1', mul_zero, zero_add] at hs
  have hz : WithLp.ofLp y 2 = 1 ∨ WithLp.ofLp y 2 = -1 := by
    have : (WithLp.ofLp y 2 - 1) * (WithLp.ofLp y 2 + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hz with hz | hz
  · apply h1
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp [e3, h0, h1', hz]
  · apply h2
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp [e3, h0, h1', hz]

/-- 引理 11.3 第 1 条的证明：不在 `z` 轴上的 `y`，使 `Rz((n + 1)θ) x = y` 的角 `θ` 只有可数多个，
相差 `2π/(n + 1)` 的整数倍。 -/
theorem angles_countable (n : ℕ) (x : E3) {y : E3}
    (hy : WithLp.ofLp y 0 ≠ 0 ∨ WithLp.ofLp y 1 ≠ 0) :
    {θ : ℝ | Rz ((n + 1) * θ) • x = y}.Countable := by
  rcases eq_empty_or_nonempty {θ : ℝ | Rz ((n + 1) * θ) • x = y} with h | ⟨θ₁, hθ₁⟩
  · rw [h]
    exact countable_empty
  have hθ₁' : Rz ((n + 1) * θ₁) • x = y := hθ₁
  refine (countable_range fun k : ℤ => θ₁ + k * (2 * Real.pi) / (n + 1)).mono ?_
  intro θ hθ
  have hθ' : Rz ((n + 1) * θ) • x = y := hθ
  have hfix : Rz ((n + 1) * (θ - θ₁)) • y = y := by
    calc Rz ((n + 1) * (θ - θ₁)) • y = Rz ((n + 1) * (θ - θ₁)) • (Rz ((n + 1) * θ₁) • x) := by
          rw [hθ₁']
      _ = Rz ((n + 1) * (θ - θ₁) + (n + 1) * θ₁) • x := by rw [smul_smul, Rz_mul]
      _ = y := by rw [show (n + 1 : ℝ) * (θ - θ₁) + (n + 1) * θ₁ = (n + 1) * θ by ring]; exact hθ'
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 (Rz_fix hy (congrArg WithLp.ofLp hfix))
  refine ⟨k, ?_⟩
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  change θ₁ + k * (2 * Real.pi) / (n + 1) = θ
  rw [hk]
  field_simp
  ring

/-- 引理 11.3 第 1 条：`D ⊆ S²` 可数，则 `S² ∼_{SO(3)} S² \ D`。取轴 `p` 使 `±p ∉ D`，再取角 `θ`
不属于可数集 `Θ`，`ρ` 是绕 `p` 转 `θ` 的旋转，`ρⁿ D`（`n ≥ 1`）与 `D` 不相交。 -/
theorem absorbCountable : AbsorbCountable := by
  intro D hDS hDc
  -- 取 `φ`，使轴 `p = Rx(φ) e₃` 满足 `±p ∉ D`：`p` 的第三个坐标是 `cos φ`。
  set T : Set ℝ := (fun z : E3 => WithLp.ofLp z 2) '' D ∪ (fun z : E3 => -WithLp.ofLp z 2) '' D
  have hT : T.Countable := (hDc.image _).union (hDc.image _)
  obtain ⟨s, hs, hsT⟩ : ∃ s ∈ Icc (-1 : ℝ) 1, s ∉ T := by
    by_contra h
    push Not at h
    have hzero := (hT.mono h).measure_zero MeasureTheory.volume
    rw [Real.volume_Icc] at hzero
    norm_num at hzero
  set Q := Rx (Real.arccos s) with hQ
  have hQe3 : WithLp.ofLp (Q • e3) 2 = s := by
    change (RxMat (Real.arccos s) *ᵥ WithLp.ofLp e3) 2 = s
    simp [RxMat, e3, mulVec, dotProduct, Fin.sum_univ_three, Real.cos_arccos hs.1 hs.2]
  have hp : Q • e3 ∉ D := fun h => hsT (Or.inl ⟨_, h, hQe3⟩)
  have hp' : -(Q • e3) ∉ D := fun h => hsT (Or.inr ⟨_, h, by simp [hQe3]⟩)
  -- `D' = Q⁻¹ D` 可数，它的点都不在 `z` 轴上。
  set D' := Q⁻¹ • D with hD'
  have hD'c : D'.Countable := by
    rw [hD', ← image_smul]
    exact hDc.image _
  have hD'axis : ∀ y ∈ D', WithLp.ofLp y 0 ≠ 0 ∨ WithLp.ofLp y 1 ≠ 0 := by
    rintro y ⟨d, hd, hdy⟩
    have hdy' : Q⁻¹ • d = y := hdy
    subst hdy'
    refine off_axis (SO3_smul_mem_sphere _ (hDS hd)) (fun h => hp ?_) (fun h => hp' ?_)
    · rw [← h, smul_inv_smul]
      exact hd
    · rw [← SO3_smul_neg, ← h, smul_inv_smul]
      exact hd
  -- 取角 `θ ∉ Θ`。
  set Θ : Set ℝ := ⋃ n : ℕ, ⋃ x ∈ D', ⋃ y ∈ D', {θ : ℝ | Rz ((n + 1) * θ) • x = y}
  have hΘ : Θ.Countable :=
    countable_iUnion fun n => hD'c.biUnion fun x _ => hD'c.biUnion fun y hy =>
      angles_countable n x (hD'axis y hy)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ ∉ Θ := by
    by_contra h
    push Not at h
    exact Cardinal.not_countable_real (hΘ.mono fun θ _ => h θ)
  -- `ρ = Q Rz(θ) Q⁻¹` 是绕 `p` 转 `θ` 的旋转。
  refine equidecomposable_absorb (Q * Rz θ * Q⁻¹) (fun n => ?_) (fun n => ?_)
  · rintro _ ⟨d, hd, rfl⟩
    exact SO3_smul_mem_sphere _ (hDS hd)
  · have hpow : (Q * Rz θ * Q⁻¹) ^ (n + 1) • D = Q • (Rz ((n + 1) * θ) • D') := by
      rw [conj_pow, Rz_pow, mul_smul, mul_smul, hD']
      push_cast
      rfl
    have hD : D = Q • D' := by rw [hD', smul_inv_smul]
    rw [hpow]
    conv_rhs => rw [hD]
    refine disjoint_smul_set.2 (Set.disjoint_left.2 ?_)
    rintro _ ⟨x, hx, rfl⟩ hy
    exact hθ (mem_iUnion.2 ⟨n, mem_iUnion₂.2 ⟨x, hx, mem_iUnion₂.2 ⟨_, hy, rfl⟩⟩⟩)

/-- 定理 11.5（Banach–Tarski 定理）：设选择公理成立，闭单位球 `B` 有 `ℝ³` 的等距变换群下的
悖论分解。由定理 11.4 和引理 11.3 的两条，按正文的证明。 -/
theorem banachTarski_of_ac (hAC : AxiomOfChoice.{0}) : BanachTarski :=
  banachTarski_of_absorb hAC absorbCountable absorbCenter

end AC.Ch11
