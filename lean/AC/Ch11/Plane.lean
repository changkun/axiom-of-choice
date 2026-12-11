import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.Inductions
import AC.Ch11.Basic

/-!
# 平面上的一个悖论集合（定理 11.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

平面是复数平面 `ℂ`，平面的等距变换群是 `ℂ ≃ᵢ ℂ`。`u = e^i`，`R(z) = u z` 是 Mathlib 的
旋转 `rotation`，`T(z) = z + 1` 是 `IsometryEquiv.addRight 1`。集合 `E` 是全体 `p(u)`，
`p` 取遍系数为自然数的多项式 `ℕ[X]`。

* 定理 11.2 的陈述是 `SierpinskiMazurkiewicz`。正文的证明引用 Lindemann 定理，Mathlib 没有它，
  所以定理本身只写出陈述；`sierpinskiMazurkiewicz_of_lindemann` 以 Lindemann 定理
  `LindemannTheorem` 为假设，按正文证明定理 11.2。
-/

namespace AC.Ch11

open Set Pointwise Function Polynomial

/-- 11.3 节：`u = e^i = cos 1 + i sin 1`。 -/
noncomputable def u : ℂ := Complex.exp Complex.I

/-- 11.3 节：Sierpiński–Mazurkiewicz 集 `E`，全体 `k₀ + k₁u + ⋯ + kₙuⁿ`（`kⱼ ∈ ℕ`），
即系数为自然数的多项式在 `u` 处的值。 -/
def smSet : Set ℂ := range fun p : ℕ[X] => aeval u p

/-- 11.3 节：绕原点转 `1` 弧度的旋转 `R(z) = u z`。 -/
noncomputable def smRot : ℂ ≃ᵢ ℂ := (rotation (Circle.exp 1)).toIsometryEquiv

/-- 11.3 节：平移 `T(z) = z + 1`。 -/
noncomputable def smTrans : ℂ ≃ᵢ ℂ := IsometryEquiv.addRight 1

/-- 11.3 节：`R(z) = u z`。 -/
theorem smRot_apply (z : ℂ) : smRot z = u * z := by
  simp [smRot, rotation_apply, Circle.coe_exp, u]

/-- 11.3 节：`T(z) = z + 1`。 -/
theorem smTrans_apply (z : ℂ) : smTrans z = z + 1 := IsometryEquiv.addRight_apply _ _

/-- 定理 11.2（Sierpiński–Mazurkiewicz 集）：`E = T[E] ∪ R[E]`，`T[E] ∩ R[E] = ∅`；因此 `R[E]`、
`T[E]` 是 `E` 的一个平面等距变换群下的悖论分解，各只用一块，群元素是 `R⁻¹` 和 `T⁻¹`。 -/
def SierpinskiMazurkiewicz : Prop :=
  smSet = smTrans '' smSet ∪ smRot '' smSet ∧ Disjoint (smTrans '' smSet) (smRot '' smSet) ∧
    IsParadoxicalDecomp (ℂ ≃ᵢ ℂ) smSet (smRot '' smSet) (smTrans '' smSet) ∧
    smRot⁻¹ • (smRot '' smSet) = smSet ∧ smTrans⁻¹ • (smTrans '' smSet) = smSet

/-- 定理 11.2 的证明所引（Lindemann 定理）：`α` 是非零代数数时，`e^α` 是超越数。 -/
def LindemannTheorem : Prop :=
  ∀ α : ℂ, α ≠ 0 → IsAlgebraic ℤ α → Transcendental ℤ (Complex.exp α)

/-- 定理 11.2 的证明所用：一块、一个群元素 `g`，给出 `A ∼_G g • A`。 -/
theorem equidecomposable_smul {G X : Type*} [Group G] [MulAction G X] (g : G) (A : Set X) :
    Equidecomposable G A (g • A) :=
  ⟨1, fun _ => A, fun _ => g, fun i j hij => absurd (Subsingleton.elim i j) hij,
    iUnion_const A, fun i j hij => absurd (Subsingleton.elim i j) hij, iUnion_const _⟩

/-- 定理 11.2 由 Lindemann 定理推出：按正文的证明，`u` 是超越数，所以 `E` 的每个点只以一种
方式写成 `p(u)`；常数项至少为 `1` 的 `p(u)` 组成 `T[E]`，常数项为 `0` 的组成 `R[E]`。 -/
theorem sierpinskiMazurkiewicz_of_lindemann (hL : LindemannTheorem) : SierpinskiMazurkiewicz := by
  -- `i` 是 `x² + 1` 的根，是代数数；由 Lindemann 定理 `u = e^i` 是超越数。
  have hI : IsAlgebraic ℤ Complex.I := by
    refine ⟨X ^ 2 + 1, fun h => ?_, by simp [Complex.I_sq]⟩
    have := congrArg (Polynomial.eval 0) h
    simp at this
  have hu : Transcendental ℤ u := hL _ Complex.I_ne_zero hI
  -- 表示的唯一性：`p(u) = q(u)` 推出 `p = q`。
  have huniq : ∀ p q : ℕ[X], aeval u p = aeval u q → p = q := by
    intro p q hpq
    apply map_injective (algebraMap ℕ ℤ) (Nat.cast_injective)
    by_contra hne
    apply hu
    refine ⟨p.map (algebraMap ℕ ℤ) - q.map (algebraMap ℕ ℤ), sub_ne_zero.2 hne, ?_⟩
    rw [map_sub, aeval_map_algebraMap, aeval_map_algebraMap, hpq, sub_self]
  -- `T[E] = {(p + 1)(u)}`，`R[E] = {(X p)(u)}`。
  have hT : ∀ p : ℕ[X], smTrans (aeval u p) = aeval u (p + 1) := by
    intro p
    simp [smTrans_apply]
  have hR : ∀ p : ℕ[X], smRot (aeval u p) = aeval u (X * p) := by
    intro p
    simp [smRot_apply]
  have hcover : smSet = smTrans '' smSet ∪ smRot '' smSet := by
    apply Subset.antisymm
    · rintro _ ⟨p, rfl⟩
      -- `p = (p ÷ X) X + c`：`c = 0` 时 `p(u) ∈ R[E]`，`c ≥ 1` 时 `p(u) ∈ T[E]`。
      have hp := divX_mul_X_add p
      by_cases h0 : p.coeff 0 = 0
      · right
        have hXp : X * p.divX = p := by
          rw [mul_comm]
          simpa [h0] using hp
        exact ⟨aeval u p.divX, ⟨p.divX, rfl⟩, by rw [hR, hXp]⟩
      · left
        obtain ⟨c, hc⟩ : ∃ c, p.coeff 0 = c + 1 := ⟨p.coeff 0 - 1, by omega⟩
        have hp1 : p.divX * X + C c + 1 = p := by
          rw [add_assoc, ← C_1, ← C_add, ← hc]
          exact hp
        exact ⟨aeval u (p.divX * X + C c), ⟨_, rfl⟩, by rw [hT, hp1]⟩
    · rintro _ (⟨_, ⟨p, rfl⟩, rfl⟩ | ⟨_, ⟨p, rfl⟩, rfl⟩)
      · exact ⟨p + 1, (hT p).symm⟩
      · exact ⟨X * p, (hR p).symm⟩
  have hdisj : Disjoint (smTrans '' smSet) (smRot '' smSet) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ ⟨_, ⟨q, rfl⟩, hq⟩
    rw [hT, hR] at hq
    -- `X q = p + 1`，比较常数项得 `0 = p₀ + 1`。
    have := congrArg (fun r : ℕ[X] => r.coeff 0) (huniq _ _ hq)
    simp at this
  have hRinv : smRot⁻¹ • (smRot '' smSet) = smSet := by
    rw [← isometry_smul_set, inv_smul_smul]
  have hTinv : smTrans⁻¹ • (smTrans '' smSet) = smSet := by
    rw [← isometry_smul_set, inv_smul_smul]
  refine ⟨hcover, hdisj, ⟨⟨0, 0, by simp⟩, ?_, ?_, hdisj.symm, ?_, ?_⟩, hRinv, hTinv⟩
  · intro z hz
    rw [hcover]
    exact Or.inr hz
  · intro z hz
    rw [hcover]
    exact Or.inl hz
  · conv_rhs => rw [← hRinv]
    exact equidecomposable_smul _ _
  · conv_rhs => rw [← hTinv]
    exact equidecomposable_smul _ _

end AC.Ch11
