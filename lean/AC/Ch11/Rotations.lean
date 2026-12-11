import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import AC.Ch08.FreeGroup
import AC.Ch11.FreeGroup

/-!
# 两个旋转生成自由群（定义 11.2 中的 `SO(3)`，引理 11.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* `ℝ³` 是 `EuclideanSpace ℝ (Fin 3)`，它的范数是 `√(x₁² + x₂² + x₃²)`。`SO(3)` 是 Mathlib 的
  `Matrix.specialOrthogonalGroup (Fin 3) ℝ`，即满足 `AᵀA = I`、`det A = 1` 的矩阵。
  它在 `ℝ³` 上的作用是 Mathlib 的作用，`A • x` 是矩阵乘向量。
* `σ`、`τ` 是正文的两个矩阵，`rotHom` 是把 `a`、`b` 换成 `σ`、`τ` 得到的同态 `F₂ → SO(3)`。
-/

namespace AC.Ch11

open Set Pointwise Function Matrix Sec06 FreeGroup

/-- 定义 11.2：三维空间 `ℝ³`，带欧氏范数。 -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- 定义 11.2：`SO(3)`，满足 `AᵀA = I`、`det A = 1` 的 `3 × 3` 实矩阵组成的群。 -/
abbrev SO3 : Type := specialOrthogonalGroup (Fin 3) ℝ

/-- 定义 11.2：`A • x` 的坐标是 `A` 乘 `x` 的坐标。 -/
theorem rotation_smul_apply (A : SO3) (x : E3) (i : Fin 3) : (A • x) i = (A.1 *ᵥ WithLp.ofLp x) i :=
  rfl

/-- 定义 11.2：单位球面 `S² = {x ∈ ℝ³ : ‖x‖ = 1}`。 -/
def sphere2 : Set E3 := Metric.sphere 0 1

/-- 11.5 节：闭单位球 `B = {x ∈ ℝ³ : ‖x‖ ≤ 1}`。 -/
def ball3 : Set E3 := Metric.closedBall 0 1

/-- 11.4 节：绕 `z` 轴的旋转 `σ`，转角的余弦是 `3/5`。 -/
noncomputable def σMat : Matrix (Fin 3) (Fin 3) ℝ := !![3/5, -4/5, 0; 4/5, 3/5, 0; 0, 0, 1]

/-- 11.4 节：绕 `x` 轴的旋转 `τ`，转角的余弦是 `3/5`。 -/
noncomputable def τMat : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 3/5, -4/5; 0, 4/5, 3/5]

/-- 11.4 节：`σ ∈ SO(3)`。 -/
theorem σMat_mem : σMat ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [σMat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · simp [σMat, det_fin_three]
    norm_num

/-- 11.4 节：`τ ∈ SO(3)`。 -/
theorem τMat_mem : τMat ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [τMat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · simp [τMat, det_fin_three]
    norm_num

/-- 11.4 节：`σ` 作为 `SO(3)` 的元素。 -/
noncomputable def σ : SO3 := ⟨σMat, σMat_mem⟩

/-- 11.4 节：`τ` 作为 `SO(3)` 的元素。 -/
noncomputable def τ : SO3 := ⟨τMat, τMat_mem⟩

/-- 11.4 节：生成元 `a`、`b` 对应的旋转 `σ`、`τ`。 -/
noncomputable def genRot : Fin 2 → SO3 := ![σ, τ]

/-- 引理 11.1 中的同态：把 `F₂` 的约化字中的 `a`、`b` 换成 `σ`、`τ`，乘积送到复合。 -/
noncomputable def rotHom : F₂ →* SO3 :=
  (FreeGroup.lift genRot).comp (Ch08.reducedWordMulEquiv (Fin 2)).toMonoidHom

/-- 引理 11.1 中的字 `x₁x₂⋯x_k` 表示的旋转 `x₁ ∘ x₂ ∘ ⋯ ∘ x_k`：字母 `(i, true)` 是第 `i` 个旋转，
`(i, false)` 是它的逆。 -/
noncomputable def wordRot (L : List (Fin 2 × Bool)) : SO3 :=
  (L.map fun x => cond x.2 (genRot x.1) (genRot x.1)⁻¹).prod

/-- 引理 11.1（两个旋转生成自由群）：由 `σ^{±1}`、`τ^{±1}` 组成的非空约化字都不是恒等变换；
因此 `rotHom` 是单射，它的像是 `σ`、`τ` 生成的子群 `H`。 -/
def TwoRotationsFree : Prop :=
  (∀ L : List (Fin 2 × Bool), IsReduced L → L ≠ [] → wordRot L ≠ 1) ∧
    Function.Injective rotHom ∧ rotHom.range = Subgroup.closure {σ, τ}

/-! ## 引理 11.1 的证明 -/

/-- 引理 11.1 的证明所用：`SO(3)` 中逆元的矩阵是转置。 -/
theorem SO3_inv_val (A : SO3) : (A⁻¹ : SO3).1 = A.1ᵀ := rfl

/-- 引理 11.1 的证明所用：单个字母表示的旋转。 -/
noncomputable def letterRot (x : Fin 2 × Bool) : SO3 := cond x.2 (genRot x.1) (genRot x.1)⁻¹

/-- 引理 11.1 的证明所用：`x w` 表示的旋转是 `x` 与 `w` 的复合。 -/
theorem wordRot_cons (x : Fin 2 × Bool) (L : List (Fin 2 × Bool)) :
    wordRot (x :: L) = letterRot x * wordRot L := by
  simp [wordRot, letterRot]

/-- 引理 11.1 的证明所用：字的连写表示旋转的复合。 -/
theorem wordRot_append (L₁ L₂ : List (Fin 2 × Bool)) :
    wordRot (L₁ ++ L₂) = wordRot L₁ * wordRot L₂ := by
  simp [wordRot]

/-- 引理 11.1 的证明：四个字母乘以 `5` 以后的整数矩阵 `5σ`、`5σ⁻¹`、`5τ`、`5τ⁻¹`。 -/
def intMat : Fin 2 × Bool → Matrix (Fin 3) (Fin 3) ℤ
  | (0, true) => !![3, -4, 0; 4, 3, 0; 0, 0, 5]
  | (0, false) => !![3, 4, 0; -4, 3, 0; 0, 0, 5]
  | (1, true) => !![5, 0, 0; 0, 3, -4; 0, 4, 3]
  | (1, false) => !![5, 0, 0; 0, 3, 4; 0, -4, 3]

/-- 引理 11.1 的证明：一个字的整数矩阵是各字母的整数矩阵之积。 -/
def intProd (L : List (Fin 2 × Bool)) : Matrix (Fin 3) (Fin 3) ℤ := (L.map intMat).prod

/-- 引理 11.1 的证明：`5 x` 是整数矩阵。 -/
theorem five_smul_letterRot (x : Fin 2 × Bool) :
    (5 : ℝ) • (letterRot x).1 = (intMat x).map (Int.castRingHom ℝ) := by
  obtain ⟨i, b⟩ := x
  fin_cases i <;> cases b <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [letterRot, genRot, σ, τ, σMat, τMat, intMat, SO3_inv_val] <;> norm_num

/-- 引理 11.1 的证明：长为 `k` 的字 `w` 满足 `5ᵏ w = intProd w`，所以 `w(1,0,0)` 的坐标是
`5⁻ᵏ` 乘整数。 -/
theorem five_pow_smul_wordRot (L : List (Fin 2 × Bool)) :
    (5 : ℝ) ^ L.length • (wordRot L).1 = (intProd L).map (Int.castRingHom ℝ) := by
  induction L with
  | nil => simp [wordRot, intProd]
  | cons x L ih =>
    rw [wordRot_cons, List.length_cons, intProd, List.map_cons, List.prod_cons, ← intProd,
      Matrix.map_mul, ← ih, ← five_smul_letterRot, Submonoid.coe_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← pow_succ']

/-- 引理 11.1 的证明：四个整数矩阵模 `5` 的约化。 -/
def m5 : Fin 2 × Bool → Matrix (Fin 3) (Fin 3) (ZMod 5)
  | (0, true) => !![3, 1, 0; 4, 3, 0; 0, 0, 0]
  | (0, false) => !![3, 4, 0; 1, 3, 0; 0, 0, 0]
  | (1, true) => !![0, 0, 0; 0, 3, 1; 0, 4, 3]
  | (1, false) => !![0, 0, 0; 0, 3, 4; 0, 1, 3]

/-- 引理 11.1 的证明：`m5 x` 是 `intMat x` 模 `5` 的约化。 -/
theorem intMat_map_five (x : Fin 2 × Bool) :
    (intMat x).map (Int.castRingHom (ZMod 5)) = m5 x := by
  obtain ⟨i, b⟩ := x
  fin_cases i <;> cases b <;> ext r c <;> fin_cases r <;> fin_cases c <;> decide

/-- 引理 11.1 的证明：一个字的整数矩阵模 `5` 的约化。 -/
theorem intProd_map_five (L : List (Fin 2 × Bool)) :
    (intProd L).map (Int.castRingHom (ZMod 5)) = (L.map m5).prod := by
  induction L with
  | nil => simp [intProd]
  | cons x L ih =>
    rw [intProd, List.map_cons, List.prod_cons, Matrix.map_mul, ← intProd, ih, intMat_map_five,
      List.map_cons, List.prod_cons]

/-- 引理 11.1 的证明：`(1, 0, 0)` 模 `5`。 -/
def e1 : Fin 3 → ZMod 5 := ![1, 0, 0]

/-- 引理 11.1 的证明：每个字母 `x` 对应模 `5` 的一条直线，它由 `gen x` 张成，`gen x` 是 `m5 x` 的像。 -/
def gen : Fin 2 × Bool → Fin 3 → ZMod 5
  | (0, true) => ![1, 3, 0]
  | (0, false) => ![3, 1, 0]
  | (1, true) => ![0, 3, 4]
  | (1, false) => ![0, 3, 1]

/-- 引理 11.1 的证明：向量 `v` 模 `5` 是 `gen x` 的非零倍数。 -/
def GoodVec (x : Fin 2 × Bool) (v : Fin 3 → ZMod 5) : Prop := ∃ c : ZMod 5, c ≠ 0 ∧ v = c • gen x

/-- 引理 11.1 的证明：`x` 不是 `y` 的逆时，`m5 x` 把 `gen y` 送到 `gen x` 的非零倍数。 -/
theorem m5_gen (x y : Fin 2 × Bool) (hxy : x.1 = y.1 → x.2 = y.2) :
    ∃ d : ZMod 5, d ≠ 0 ∧ m5 x *ᵥ gen y = d • gen x := by
  revert x y
  decide

/-- 引理 11.1 的证明：归纳的一步。 -/
theorem GoodVec.step {x y : Fin 2 × Bool} (hxy : x.1 = y.1 → x.2 = y.2) {v : Fin 3 → ZMod 5}
    (hv : GoodVec y v) : GoodVec x (m5 x *ᵥ v) := by
  obtain ⟨c, hc, rfl⟩ := hv
  obtain ⟨d, hd, hmul⟩ := m5_gen x y hxy
  have hcd : ∀ c d : ZMod 5, c ≠ 0 → d ≠ 0 → c * d ≠ 0 := by decide
  exact ⟨c * d, hcd c d hc hd, by rw [mulVec_smul, hmul, smul_smul]⟩

/-- 引理 11.1 的证明：以 `σ^{±1}` 结尾的非空约化字 `w`，`5ᵏ w(1,0,0)` 模 `5` 是 `w` 的第一个字母
对应的直线上的非零向量。 -/
theorem goodVec_of_sigma_end : ∀ (L : List (Fin 2 × Bool)) (x : Fin 2 × Bool),
    IsReduced (x :: L) → ((x :: L).getLast (List.cons_ne_nil _ _)).1 = 0 →
      GoodVec x (((x :: L).map m5).prod *ᵥ e1)
  | [], x, hr, hlast => by
    clear hr
    simp only [List.getLast_singleton] at hlast
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    unfold GoodVec
    obtain ⟨i, b⟩ := x
    revert hlast
    revert i b
    decide
  | y :: L, x, hred, hlast => by
    rw [isReduced_cons_cons] at hred
    have ih := goodVec_of_sigma_end L y hred.2 (by rwa [List.getLast_cons_cons] at hlast)
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec]
    exact GoodVec.step hred.1 ih

/-- 引理 11.1 的证明，以 `σ^{±1}` 结尾的情形：这样的非空约化字不是恒等变换。 -/
theorem wordRot_ne_one_of_sigma_end (L : List (Fin 2 × Bool)) (hred : IsReduced L)
    (hne : L ≠ []) (hlast : (L.getLast hne).1 = 0) : wordRot L ≠ 1 := by
  intro h1
  obtain ⟨x, L', rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨c, hc, hv⟩ := goodVec_of_sigma_end L' x hred hlast
  -- `5ᵏ w = 5ᵏ I`，所以 `intProd w = 5ᵏ I`，模 `5` 为零。
  have hint : intProd (x :: L') = (5 : ℤ) ^ (L'.length + 1) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
    have h := five_pow_smul_wordRot (x :: L')
    rw [h1, List.length_cons] at h
    ext i j
    have hij := congrArg (fun M => M i j) h
    simp only [OneMemClass.coe_one, Matrix.smul_apply, Matrix.map_apply, eq_intCast,
      smul_eq_mul, Matrix.one_apply] at hij
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs at hij ⊢ <;> exact_mod_cast hij.symm
  have hzero : ((x :: L').map m5).prod = 0 := by
    rw [← intProd_map_five, hint]
    ext i j
    have h5 : (Int.castRingHom (ZMod 5)) 5 = 0 := rfl
    change (Int.castRingHom (ZMod 5)) ((5 : ℤ) ^ (L'.length + 1) *
      (1 : Matrix (Fin 3) (Fin 3) ℤ) i j) = 0
    rw [_root_.map_mul, _root_.map_pow, h5, zero_pow (Nat.succ_ne_zero _), zero_mul]
  rw [hzero, zero_mulVec] at hv
  exact (by decide : ∀ c : ZMod 5, c ≠ 0 → ∀ x, (0 : Fin 3 → ZMod 5) ≠ c • gen x) c hc x hv

/-- 引理 11.1 的第一句：由 `σ^{±1}`、`τ^{±1}` 组成的非空约化字都不是恒等变换。以 `τ^{±1}` 结尾时，
`σ⁻¹ w σ` 化成以 `σ` 结尾的非空约化字。 -/
theorem wordRot_ne_one (L : List (Fin 2 × Bool)) (hred : IsReduced L) (hne : L ≠ []) :
    wordRot L ≠ 1 := by
  by_cases hlast : (L.getLast hne).1 = 0
  · exact wordRot_ne_one_of_sigma_end L hred hne hlast
  have hlast1 : (L.getLast hne).1 = 1 := by
    revert hlast
    generalize (L.getLast hne).1 = i
    revert i
    decide
  intro h1
  -- 在末尾接上 `σ` 仍是约化字，因为最后的字母是 `τ^{±1}`。
  have happend : ∀ L₀ (h₀ : L₀ ≠ []), IsReduced L₀ → (L₀.getLast h₀).1 = 1 →
      IsReduced (L₀ ++ [((0 : Fin 2), true)]) := by
    intro L₀ h₀ hred₀ hl₀
    unfold FreeGroup.IsReduced
    rw [List.isChain_append]
    refine ⟨hred₀, List.isChain_singleton _, ?_⟩
    intro a ha b hb hab
    rw [List.getLast?_eq_some_getLast h₀, Option.mem_some_iff] at ha
    subst ha
    simp only [List.head?_cons, Option.mem_some_iff] at hb
    subst hb
    rw [hl₀] at hab
    exact absurd hab (by decide)
  obtain ⟨x, L', rfl⟩ := List.exists_cons_of_ne_nil hne
  by_cases hx : x = ((0 : Fin 2), true)
  · -- `w = σ v`：`σ⁻¹ w σ = v σ`。
    subst hx
    have hL' : L' ≠ [] := by
      rintro rfl
      simp at hlast1
    have hred' : IsReduced L' := hred.infix ⟨[((0 : Fin 2), true)], [], by simp⟩
    have hlast' : (L'.getLast hL').1 = 1 := by rwa [List.getLast_cons hL'] at hlast1
    refine wordRot_ne_one_of_sigma_end (L' ++ [((0 : Fin 2), true)])
      (happend L' hL' hred' hlast') (by simp) (by simp) ?_
    have hw : wordRot L' = σ⁻¹ := by
      rw [wordRot_cons] at h1
      exact eq_inv_of_mul_eq_one_right h1
    rw [wordRot_append, hw]
    simp [wordRot, genRot]
  · -- `w` 不以 `σ` 开头：`σ⁻¹ w σ` 是约化字。
    have hred' : IsReduced (((0 : Fin 2), false) :: x :: L') := by
      rw [isReduced_cons_cons]
      refine ⟨fun h0 => ?_, hred⟩
      obtain ⟨xi, xb⟩ := x
      cases xb
      · rfl
      · exact absurd (Prod.ext h0.symm rfl : ((xi, true) : Fin 2 × Bool) = (0, true)) hx
    have hlast' : ((((0 : Fin 2), false) :: x :: L').getLast (List.cons_ne_nil _ _)).1 = 1 := by
      rwa [List.getLast_cons (List.cons_ne_nil _ _)]
    refine wordRot_ne_one_of_sigma_end ((((0 : Fin 2), false) :: x :: L') ++ [((0 : Fin 2), true)])
      (happend _ (List.cons_ne_nil _ _) hred' hlast') (by simp) (by simp) ?_
    rw [wordRot_append, wordRot_cons, h1]
    simp [wordRot, letterRot, genRot]

/-- 引理 11.1：两个旋转生成自由群。非空约化字不是恒等变换；把 `F₂` 的约化字中的 `a`、`b` 换成
`σ`、`τ` 得到的同态是单射，它的像是 `σ`、`τ` 生成的子群 `H`。 -/
theorem twoRotationsFree : TwoRotationsFree := by
  refine ⟨wordRot_ne_one, ?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro g hg
    by_contra hne
    set h := Ch08.reducedWordMulEquiv (Fin 2) g with hh
    have hh1 : h ≠ 1 := by
      rw [hh, Ne, MulEquiv.map_eq_one_iff]
      exact hne
    have hlift : FreeGroup.lift genRot h = 1 := hg
    rw [← FreeGroup.mk_toWord (x := h), FreeGroup.lift_mk] at hlift
    exact wordRot_ne_one h.toWord isReduced_toWord (by rwa [Ne, toWord_eq_nil_iff]) hlift
  · rw [rotHom, MonoidHom.range_comp, MonoidHom.range_eq_top.2 (MulEquiv.surjective _),
      ← MonoidHom.range_eq_map, FreeGroup.range_lift_eq_closure]
    congr 1
    ext g
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two,
      genRot, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩

end AC.Ch11
