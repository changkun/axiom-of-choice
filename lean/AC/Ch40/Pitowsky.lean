import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import AC.Sec05

/-!
# 自旋 1/2 函数（定义 40.4，定理 40.3 第 1 条）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 球面 `S²` 是 `ℝ³`（`EuclideanSpace ℝ (Fin 3)`）中的单位球面 `Metric.sphere 0 1`。自旋 1/2 函数
  写成 `s : ℝ³ → ℤ`，条件只对球面上的点提出，球面以外的值不起作用。
* 圆周 `C(x, θ)` 用参数表示：`x`、`e₁`、`e₂` 规范正交时，
  `circlePoint x e₁ e₂ θ φ = cos θ · x + sin θ · (cos φ · e₁ + sin φ · e₂)`，`φ` 取遍 `[0, 2π)`
  时它恰好走遍 `C(x, θ)` 一次（`circlePoint_mem` 证明它在球面上，与 `x` 的夹角是 `θ`），
  弧长是 `sin θ · φ`。所以按弧长归一化的测度对应于 `[0, 2π)` 上的 Lebesgue 测度除以 `2π`。
  "在圆周上可测"写成参数的集合是 Lebesgue 可测的，即 Mathlib 的 `NullMeasurableSet`
  （对 Lebesgue 测度的零测集作完备化后可测），不是 Borel 可测。换一组 `e₁`、`e₂`，参数只差
  一个旋转或反射，可测性和测度都不变，所以对每一组提出条件与对某一组提出条件是一回事。
* 定理 40.3 第 1 条说的是 ZFC 加 CH 中的可证性。`SpinHalfOfCH` 是它在 Lean 中的读法：
  由第 0.5 节的连续统假设推出存在自旋 1/2 函数。它只有陈述。
-/

namespace AC.Ch40

open MeasureTheory Set

/-- 定义 40.4：三维欧氏空间 `ℝ³`。 -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- 定义 40.4：`x`、`e₁`、`e₂` 规范正交时，圆周 `C(x, θ)` 上参数为 `φ` 的点。 -/
noncomputable def circlePoint (x e₁ e₂ : E3) (θ φ : ℝ) : E3 :=
  Real.cos θ • x + Real.sin θ • (Real.cos φ • e₁ + Real.sin φ • e₂)

/-- 定义 40.4：`circlePoint x e₁ e₂ θ φ` 在单位球面上，与 `x` 的夹角是 `θ`（`0 ≤ θ ≤ π`），
即它属于圆周 `C(x, θ)`。 -/
theorem circlePoint_mem {x e₁ e₂ : E3} (h : Orthonormal ℝ ![x, e₁, e₂]) {θ : ℝ} (h0 : 0 ≤ θ)
    (hπ : θ ≤ Real.pi) (φ : ℝ) :
    ‖circlePoint x e₁ e₂ θ φ‖ = 1 ∧ InnerProductGeometry.angle x (circlePoint x e₁ e₂ θ φ) = θ := by
  have hx : ‖x‖ = 1 := by simpa using h.norm_eq_one 0
  have h1 : ‖e₁‖ = 1 := by simpa using h.norm_eq_one 1
  have h2 : ‖e₂‖ = 1 := by simpa using h.norm_eq_one 2
  have hx1 : inner ℝ x e₁ = 0 := by simpa using h.inner_eq_zero (i := 0) (j := 1) (by decide)
  have hx2 : inner ℝ x e₂ = 0 := by simpa using h.inner_eq_zero (i := 0) (j := 2) (by decide)
  have h12 : inner ℝ e₁ e₂ = 0 := by simpa using h.inner_eq_zero (i := 1) (j := 2) (by decide)
  have hxx : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have h11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have h22 : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  have h1x : inner ℝ e₁ x = 0 := by rw [real_inner_comm]; exact hx1
  have h2x : inner ℝ e₂ x = 0 := by rw [real_inner_comm]; exact hx2
  have hin : inner ℝ x (circlePoint x e₁ e₂ θ φ) = Real.cos θ := by
    simp only [circlePoint, inner_add_right, real_inner_smul_right, hxx, hx1, hx2]
    ring
  have hnorm : ‖circlePoint x e₁ e₂ θ φ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [circlePoint, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hxx, hx1, hx2, h11, h12, h22, h21, h1x, h2x]
    have := Real.sin_sq_add_cos_sq θ
    have := Real.sin_sq_add_cos_sq φ
    nlinarith [this]
  have hn : ‖circlePoint x e₁ e₂ θ φ‖ = 1 := by
    have := norm_nonneg (circlePoint x e₁ e₂ θ φ)
    nlinarith [hnorm]
  refine ⟨hn, ?_⟩
  rw [InnerProductGeometry.angle, hin, hx, hn, mul_one, div_one, Real.arccos_cos h0 hπ]

/-- 定义 40.4（自旋 1/2 函数）：`s` 在单位球面上只取 `1` 和 `-1`，`s(-x) = -s(x)`；对球面上的每个
`x` 和每个 `0 < θ < π`，圆周 `C(x, θ)` 上满足 `s(y) = s(x)` 的点组成的集合可测，按弧长归一化的
测度是 `cos² (θ / 2)`。圆周写成参数 `φ ∈ [0, 2π)`，见 `circlePoint`；`Orthonormal ℝ ![x, e₁, e₂]`
包含 `x` 是单位向量。 -/
def IsSpinHalf (s : E3 → ℤ) : Prop :=
  (∀ x ∈ Metric.sphere (0 : E3) 1, s x = 1 ∨ s x = -1) ∧
    (∀ x ∈ Metric.sphere (0 : E3) 1, s (-x) = -s x) ∧
    ∀ x e₁ e₂ : E3, Orthonormal ℝ ![x, e₁, e₂] → ∀ θ : ℝ, 0 < θ → θ < Real.pi →
      NullMeasurableSet {φ ∈ Ico 0 (2 * Real.pi) | s (circlePoint x e₁ e₂ θ φ) = s x} ∧
        volume {φ ∈ Ico 0 (2 * Real.pi) | s (circlePoint x e₁ e₂ θ φ) = s x} =
          ENNReal.ofReal (2 * Real.pi * Real.cos (θ / 2) ^ 2)

/-- 定理 40.3 第 1 条在 Lean 中的读法：连续统假设（定义 0.5.4）推出存在自旋 1/2 函数。 -/
def SpinHalfOfCH : Prop := AC.Sec05.ContinuumHypothesis → ∃ s : E3 → ℤ, IsSpinHalf s

end AC.Ch40
