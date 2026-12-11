import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# CHSH 不等式与单态（命题 40.4，定义 40.3，推论 40.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 集合 `Λ` 是类型，σ-代数 `Σ` 是 `MeasurableSpace Λ`，概率测度是带 `IsProbabilityMeasure` 的
  `ρ : Measure Λ`。Mathlib 的测度对每个子集都有值（`Σ` 上的测度所诱导的外测度），下面只用到
  它在 `Σ` 中的集合上的值。`ρ.real S` 是 `ρ S` 作为实数。
* 取值为 `1` 和 `-1` 的函数是 `X : Λ → ℤ` 连同 `IsSignFun X`：每个值是 `1` 或 `-1`，两个取值的
  集合都属于 `Σ`。`corr ρ X Y` 是命题 40.4 中的 `E(XY)`，由两个集合的测度定义，不用积分。
* 命题 40.4 的证明照正文：`block` 把 `Λ` 按四个函数的取值分成至多 16 块，每个 `E(XY)` 是各块的
  测度乘以 `XY` 在该块上的值之和（`corr_eq_sum`），组合 `C` 在每块上是 `2` 或 `-2`。只用到测度的
  有限可加性（`sum_measureReal_preimage_singleton`）。
* 定义 40.3 用于单态：平面上的方向写成角 `a : ℝ`，即单位向量 `(cos a, sin a)`。两个方向的夹角
  `θ` 满足 `cos θ = cos (a - b)`，所以 `sin² (θ / 2) = (1 - cos θ) / 2 = sin² ((a - b) / 2)`。
  `IsSingletModel` 只写出正文在定义 40.3 之后列出的要求。
-/

namespace AC.Ch40

universe u

open MeasureTheory Set

/-! ## 命题 40.4 -/

section CHSH

variable {Λ : Type u} [MeasurableSpace Λ]

/-- 命题 40.4：函数 `X` 只取 `1` 和 `-1` 两个值，每个取值的集合属于 σ-代数。 -/
def IsSignFun (X : Λ → ℤ) : Prop :=
  (∀ l, X l = 1 ∨ X l = -1) ∧ MeasurableSet {l | X l = 1} ∧ MeasurableSet {l | X l = -1}

/-- 命题 40.4：`E(XY) = ρ({λ : X(λ)Y(λ) = 1}) - ρ({λ : X(λ)Y(λ) = -1})`。 -/
noncomputable def corr (ρ : Measure Λ) (X Y : Λ → ℤ) : ℝ :=
  ρ.real {l | X l * Y l = 1} - ρ.real {l | X l * Y l = -1}

/-- 命题 40.4 的证明：`true` 对应 `1`，`false` 对应 `-1`。 -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- 命题 40.4 的证明：`l` 所在的块，记下四个函数在 `l` 处是否取值 `1`。 -/
def block (A A' B B' : Λ → ℤ) (l : Λ) : Bool × Bool × Bool × Bool :=
  (decide (A l = 1), decide (A' l = 1), decide (B l = 1), decide (B' l = 1))

/-- 命题 40.4 的证明：取值为 `±1` 的函数在 `l` 处的值由"是否取 `1`"确定。 -/
theorem eq_sgn_decide {X : Λ → ℤ} (hX : IsSignFun X) (l : Λ) : X l = sgn (decide (X l = 1)) := by
  rcases hX.1 l with h | h <;> simp [sgn, h]

/-- 命题 40.4 的证明：`X` 取值 `sgn b` 的集合，即"是否取 `1`"等于 `b` 的集合，属于 σ-代数。 -/
theorem measurableSet_decide {X : Λ → ℤ} (hX : IsSignFun X) (b : Bool) :
    MeasurableSet {l | decide (X l = 1) = b} := by
  cases b
  · have : {l | decide (X l = 1) = false} = {l | X l = -1} := by
      ext l
      rcases hX.1 l with h | h <;> simp [h]
    rw [this]
    exact hX.2.2
  · have : {l | decide (X l = 1) = true} = {l | X l = 1} := by
      ext l
      simp
    rw [this]
    exact hX.2.1

/-- 命题 40.4 的证明：每一块都属于 σ-代数。 -/
theorem measurableSet_block {A A' B B' : Λ → ℤ} (hA : IsSignFun A) (hA' : IsSignFun A')
    (hB : IsSignFun B) (hB' : IsSignFun B') (v : Bool × Bool × Bool × Bool) :
    MeasurableSet (block A A' B B' ⁻¹' {v}) := by
  obtain ⟨v₁, v₂, v₃, v₄⟩ := v
  have : block A A' B B' ⁻¹' {(v₁, v₂, v₃, v₄)} =
      {l | decide (A l = 1) = v₁} ∩ {l | decide (A' l = 1) = v₂} ∩
        {l | decide (B l = 1) = v₃} ∩ {l | decide (B' l = 1) = v₄} := by
    ext l
    simp [block, and_assoc]
  rw [this]
  exact (((measurableSet_decide hA v₁).inter (measurableSet_decide hA' v₂)).inter
    (measurableSet_decide hB v₃)).inter (measurableSet_decide hB' v₄)

/-- 命题 40.4 的证明：`f` 把 `Λ` 分成有限多块，每块属于 σ-代数，`X` 和 `Y` 在每块上是常数
`sX b`、`sY b`，乘积是 `±1`。则 `E(XY)` 是各块的测度乘以 `XY` 在该块上的值之和。 -/
theorem corr_eq_sum {β : Type*} [Fintype β] [DecidableEq β] (ρ : Measure Λ) [IsFiniteMeasure ρ]
    (f : Λ → β) (hf : ∀ b, MeasurableSet (f ⁻¹' {b})) {X Y : Λ → ℤ} (sX sY : β → ℤ)
    (hX : ∀ l, X l = sX (f l)) (hY : ∀ l, Y l = sY (f l))
    (hs : ∀ b, sX b * sY b = 1 ∨ sX b * sY b = -1) :
    corr ρ X Y = ∑ b, ρ.real (f ⁻¹' {b}) * ((sX b * sY b : ℤ) : ℝ) := by
  -- `{XY = c}` 是 `f` 下一个有限集的原像。
  have hset : ∀ c : ℤ, {l | X l * Y l = c} =
      f ⁻¹' ↑(Finset.univ.filter fun b => sX b * sY b = c) := by
    intro c
    ext l
    simp [hX, hY]
  have hsum : ∀ c : ℤ, ρ.real {l | X l * Y l = c} =
      ∑ b ∈ Finset.univ.filter (fun b => sX b * sY b = c), ρ.real (f ⁻¹' {b}) := by
    intro c
    rw [hset c, sum_measureReal_preimage_singleton _ (fun b _ => hf b)]
  unfold corr
  rw [hsum 1, hsum (-1), Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases hs b with h | h
  · rw [h]
    simp
  · rw [h]
    simp

/-- 命题 40.4 的证明：四个取值为 `±1` 的数，`AB + AB' + A'B - A'B'` 是 `2` 或 `-2`。 -/
theorem chsh_combination (v : Bool × Bool × Bool × Bool) :
    sgn v.1 * sgn v.2.2.1 + sgn v.1 * sgn v.2.2.2 + sgn v.2.1 * sgn v.2.2.1 -
        sgn v.2.1 * sgn v.2.2.2 = 2 ∨
      sgn v.1 * sgn v.2.2.1 + sgn v.1 * sgn v.2.2.2 + sgn v.2.1 * sgn v.2.2.1 -
        sgn v.2.1 * sgn v.2.2.2 = -2 := by
  obtain ⟨a, a', b, b'⟩ := v
  cases a <;> cases a' <;> cases b <;> cases b' <;> decide

/-- 命题 40.4（CHSH 不等式）：`ρ` 是 `Λ` 上 σ-代数上的概率测度，`A`、`A'`、`B`、`B'` 只取 `1`
和 `-1`，每个取值的集合都属于 σ-代数，则 `|E(AB) + E(AB') + E(A'B) - E(A'B')| ≤ 2`。 -/
theorem chsh (ρ : Measure Λ) [IsProbabilityMeasure ρ] {A A' B B' : Λ → ℤ} (hA : IsSignFun A)
    (hA' : IsSignFun A') (hB : IsSignFun B) (hB' : IsSignFun B') :
    |corr ρ A B + corr ρ A B' + corr ρ A' B - corr ρ A' B'| ≤ 2 := by
  classical
  set f := block A A' B B'
  have hf := measurableSet_block hA hA' hB hB'
  -- 四个函数在每块上都是常数。
  have h1 : ∀ l, A l = sgn (f l).1 := fun l => eq_sgn_decide hA l
  have h2 : ∀ l, A' l = sgn (f l).2.1 := fun l => eq_sgn_decide hA' l
  have h3 : ∀ l, B l = sgn (f l).2.2.1 := fun l => eq_sgn_decide hB l
  have h4 : ∀ l, B' l = sgn (f l).2.2.2 := fun l => eq_sgn_decide hB' l
  have hpm : ∀ b c : Bool, sgn b * sgn c = 1 ∨ sgn b * sgn c = -1 := by
    intro b c
    cases b <;> cases c <;> decide
  -- 每个 `E(XY)` 是各块测度的组合。
  rw [corr_eq_sum ρ f hf (fun v => sgn v.1) (fun v => sgn v.2.2.1) h1 h3 (fun v => hpm _ _),
    corr_eq_sum ρ f hf (fun v => sgn v.1) (fun v => sgn v.2.2.2) h1 h4 (fun v => hpm _ _),
    corr_eq_sum ρ f hf (fun v => sgn v.2.1) (fun v => sgn v.2.2.1) h2 h3 (fun v => hpm _ _),
    corr_eq_sum ρ f hf (fun v => sgn v.2.1) (fun v => sgn v.2.2.2) h2 h4 (fun v => hpm _ _),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  -- 各块测度之和是 `1`。
  have htot : ∑ v, ρ.real (f ⁻¹' {v}) = 1 := by
    rw [sum_measureReal_preimage_singleton _ (fun v _ => hf v)]
    simp
  calc |∑ v, (ρ.real (f ⁻¹' {v}) * ((sgn v.1 * sgn v.2.2.1 : ℤ) : ℝ) +
          ρ.real (f ⁻¹' {v}) * ((sgn v.1 * sgn v.2.2.2 : ℤ) : ℝ) +
          ρ.real (f ⁻¹' {v}) * ((sgn v.2.1 * sgn v.2.2.1 : ℤ) : ℝ) -
          ρ.real (f ⁻¹' {v}) * ((sgn v.2.1 * sgn v.2.2.2 : ℤ) : ℝ))|
      ≤ ∑ v, |ρ.real (f ⁻¹' {v}) * ((sgn v.1 * sgn v.2.2.1 : ℤ) : ℝ) +
          ρ.real (f ⁻¹' {v}) * ((sgn v.1 * sgn v.2.2.2 : ℤ) : ℝ) +
          ρ.real (f ⁻¹' {v}) * ((sgn v.2.1 * sgn v.2.2.1 : ℤ) : ℝ) -
          ρ.real (f ⁻¹' {v}) * ((sgn v.2.1 * sgn v.2.2.2 : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ v, ρ.real (f ⁻¹' {v}) * 2 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have hC := chsh_combination v
        have hnn : 0 ≤ ρ.real (f ⁻¹' {v}) := measureReal_nonneg
        rw [← mul_add, ← mul_add, ← mul_sub, abs_mul, abs_of_nonneg hnn]
        congr 1
        rcases hC with hC | hC
        · have : ((sgn v.1 * sgn v.2.2.1 : ℤ) : ℝ) + ((sgn v.1 * sgn v.2.2.2 : ℤ) : ℝ) +
              ((sgn v.2.1 * sgn v.2.2.1 : ℤ) : ℝ) - ((sgn v.2.1 * sgn v.2.2.2 : ℤ) : ℝ) = 2 := by
            exact_mod_cast hC
          rw [this]
          norm_num
        · have : ((sgn v.1 * sgn v.2.2.1 : ℤ) : ℝ) + ((sgn v.1 * sgn v.2.2.2 : ℤ) : ℝ) +
              ((sgn v.2.1 * sgn v.2.2.1 : ℤ) : ℝ) - ((sgn v.2.1 * sgn v.2.2.2 : ℤ) : ℝ) = -2 := by
            exact_mod_cast hC
          rw [this]
          norm_num
    _ = 2 := by rw [← Finset.sum_mul, htot, one_mul]

end CHSH

/-! ## 定义 40.3 与推论 40.1 -/

section Singlet

variable {Λ : Type u} [MeasurableSpace Λ]

/-- 定义 40.3（用于单态，见定义之后的一段）：隐变量的集合 `Λ` 上有概率测度 `ρ`；对每个方向
`a`（平面上的角），第一个粒子沿 `a` 的结果 `A a` 和第二个粒子沿 `a` 的结果 `B a` 是 `Λ` 上只取
`±1` 的函数，每个取值的集合属于 σ-代数；对所有方向 `a`、`b`，两个结果相同的那些 `λ` 的测度是
`sin² (θ / 2)`，`θ` 是两个方向的夹角，即 `sin² ((a - b) / 2)`。`A a` 不依赖于 `b`，这是定域性。 -/
def IsSingletModel (ρ : Measure Λ) (A B : ℝ → Λ → ℤ) : Prop :=
  IsProbabilityMeasure ρ ∧ (∀ a, IsSignFun (A a)) ∧ (∀ b, IsSignFun (B b)) ∧
    ∀ a b, ρ.real {l | A a l = B b l} = Real.sin ((a - b) / 2) ^ 2

/-- 推论 40.1 的证明：在这样的模型中 `E(A_a B_b) = sin² (θ/2) - cos² (θ/2) = -cos θ`。 -/
theorem corr_of_isSingletModel {ρ : Measure Λ} {A B : ℝ → Λ → ℤ} (h : IsSingletModel ρ A B)
    (a b : ℝ) : corr ρ (A a) (B b) = -Real.cos (a - b) := by
  obtain ⟨hρ, hA, hB, hp⟩ := h
  -- 对取值 `±1` 的函数，`XY = 1` 当且仅当 `X = Y`，`XY = -1` 当且仅当 `X ≠ Y`。
  have e1 : {l | A a l * B b l = 1} = {l | A a l = B b l} := by
    ext l
    rcases (hA a).1 l with h1 | h1 <;> rcases (hB b).1 l with h2 | h2 <;> simp [h1, h2]
  have e2 : {l | A a l * B b l = -1} = {l | A a l = B b l}ᶜ := by
    ext l
    rcases (hA a).1 l with h1 | h1 <;> rcases (hB b).1 l with h2 | h2 <;> simp [h1, h2]
  have hm : MeasurableSet {l | A a l = B b l} := by
    have : {l | A a l = B b l} = ({l | A a l = 1} ∩ {l | B b l = 1}) ∪
        ({l | A a l = -1} ∩ {l | B b l = -1}) := by
      ext l
      rcases (hA a).1 l with h1 | h1 <;> rcases (hB b).1 l with h2 | h2 <;> simp [h1, h2]
    rw [this]
    exact ((hA a).2.1.inter (hB b).2.1).union ((hA a).2.2.inter (hB b).2.2)
  unfold corr
  rw [e1, e2, measureReal_compl hm, probReal_univ, hp a b]
  have hc : Real.cos (a - b) = Real.cos (2 * ((a - b) / 2)) := by ring_nf
  rw [hc, Real.cos_two_mul, Real.cos_sq']
  ring

/-- 推论 40.1：单态的两个粒子沿平面上各方向的自旋测量，没有定义 40.3 意义下的定域隐变量模型。
证明照正文：取 `a`、`b`、`a'`、`b'` 依次在 0 度、45 度、90 度、-45 度，命题 40.4 的左边是
`2√2 > 2`。 -/
theorem no_singletModel :
    ¬ ∃ (Λ : Type u) (_ : MeasurableSpace Λ) (ρ : Measure Λ) (A B : ℝ → Λ → ℤ),
      IsSingletModel ρ A B := by
  rintro ⟨Λ, _, ρ, A, B, h⟩
  have := h.1
  have hc := chsh ρ (h.2.1 0) (h.2.1 (Real.pi / 2)) (h.2.2.1 (Real.pi / 4))
    (h.2.2.1 (-(Real.pi / 4)))
  rw [corr_of_isSingletModel h, corr_of_isSingletModel h, corr_of_isSingletModel h,
    corr_of_isSingletModel h] at hc
  have e1 : Real.cos (0 - Real.pi / 4) = √2 / 2 := by
    rw [zero_sub, Real.cos_neg, Real.cos_pi_div_four]
  have e2 : Real.cos (0 - -(Real.pi / 4)) = √2 / 2 := by
    rw [zero_sub, neg_neg, Real.cos_pi_div_four]
  have e3 : Real.cos (Real.pi / 2 - Real.pi / 4) = √2 / 2 := by
    rw [show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have e4 : Real.cos (Real.pi / 2 - -(Real.pi / 4)) = -(√2 / 2) := by
    rw [show Real.pi / 2 - -(Real.pi / 4) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  rw [e1, e2, e3, e4] at hc
  have hs : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have : -(√2 / 2) + -(√2 / 2) + -(√2 / 2) - -(-(√2 / 2)) = -(2 * √2) := by ring
  rw [this, abs_neg, abs_of_pos (by positivity)] at hc
  linarith

end Singlet

end AC.Ch40
