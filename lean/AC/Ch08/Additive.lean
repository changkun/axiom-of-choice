import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.LinearAlgebra.Basis.Basic
import AC.Ch08.Basis

/-!
# 可加函数（命题 8.4、定理 8.5、定理 8.6、推论 8.7）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

可加函数是满足 `IsAdditive f` 的 Lean 函数 `f : ℝ → ℝ`（定义 8.3）。在一点连续是 Mathlib 的
`ContinuousAt f x`，`f` 的图像是平面 `ℝ × ℝ` 的子集 `{p | p.2 = f p.1}`，稠密是 Mathlib 的 `Dense`。

* 命题 8.4、定理 8.5、定理 8.6 按正文的证明。
* 推论 8.7 由推论 8.3（`exists_hamelBasis`）、定理 8.5 和定理 8.6 得到。
-/

namespace AC.Ch08

/-- 定义 8.3：`f : ℝ → ℝ` 是可加函数，即对所有实数 `x`、`y` 有 `f (x + y) = f x + f y`。 -/
def IsAdditive (f : ℝ → ℝ) : Prop := ∀ x y, f (x + y) = f x + f y

/-- 命题 8.4 第 1 条：可加函数 `f` 对每个有理数 `q` 和实数 `x` 满足 `f (q x) = q f(x)`。 -/
theorem IsAdditive.map_rat_mul {f : ℝ → ℝ} (hf : IsAdditive f) (q : ℚ) (x : ℝ) :
    f (q * x) = q * f x := by
  -- 把 `f` 看作加法群的同态 `F`。由 `f(0) = f(0) + f(0)` 和 `f(x) + f(-x) = f(0)`，
  -- 对整数 `n` 有 `f(n x) = n f(x)`；这是 Mathlib 的 `map_zsmul`，它对 `n` 归纳。
  let F : ℝ →+ ℝ := AddMonoidHom.mk' f hf
  have hz : ∀ (n : ℤ) (y : ℝ), f (n * y) = n * f y := fun n y => by
    have h := map_zsmul F n y
    rw [zsmul_eq_mul, zsmul_eq_mul] at h
    exact h
  -- `f(y) = f(n · y/n) = n f(y/n)`，即 `f(y/n) = f(y)/n`。
  have hd : ∀ (n : ℕ), 0 < n → ∀ y : ℝ, f (y / n) = f y / n := by
    intro n hn y
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have h := hz n (y / n)
    rw [Int.cast_natCast, mul_div_cancel₀ y hn'] at h
    rw [h, mul_div_cancel_left₀ _ hn']
  -- 合起来：`q = a / d`，`f(q x) = f(a · x/d) = a f(x)/d`。
  have hq : (q : ℝ) * x = q.num * (x / q.den) := by
    rw [Rat.cast_def]
    ring
  rw [hq, hz, hd _ q.pos, Rat.cast_def]
  ring

/-- 命题 8.4 第 2 条：可加函数 `f` 在某个开区间 `(a, b)` 上有上界，则 `f x = f(1) x` 对一切实数 `x` 成立。 -/
theorem IsAdditive.eq_mul_of_bddAbove {f : ℝ → ℝ} (hf : IsAdditive f) {a b : ℝ} (hab : a < b)
    (hbdd : BddAbove (f '' Set.Ioo a b)) : ∀ x, f x = f 1 * x := by
  obtain ⟨M, hM⟩ := hbdd
  have hM' : ∀ x ∈ Set.Ioo a b, f x ≤ M := fun x hx => hM ⟨x, hx, rfl⟩
  -- `g(x) = f(x) - f(1) x` 是可加函数，由第 1 条，对有理数 `q` 有 `g(q) = q g(1) = 0`。
  set g : ℝ → ℝ := fun x => f x - f 1 * x with hg
  have hgadd : IsAdditive g := fun x y => by
    simp only [hg, hf x y]
    ring
  have hgq : ∀ q : ℚ, g q = 0 := fun q => by
    have h := hgadd.map_rat_mul q 1
    rw [mul_one] at h
    rw [h]
    simp [hg]
  -- `g` 在 `(a, b)` 上以 `M' = M + |f(1)| max(|a|, |b|)` 为上界。
  set M' := M + |f 1| * max |a| |b| with hM'def
  have hgM : ∀ x ∈ Set.Ioo a b, g x ≤ M' := by
    intro x hx
    have h1 : |x| ≤ max |a| |b| := abs_le_max_abs_abs hx.1.le hx.2.le
    have h2 : -(f 1 * x) ≤ |f 1| * max |a| |b| :=
      calc -(f 1 * x) ≤ |f 1 * x| := neg_le_abs _
        _ = |f 1| * |x| := abs_mul _ _
        _ ≤ |f 1| * max |a| |b| := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    simp only [hg]
    linarith [hM' x hx]
  -- `ε = (b - a)/4`，取有理数 `r` 使 `|r - (a + b)/2| < ε`。
  set ε := (b - a) / 4 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (a + b) / 2 - ε < (a + b) / 2 + ε by linarith)
  -- 对 `|y| < ε`，`r + y` 与 `r - y` 都属于 `(a, b)`，所以 `|g(y)| ≤ M'`。
  have hsmall : ∀ y, |y| < ε → |g y| ≤ M' := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
    have h1 : (r : ℝ) + y ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    have h2 : (r : ℝ) - y ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    have e1 : g ((r : ℝ) + y) = g y := by rw [hgadd, hgq, zero_add]
    have e2 : g ((r : ℝ) - y) = -g y := by
      have h0 : g (y + -y) = g y + g (-y) := hgadd y (-y)
      rw [add_neg_cancel] at h0
      have g0 : g 0 = 0 := by simpa using hgq 0
      rw [sub_eq_add_neg, hgadd, hgq, zero_add]
      linarith
    rw [abs_le]
    constructor <;> linarith [hgM _ h1, hgM _ h2]
  have hM'nonneg : 0 ≤ M' := le_trans (abs_nonneg _) (hsmall 0 (by rw [abs_zero]; exact hεpos))
  -- 任取实数 `x` 和正整数 `n`，取有理数 `q` 使 `|x - q| < ε/n`，则 `|g(x)| ≤ M'/n`，所以 `g(x) = 0`。
  intro x
  have hgx : g x = 0 := by
    by_contra hne
    have hpos : 0 < |g x| := abs_pos.2 hne
    obtain ⟨n, hn⟩ := exists_nat_gt (M' / |g x|)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hM'nonneg hpos.le) hn
    obtain ⟨q, hq1, hq2⟩ :=
      exists_rat_btwn (show x - ε / n < x + ε / n by linarith [div_pos hεpos hn0])
    -- `g(x) = g(x - q)`，并且 `|n (x - q)| < ε`。
    have e1 : g x = g (x - q) := by
      have h := hgadd (x - q) q
      rw [sub_add_cancel, hgq, add_zero] at h
      exact h
    have hxq : |(n : ℝ) * (x - q)| < ε := by
      rw [abs_mul, abs_of_pos hn0]
      have : |x - q| < ε / n := by rw [abs_lt]; constructor <;> linarith
      calc (n : ℝ) * |x - q| < n * (ε / n) := mul_lt_mul_of_pos_left this hn0
        _ = ε := by field_simp
    have e2 : g ((n : ℝ) * (x - q)) = n * g (x - q) := by
      simpa using hgadd.map_rat_mul n (x - q)
    have h3 := hsmall _ hxq
    rw [e2, abs_mul, abs_of_pos hn0, ← e1] at h3
    have h4 : M' / |g x| * |g x| < n * |g x| := mul_lt_mul_of_pos_right hn hpos
    rw [div_mul_cancel₀ _ hpos.ne'] at h4
    linarith
  have : f x - f 1 * x = 0 := hgx
  linarith

/-- 命题 8.4 第 2 条（特别地）：在某一点 `x₀` 连续的可加函数 `f` 满足 `f x = f(1) x`。 -/
theorem IsAdditive.eq_mul_of_continuousAt {f : ℝ → ℝ} (hf : IsAdditive f) {x₀ : ℝ}
    (hc : ContinuousAt f x₀) : ∀ x, f x = f 1 * x := by
  -- 取 `δ > 0` 使 `|y - x₀| < δ` 时 `|f(y) - f(x₀)| < 1`，则 `f` 在 `(x₀ - δ, x₀ + δ)` 上以
  -- `f(x₀) + 1` 为上界。
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  refine hf.eq_mul_of_bddAbove (a := x₀ - δ) (b := x₀ + δ) (by linarith) ⟨f x₀ + 1, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hy' : dist y x₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have h1 := h hy'
  rw [Real.dist_eq] at h1
  linarith [le_abs_self (f y - f x₀)]

/-- 定理 8.5：如果 `ℝ` 有 Hamel 基，那么存在可加函数 `f`，它在每一点都不连续。 -/
theorem exists_discontinuous_of_hamelBasis {B : Set ℝ} (hB : IsHamelBasis B) :
    ∃ f : ℝ → ℝ, IsAdditive f ∧ ∀ x, ¬ ContinuousAt f x := by
  obtain ⟨hli, hspan⟩ := hB
  -- `B` 非空：空集张成的子空间只含 `0`。
  have hne : B.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Submodule.span_empty] at hspan
    have h1 : (1 : ℝ) ∈ (⊥ : Submodule ℚ ℝ) := hspan ▸ Submodule.mem_top
    exact one_ne_zero ((Submodule.mem_bot ℚ).1 h1)
  obtain ⟨b₀, hb₀⟩ := hne
  -- 把 `B` 写成 Mathlib 的基 `bas`；`f(x)` 是 `x` 在 `b₀` 处的坐标。
  let bas : Module.Basis B ℚ ℝ := Module.Basis.mk hli (by simp [hspan])
  let f : ℝ → ℝ := fun x => (bas.repr x ⟨b₀, hb₀⟩ : ℝ)
  -- 坐标是唯一的，`x + y` 的坐标是 `x` 与 `y` 的坐标之和，所以 `f` 可加；`f(b₀) = 1`。
  have hadd : IsAdditive f := fun x y => by
    change ((bas.repr (x + y)) ⟨b₀, hb₀⟩ : ℝ) = (bas.repr x ⟨b₀, hb₀⟩ : ℝ) + (bas.repr y ⟨b₀, hb₀⟩ : ℝ)
    rw [map_add, Finsupp.add_apply, Rat.cast_add]
  have hfb : f b₀ = 1 := by
    have hb : bas ⟨b₀, hb₀⟩ = b₀ := Module.Basis.mk_apply _ _ _
    have hr : bas.repr b₀ = Finsupp.single ⟨b₀, hb₀⟩ 1 := by
      rw [← bas.repr_self, hb]
    change ((bas.repr b₀) ⟨b₀, hb₀⟩ : ℝ) = 1
    rw [hr, Finsupp.single_eq_same, Rat.cast_one]
  refine ⟨f, hadd, fun x hx => ?_⟩
  -- 假设 `f` 在 `x` 连续。由命题 8.4，`f(y) = f(1) y` 对一切 `y` 成立。
  have hlin := hadd.eq_mul_of_continuousAt hx
  -- 由 `f(b₀) = 1` 得 `f(1) ≠ 0`。
  have h1 : f 1 ≠ 0 := by
    intro h
    have h' := hlin b₀
    rw [hfb, h, zero_mul] at h'
    exact one_ne_zero h'
  -- `f(√2 / f(1)) = √2` 不是有理数，而 `f` 只取有理数值，矛盾。
  have h2 : f (√2 / f 1) = √2 := by
    rw [hlin]
    field_simp
  exact irrational_sqrt_two ⟨bas.repr (√2 / f 1) ⟨b₀, hb₀⟩, h2⟩

/-- 定理 8.6：可加函数 `f` 不是 `c x` 的形式，则 `f` 的图像 `{(x, f x)}` 在平面中稠密。 -/
theorem dense_graph {f : ℝ → ℝ} (hf : IsAdditive f) (hlin : ¬ ∃ c : ℝ, ∀ x, f x = c * x) :
    Dense {p : ℝ × ℝ | p.2 = f p.1} := by
  -- 令 `c = f(1)`，取 `x₀` 使 `f(x₀) ≠ c x₀`。
  set c := f 1 with hc
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, f x₀ ≠ c * x₀ := by
    by_contra h
    exact hlin ⟨c, fun x => not_not.1 fun hx => h ⟨x, hx⟩⟩
  have hD : f x₀ - c * x₀ ≠ 0 := sub_ne_zero.2 hx₀
  -- `T(s, t) = s u + t v`，`u = (1, c)`，`v = (x₀, f(x₀))`。`T` 连续，并且是满射。
  let T : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + p.2 * x₀, p.1 * c + p.2 * f x₀)
  have hTc : Continuous T := by fun_prop
  have hTs : Function.Surjective T := by
    intro w
    refine ⟨(w.1 - (w.2 - c * w.1) / (f x₀ - c * x₀) * x₀, (w.2 - c * w.1) / (f x₀ - c * x₀)), ?_⟩
    ext
    · simp only [T]
      ring
    · simp only [T]
      field_simp
      ring
  -- `ℚ²` 在平面中稠密，所以 `T` 在 `ℚ²` 上的像也稠密。
  have hQ : DenseRange (fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hdense : DenseRange (T ∘ fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ))) :=
    hTs.denseRange.comp hQ hTc
  refine Dense.mono ?_ hdense
  -- 由命题 8.4，`T(p, q) = (p + q x₀, f(p + q x₀))` 在 `f` 的图像上。
  rintro _ ⟨⟨p, q⟩, rfl⟩
  have hp : f p = p * c := by
    have h := hf.map_rat_mul p 1
    rw [mul_one] at h
    rw [h, hc]
  change (p : ℝ) * c + q * f x₀ = f (p + q * x₀)
  rw [hf, hp, hf.map_rat_mul q x₀]

/-- 推论 8.7：存在可加函数 `f : ℝ → ℝ`，它在每一点都不连续，并且它的图像是平面的稠密子集。 -/
theorem exists_discontinuous_additive :
    ∃ f : ℝ → ℝ, IsAdditive f ∧ (∀ x, ¬ ContinuousAt f x) ∧ Dense {p : ℝ × ℝ | p.2 = f p.1} := by
  -- 由推论 8.3 和定理 8.5 得到在每一点都不连续的可加函数 `f`。
  obtain ⟨B, hB⟩ := exists_hamelBasis
  obtain ⟨f, hf, hdisc⟩ := exists_discontinuous_of_hamelBasis hB
  refine ⟨f, hf, hdisc, dense_graph hf ?_⟩
  -- `c x` 是连续函数，所以 `f` 不是 `c x` 的形式；再由定理 8.6，它的图像稠密。
  rintro ⟨c, hc⟩
  apply hdisc 0
  rw [show f = fun x => c * x from funext hc]
  exact (continuous_const.mul continuous_id).continuousAt

end AC.Ch08
