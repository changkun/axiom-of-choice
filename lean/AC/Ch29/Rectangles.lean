import AC.Ch29.Continuation
import AC.Ch29.Minimum

/-!
# 第 29 章：定理 29.6 证明的第 1、2 步（29.4 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

定理 29.6 说的是 ZF 的可证性，没有 Lean 声明。这里是它的证明中关于复数的部分：黎曼猜想等价于
"对 `𝒦` 的每个有理闭矩形 `K`，有正有理数 `ε`，使 `K` 中每个有理点 `s` 满足 `|η(s)| ≥ ε`"。
第 2 步用定理 29.5（`exists_min_rect`）求 `|η|` 在 `K` 上的最小值。第 3 步（有理逼近）和
"这是一个算术句子"没有形式化。
-/

namespace AC.Ch29

open Complex Set

/-- 定理 29.6 证明中的 `𝒦`：有理数 `a < b`、`c < d`，并且 `0 < a`、`b < 1/2`，或者 `1/2 < a`、`b < 1`；
矩形是 `rect a b c d`。 -/
def IsStripRect (a b c d : ℚ) : Prop :=
  a < b ∧ c < d ∧ ((0 < a ∧ b < 1 / 2) ∨ (1 / 2 < a ∧ b < 1))

/-- 定理 29.6 的证明：`η` 在 `Re s > 0` 上连续（`differentiableOn_eta`）。 -/
lemma continuousOn_eta : ContinuousOn eta {s : ℂ | 0 < s.re} :=
  differentiableOn_eta.continuousOn

/-- 定理 29.6 证明的第 2 步：设 `K` 是有理闭矩形，`a < b`，`c < d`，`0 < a`。`η` 在 `K` 中没有零点，
当且仅当有正有理数 `ε`，使 `K` 中每个有理点 `s` 满足 `|η(s)| ≥ ε`。证明按正文：一个方向由定理 29.5，
`|η|` 在 `K` 上取到最小值 `μ > 0`，取有理数 `ε ∈ (0, μ)`；另一个方向，零点附近有 `K` 中的有理点。 -/
theorem eta_ne_zero_on_rect_iff {a b c d : ℚ} (hab : a < b) (hcd : c < d) (ha : 0 < a) :
    (∀ s ∈ rect a b c d, eta s ≠ 0) ↔
      ∃ ε : ℚ, 0 < ε ∧ ∀ x y : ℚ, a ≤ x → x ≤ b → c ≤ y → y ≤ d → (ε : ℝ) ≤ ‖eta ⟨x, y⟩‖ := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hK : rect a b c d ⊆ {s : ℂ | 0 < s.re} := fun s hs => lt_of_lt_of_le ha' hs.1
  have hcont : ContinuousOn (fun s => ‖eta s‖) (rect a b c d) := (continuousOn_eta.mono hK).norm
  constructor
  · intro h
    obtain ⟨-, -, s₀, hs₀, hmin⟩ :=
      exists_min_rect (by exact_mod_cast hab.le) (by exact_mod_cast hcd.le) hcont
    have hμ : 0 < ‖eta s₀‖ := norm_pos_iff.2 (h s₀ hs₀)
    obtain ⟨ε, hε0, hεμ⟩ := exists_rat_btwn hμ
    refine ⟨ε, by exact_mod_cast hε0, fun x y hax hxb hcy hyd => ?_⟩
    exact hεμ.le.trans (hmin ⟨x, y⟩ ⟨show (a : ℝ) ≤ x by exact_mod_cast hax,
      show (x : ℝ) ≤ b by exact_mod_cast hxb, show (c : ℝ) ≤ y by exact_mod_cast hcy,
      show (y : ℝ) ≤ d by exact_mod_cast hyd⟩)
  · rintro ⟨ε, hε, hbound⟩ s₀ hs₀ hzero
    have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    obtain ⟨δ, hδ, hδf⟩ := Metric.continuousWithinAt_iff.1 (hcont s₀ hs₀) ε hε'
    obtain ⟨h1, h2, h3, h4⟩ := hs₀
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hcd' : (c : ℝ) < d := by exact_mod_cast hcd
    -- `K` 的边长为正，其中有离 `s₀` 不到 `δ` 的有理点 `x + yi`。
    obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show max (a : ℝ) (s₀.re - δ / 2) <
        min (b : ℝ) (s₀.re + δ / 2) from
      max_lt (lt_min hab' (by linarith)) (lt_min (by linarith) (by linarith)))
    obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show max (c : ℝ) (s₀.im - δ / 2) <
        min (d : ℝ) (s₀.im + δ / 2) from
      max_lt (lt_min hcd' (by linarith)) (lt_min (by linarith) (by linarith)))
    rw [max_lt_iff] at hx1 hy1
    rw [lt_min_iff] at hx2 hy2
    have hz : (⟨x, y⟩ : ℂ) ∈ rect a b c d :=
      ⟨hx1.1.le, hx2.1.le, hy1.1.le, hy2.1.le⟩
    have hdist : dist (⟨x, y⟩ : ℂ) s₀ < δ := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have hre : |((⟨x, y⟩ : ℂ) - s₀).re| < δ / 2 := by
        rw [Complex.sub_re, abs_lt]; constructor <;> simp <;> linarith
      have him : |((⟨x, y⟩ : ℂ) - s₀).im| < δ / 2 := by
        rw [Complex.sub_im, abs_lt]; constructor <;> simp <;> linarith
      linarith
    have hlt := hδf hz hdist
    rw [hzero, norm_zero, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    have hge := hbound x y (by exact_mod_cast hx1.1.le) (by exact_mod_cast hx2.1.le)
      (by exact_mod_cast hy1.1.le) (by exact_mod_cast hy2.1.le)
    linarith

/-- 定理 29.6 证明的第 1、2 步：黎曼猜想（定义 29.5）成立，当且仅当对 `𝒦` 的每个矩形 `K`，有正有理数 `ε`，
使 `K` 中每个有理点 `s` 满足 `|η(s)| ≥ ε`。证明按正文：由命题 29.1 第 2 条，黎曼猜想说 `η` 在带形中
实部不为 `1/2` 的点上没有零点；每个这样的点属于 `𝒦` 的某个矩形（第 1 步）；再用第 2 步。 -/
theorem riemannHypothesisStrip_iff_rat_rect :
    RiemannHypothesisStrip ↔ ∀ a b c d : ℚ, IsStripRect a b c d →
      ∃ ε : ℚ, 0 < ε ∧ ∀ x y : ℚ, a ≤ x → x ≤ b → c ≤ y → y ≤ d → (ε : ℝ) ≤ ‖eta ⟨x, y⟩‖ := by
  rw [riemannHypothesisStrip_iff_eta]
  constructor
  · rintro h a b c d ⟨hab, hcd, hpos⟩
    have ha : 0 < a := by rcases hpos with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    refine (eta_ne_zero_on_rect_iff hab hcd ha).1 fun s hs hz => ?_
    obtain ⟨hs1, hs2, -, -⟩ := hs
    have h0 : 0 < s.re := lt_of_lt_of_le (by exact_mod_cast ha) hs1
    rcases hpos with ⟨-, hb⟩ | ⟨ha2, hb⟩
    · have hb' : (b : ℝ) < 1 / 2 := by
        have := (Rat.cast_lt (K := ℝ)).2 hb; push_cast at this; linarith
      have := h s h0 (by linarith) hz
      linarith
    · have hb' : (b : ℝ) < 1 := by exact_mod_cast hb
      have ha2' : (1 / 2 : ℝ) < a := by
        have := (Rat.cast_lt (K := ℝ)).2 ha2; push_cast at this; linarith
      have := h s h0 (by linarith) hz
      linarith
  · intro h s h0 h1 hz
    by_contra hne
    -- 第 1 步：`s` 属于 `𝒦` 的某个矩形。
    obtain ⟨c, hc⟩ := exists_rat_lt s.im
    obtain ⟨d, hd⟩ := exists_rat_gt s.im
    have hcd : c < d := by exact_mod_cast hc.trans hd
    have key : ∀ a b : ℚ, (a : ℝ) < s.re → s.re < b → IsStripRect a b c d → False := by
      intro a b ha hb hK
      have ha0 : 0 < a := by rcases hK.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      exact (eta_ne_zero_on_rect_iff hK.1 hK.2.1 ha0).2 (h a b c d hK) s
        ⟨ha.le, hb.le, hc.le, hd.le⟩ hz
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn h0
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hlt
      refine key a b ha2 hb1 ⟨by exact_mod_cast ha2.trans hb1, hcd, Or.inl ⟨?_, ?_⟩⟩
      · exact_mod_cast ha1
      · exact (Rat.cast_lt (K := ℝ)).1 (by push_cast; linarith)
    · obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hgt
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn h1
      refine key a b ha2 hb1 ⟨by exact_mod_cast ha2.trans hb1, hcd, Or.inr ⟨?_, ?_⟩⟩
      · exact (Rat.cast_lt (K := ℝ)).1 (by push_cast; linarith)
      · exact_mod_cast hb2

end AC.Ch29
