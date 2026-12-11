import Mathlib.Analysis.Complex.Basic

/-!
# 第 29 章：闭区间和闭矩形上的最小值（29.3 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

定理 29.5 按正文的证明：闭矩形反复四等分，每一步按左下、右下、左上、右上的顺序留下第一个满足条件的一块，
矩形的序列由递归定理（Lean 的结构递归）确定；它们的左边界和下边界的上确界给出所求的点。
`bisection` 是两次对半分共用的部分。第 1 条按正文取 `c = d`。
-/

namespace AC.Ch29

open Set

/-- 定理 29.5 中的闭矩形 `K = {s : a ≤ Re s ≤ b, c ≤ Im s ≤ d}`。 -/
def rect (a b c d : ℝ) : Set ℂ := {s | a ≤ s.re ∧ s.re ≤ b ∧ c ≤ s.im ∧ s.im ≤ d}

/-- 定理 29.5 的证明：宽、高为 `2w`、`2h` 的闭矩形是它的四块之并。 -/
lemma rect_subset_pieces (x y w h : ℝ) :
    rect x (x + 2 * w) y (y + 2 * h) ⊆
      rect x (x + w) y (y + h) ∪ rect (x + w) (x + 2 * w) y (y + h) ∪
        rect x (x + w) (y + h) (y + 2 * h) ∪ rect (x + w) (x + 2 * w) (y + h) (y + 2 * h) := by
  rintro z ⟨h1, h2, h3, h4⟩
  simp only [rect, mem_union, mem_ofPred_eq]
  rcases le_total z.re (x + w) with hr | hr <;> rcases le_total z.im (y + h) with hi | hi
  · exact Or.inl (Or.inl (Or.inl ⟨h1, hr, h3, hi⟩))
  · exact Or.inl (Or.inr ⟨h1, hr, hi, h4⟩)
  · exact Or.inl (Or.inl (Or.inr ⟨hr, h2, h3, hi⟩))
  · exact Or.inr ⟨hr, h2, hi, h4⟩

/-- 定理 29.5 的证明中的 `g`：从左下角为 `p`、宽和高为 `2w`、`2h` 的闭矩形中，按左下、右下、左上的顺序
留下第一个满足 `P` 的一块，三块都不满足时留下右上一块；返回留下的一块的左下角。
矩形满足 `P` 时，四块中总有一块满足 `P`，所以最后一种情形就是第四块满足 `P`。 -/
noncomputable def nextCorner (P : Set ℂ → Prop) (w h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if P (rect p.1 (p.1 + w) p.2 (p.2 + h)) then p
    else if P (rect (p.1 + w) (p.1 + 2 * w) p.2 (p.2 + h)) then (p.1 + w, p.2)
    else if P (rect p.1 (p.1 + w) (p.2 + h) (p.2 + 2 * h)) then (p.1, p.2 + h)
    else (p.1 + w, p.2 + h)

/-- 定理 29.5 的证明：由递归定理得到的矩形 `K_n` 的左下角，`K_0 = K`，`K_{n+1} = g(K_n)`。
`K_n` 的宽和高是 `(b-a)/2^n` 和 `(d-c)/2^n`。 -/
noncomputable def corner (a b c d : ℝ) (P : Set ℂ → Prop) : ℕ → ℝ × ℝ
  | 0 => (a, c)
  | n + 1 => nextCorner P ((b - a) / 2 ^ (n + 1)) ((d - c) / 2 ^ (n + 1)) (corner a b c d P n)

/-- 定理 29.5 的证明中的矩形 `K_n`。 -/
noncomputable def box (a b c d : ℝ) (P : Set ℂ → Prop) (n : ℕ) : Set ℂ :=
  rect (corner a b c d P n).1 ((corner a b c d P n).1 + (b - a) / 2 ^ n)
    (corner a b c d P n).2 ((corner a b c d P n).2 + (d - c) / 2 ^ n)

/-- 定理 29.5 的证明：`K_n` 的边长是 `K_{n+1}` 的两倍。 -/
lemma half_pow (L : ℝ) (n : ℕ) : L / 2 ^ n = 2 * (L / 2 ^ (n + 1)) := by
  rw [pow_succ]; field_simp

/-- 定理 29.5 的证明：`K_{n+1}` 在 `K_n` 之中：左边界不减，右边界不增，上下同样。 -/
lemma corner_step (a b c d : ℝ) (P : Set ℂ → Prop) (hab : a ≤ b) (hcd : c ≤ d) (n : ℕ) :
    (corner a b c d P n).1 ≤ (corner a b c d P (n + 1)).1 ∧
      (corner a b c d P (n + 1)).1 + (b - a) / 2 ^ (n + 1) ≤
        (corner a b c d P n).1 + (b - a) / 2 ^ n ∧
      (corner a b c d P n).2 ≤ (corner a b c d P (n + 1)).2 ∧
      (corner a b c d P (n + 1)).2 + (d - c) / 2 ^ (n + 1) ≤
        (corner a b c d P n).2 + (d - c) / 2 ^ n := by
  have hw : 0 ≤ (b - a) / 2 ^ (n + 1) := div_nonneg (by linarith) (by positivity)
  have hh : 0 ≤ (d - c) / 2 ^ (n + 1) := div_nonneg (by linarith) (by positivity)
  rw [half_pow (b - a) n, half_pow (d - c) n]
  simp only [corner, nextCorner]
  split_ifs <;> (try dsimp only) <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- 定理 29.5 的证明：对每个 `n`，`P` 对 `K_n` 成立：`P` 对 `K_n` 成立时，它对四块之一成立。 -/
lemma box_P {a b c d : ℝ} {P : Set ℂ → Prop} (hmono : ∀ A B, A ⊆ B → P A → P B)
    (hunion : ∀ A B, P (A ∪ B) → P A ∨ P B) (hK : P (rect a b c d)) (n : ℕ) :
    P (box a b c d P n) := by
  induction n with
  | zero => simpa [box, corner] using hK
  | succ n ih =>
    set x := (corner a b c d P n).1
    set y := (corner a b c d P n).2
    set w := (b - a) / 2 ^ (n + 1)
    set h := (d - c) / 2 ^ (n + 1)
    have hbig : P (rect x (x + 2 * w) y (y + 2 * h)) := by
      have : box a b c d P n = rect x (x + 2 * w) y (y + 2 * h) := by
        simp only [box, x, y, w, h, ← half_pow]
      rwa [this] at ih
    have h4 := hmono _ _ (rect_subset_pieces x y w h) hbig
    simp only [box, corner, nextCorner]
    split_ifs with h1 h2 h3 <;> try dsimp only
    · exact h1
    · convert h2 using 2; ring
    · convert h3 using 2; ring
    · rcases hunion _ _ h4 with h4 | h4
      · rcases hunion _ _ h4 with h4 | h4
        · rcases hunion _ _ h4 with h4 | h4
          · exact absurd h4 h1
          · exact absurd h4 h2
        · exact absurd h4 h3
      · convert h4 using 2 <;> ring

/-- 定理 29.5 的证明中的对半分：设 `P` 对闭矩形 `K` 成立，`P` 对更大的集合保持，`P` 对两个集合之并成立时对其中一个成立。
则 `K` 中有一点 `s*`，它的每个邻域都包含 `K` 中某个使 `P` 成立的闭矩形。证明按正文：`s*` 的实部和虚部是
`K_n` 的左边界和下边界的上确界，`K_n` 的边长是 `K` 的边长除以 `2^n`。 -/
theorem bisection {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {P : Set ℂ → Prop}
    (hmono : ∀ A B, A ⊆ B → P A → P B) (hunion : ∀ A B, P (A ∪ B) → P A ∨ P B)
    (hK : P (rect a b c d)) :
    ∃ s ∈ rect a b c d, ∀ ε > 0, ∃ Q ⊆ rect a b c d, Q ⊆ Metric.ball s ε ∧ P Q := by
  set x : ℕ → ℝ := fun n => (corner a b c d P n).1
  set y : ℕ → ℝ := fun n => (corner a b c d P n).2
  set W : ℕ → ℝ := fun n => (b - a) / 2 ^ n
  set H : ℕ → ℝ := fun n => (d - c) / 2 ^ n
  have hW : ∀ n, 0 ≤ W n := fun n => div_nonneg (by linarith) (by positivity)
  have hH : ∀ n, 0 ≤ H n := fun n => div_nonneg (by linarith) (by positivity)
  -- 对 `m ≥ n`，`K_m` 在 `K_n` 之中。
  have nest : ∀ n m, n ≤ m → x n ≤ x m ∧ x m + W m ≤ x n + W n ∧ y n ≤ y m ∧
      y m + H m ≤ y n + H n := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    | succ m _ ih =>
      obtain ⟨s1, s2, s3, s4⟩ := corner_step a b c d P hab hcd m
      exact ⟨ih.1.trans s1, s2.trans ih.2.1, ih.2.2.1.trans s3, s4.trans ih.2.2.2⟩
  -- 每个 `x m` 不超过每个 `x n + W n`。
  have hxb : ∀ n m, x m ≤ x n + W n := by
    intro n m
    rcases le_total n m with h | h
    · linarith [(nest n m h).2.1, hW m]
    · linarith [(nest m n h).1, hW n]
  have hyb : ∀ n m, y m ≤ y n + H n := by
    intro n m
    rcases le_total n m with h | h
    · linarith [(nest n m h).2.2.2, hH m]
    · linarith [(nest m n h).2.2.1, hH n]
  have hxB : BddAbove (range x) := ⟨x 0 + W 0, by rintro _ ⟨m, rfl⟩; exact hxb 0 m⟩
  have hyB : BddAbove (range y) := ⟨y 0 + H 0, by rintro _ ⟨m, rfl⟩; exact hyb 0 m⟩
  set p := ⨆ n, x n
  set q := ⨆ n, y n
  have hp : ∀ n, x n ≤ p ∧ p ≤ x n + W n := fun n =>
    ⟨le_ciSup hxB n, ciSup_le fun m => hxb n m⟩
  have hq : ∀ n, y n ≤ q ∧ q ≤ y n + H n := fun n =>
    ⟨le_ciSup hyB n, ciSup_le fun m => hyb n m⟩
  have hx0 : x 0 = a := rfl
  have hy0 : y 0 = c := rfl
  have hW0 : W 0 = b - a := by simp [W]
  have hH0 : H 0 = d - c := by simp [H]
  -- `K_n` 在 `K` 之中。
  have hsubK : ∀ n, box a b c d P n ⊆ rect a b c d := by
    rintro n z ⟨h1, h2, h3, h4⟩
    have := nest 0 n (Nat.zero_le n)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : x 0 ≤ x n := this.1; simp only [x] at *; linarith
    · have : x n + W n ≤ x 0 + W 0 := this.2.1; simp only [x, W] at *; linarith
    · have : y 0 ≤ y n := this.2.2.1; simp only [y] at *; linarith
    · have : y n + H n ≤ y 0 + H 0 := this.2.2.2; simp only [y, H] at *; linarith
  refine ⟨⟨p, q⟩, ⟨?_, ?_, ?_, ?_⟩, fun ε hε => ?_⟩
  · simpa [hx0] using (hp 0).1
  · simpa [hx0, hW0] using (hp 0).2
  · simpa [hy0] using (hq 0).1
  · simpa [hy0, hH0] using (hq 0).2
  -- 取 `n`，使 `K_n` 的宽与高之和小于 `ε`。
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a + (d - c)) / ε)
  have hsmall : W n + H n < ε := by
    have h2n : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have hpos : (0 : ℝ) < 2 ^ n := by positivity
    have : W n + H n = (b - a + (d - c)) / 2 ^ n := by simp only [W, H]; ring
    rw [this, div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hε] at hn
    nlinarith
  refine ⟨box a b c d P n, hsubK n, ?_, box_P hmono hunion hK n⟩
  rintro z ⟨h1, h2, h3, h4⟩
  rw [Metric.mem_ball, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt (lt_of_le_of_lt ?_ hsmall)
  have hre : |z.re - p| ≤ W n := by
    rw [abs_le]; obtain ⟨hp1, hp2⟩ := hp n; simp only [x, W] at *; constructor <;> linarith
  have him : |z.im - q| ≤ H n := by
    rw [abs_le]; obtain ⟨hq1, hq2⟩ := hq n; simp only [y, H] at *; constructor <;> linarith
  simpa using add_le_add hre him

/-- 定理 29.5 的证明，有下界：设 `f` 在 `K` 上连续。假如 `f` 在 `K` 上没有下界，对半分得到 `s*`；
`s*` 附近 `f > f(s*) - 1`，而附近有 `K` 中 `f` 没有下界的矩形，矛盾。 -/
lemma bddBelow_rect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℂ → ℝ}
    (hf : ContinuousOn f (rect a b c d)) : BddBelow (f '' rect a b c d) := by
  by_contra hnb
  obtain ⟨s, hsK, hs⟩ := bisection hab hcd (P := fun A => ¬ BddBelow (f '' A))
    (fun A B hAB hA hB => hA (hB.mono (image_mono hAB)))
    (fun A B hAB => by
      by_contra h
      push Not at h
      exact hAB (by rw [image_union]; exact h.1.union h.2)) hnb
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousWithinAt_iff.1 (hf s hsK) 1 one_pos
  obtain ⟨Q, hQK, hQb, hQ⟩ := hs δ hδ
  refine hQ ⟨f s - 1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have := hδf (hQK hz) (hQb hz)
  rw [Real.dist_eq, abs_lt] at this
  linarith

/-- 定理 29.5 第 2 条：设 `a ≤ b`，`c ≤ d`，`f` 在闭矩形 `K` 上连续。则 `f` 在 `K` 上有界，并且有 `s* ∈ K`，
使每个 `s ∈ K` 满足 `f s* ≤ f s`。证明按正文：上界由下界把 `f` 换成 `-f` 得到；最小值点是对 `m = inf f`
对半分得到的 `s*`，条件是"`f` 在矩形上的下确界等于 `m`"，写成"矩形中有 `f` 的值任意接近 `m` 的点"。 -/
theorem exists_min_rect {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℂ → ℝ}
    (hf : ContinuousOn f (rect a b c d)) :
    BddBelow (f '' rect a b c d) ∧ BddAbove (f '' rect a b c d) ∧
      ∃ x ∈ rect a b c d, ∀ y ∈ rect a b c d, f x ≤ f y := by
  have hbb := bddBelow_rect hab hcd hf
  have hba : BddAbove (f '' rect a b c d) := by
    obtain ⟨M, hM⟩ := bddBelow_rect hab hcd hf.neg
    refine ⟨-M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have := hM ⟨z, hz, rfl⟩
    simp only [Pi.neg_apply] at this
    linarith
  refine ⟨hbb, hba, ?_⟩
  have hne : (rect a b c d).Nonempty := ⟨⟨a, c⟩, by simp [rect, hab, hcd]⟩
  set m := sInf (f '' rect a b c d)
  have hm : ∀ z ∈ rect a b c d, m ≤ f z := fun z hz => csInf_le hbb ⟨z, hz, rfl⟩
  -- 条件：矩形中有 `f` 的值任意接近 `m` 的点。
  obtain ⟨s, hsK, hs⟩ := bisection hab hcd (P := fun A => ∀ ε > 0, ∃ z ∈ A, f z < m + ε)
    (fun A B hAB hA ε hε => (hA ε hε).imp fun z hz => ⟨hAB hz.1, hz.2⟩)
    (fun A B hAB => by
      by_contra h
      push Not at h
      obtain ⟨⟨ε₁, hε₁, h₁⟩, ⟨ε₂, hε₂, h₂⟩⟩ := h
      obtain ⟨z, hz, hfz⟩ := hAB (min ε₁ ε₂) (lt_min hε₁ hε₂)
      rcases hz with hz | hz
      · linarith [h₁ z hz, min_le_left ε₁ ε₂]
      · linarith [h₂ z hz, min_le_right ε₁ ε₂])
    (fun ε hε => by
      obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := exists_lt_of_csInf_lt (hne.image f) (lt_add_of_pos_right m hε)
      exact ⟨z, hz, hz'⟩)
  refine ⟨s, hsK, fun y hy => ?_⟩
  -- 假如 `f(s*) > m`，`s*` 附近 `f > m + ε`，与附近的矩形中有 `f < m + ε` 的点矛盾。
  by_contra hlt
  push Not at hlt
  have hgt : m < f s := (hm y hy).trans_lt hlt
  set ε := (f s - m) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousWithinAt_iff.1 (hf s hsK) ε hε
  obtain ⟨Q, hQK, hQb, hQ⟩ := hs δ hδ
  obtain ⟨z, hz, hfz⟩ := hQ ε hε
  have := hδf (hQK hz) (hQb hz)
  rw [Real.dist_eq, abs_lt] at this
  simp only [ε] at *
  linarith

/-- 定理 29.5 第 1 条：设 `a ≤ b`，`f` 在 `[a, b]` 上连续。则 `f` 在 `[a, b]` 上有界，并且有 `x* ∈ [a, b]`，
使每个 `x ∈ [a, b]` 满足 `f x* ≤ f x`。按正文，这是第 2 条在 `c = d = 0` 时的情形：
把 `f` 看作闭矩形 `[a, b] × [0, 0]` 上的函数 `s ↦ f (Re s)`。 -/
theorem exists_min_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    BddBelow (f '' Icc a b) ∧ BddAbove (f '' Icc a b) ∧
      ∃ x ∈ Icc a b, ∀ y ∈ Icc a b, f x ≤ f y := by
  have hmaps : MapsTo Complex.re (rect a b 0 0) (Icc a b) := fun z hz => ⟨hz.1, hz.2.1⟩
  have hg : ContinuousOn (f ∘ Complex.re) (rect a b 0 0) :=
    hf.comp Complex.continuous_re.continuousOn hmaps
  have himage : (f ∘ Complex.re) '' rect a b 0 0 = f '' Icc a b := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z.re, hmaps hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, 0⟩, ⟨hx.1, hx.2, le_rfl, le_rfl⟩, rfl⟩
  obtain ⟨h1, h2, s, hs, hmin⟩ := exists_min_rect hab le_rfl hg
  rw [himage] at h1 h2
  exact ⟨h1, h2, s.re, hmaps hs, fun y hy => hmin ⟨y, 0⟩ ⟨hy.1, hy.2, le_rfl, le_rfl⟩⟩

end AC.Ch29
