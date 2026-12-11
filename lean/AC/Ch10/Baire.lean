import Mathlib.Topology.MetricSpace.CantorScheme
import Mathlib.Topology.Algebra.Group.Basic
import AC.Sec06.Topology
import AC.Ch10.Bernstein

/-!
# 两种集合都没有 Baire 性质（命题 10.3）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 贫集和 Baire 性质是第 0.6 节的 `AC.Sec06.IsMeagerSet` 和 `AC.Sec06.HasBaireProperty`，这里用于 `ℝ`；
  无处稠密是 Mathlib 的 `IsNowhereDense`（闭包的内部为空），与第 0.6 节相同。
* 非空开区间不是贫集，由第 0.6 节的 Baire 纲定理（定理 0.6.5，`AC.Sec06.baire_of_separable`）得到。
* Vitali 集的部分按正文的证明。正文用 `D` 中的平移盖住 `[0,1)`，这里用全体有理数的平移，
  `ℕ × ℚ` 由 Mathlib 的 `exists_surjective_nat` 排成一列。
* Bernstein 集的部分按正文的证明：对 0-1 串递归地取闭区间。正文取编号最小的区间，这里用
  `choose` 取定，这一步经过 Lean 的选择公理。区间套的公共点、它们组成的映射的连续性和单射性
  引用 Mathlib 的 `CantorScheme`（`CantorScheme.inducedMap` 等）。
-/

namespace AC.Ch10

open Set Metric Filter Topology
open AC.Sec06 (IsMeagerSet HasBaireProperty IsPerfectSet isMeagerSet_of_subset)
open scoped ENNReal

/-! ## 贫集与 Baire 性质 -/

/-- 命题 10.3 的证明所用：平移不改变无处稠密。 -/
theorem isNowhereDense_translate {A : Set ℝ} (hA : IsNowhereDense A) (x : ℝ) :
    IsNowhereDense ((· + x) '' A) := by
  have he : ((· + x) '' A) = Homeomorph.addRight x '' A := rfl
  rw [IsNowhereDense, he, ← Homeomorph.image_closure, ← Homeomorph.image_interior, hA, image_empty]

/-- 命题 10.3 的证明所用：贫集的平移是贫集。 -/
theorem isMeagerSet_translate {A : Set ℝ} (hA : IsMeagerSet A) (x : ℝ) :
    IsMeagerSet ((· + x) '' A) := by
  obtain ⟨N, hN, rfl⟩ := hA
  exact ⟨fun n => (· + x) '' N n, fun n => isNowhereDense_translate (hN n) x, image_iUnion⟩

/-- 命题 10.3 的证明所用：非空开区间不是贫集。由 Baire 纲定理（定理 0.6.5），
一列稠密开集 `ℝ \ cl N n` 的交稠密，与区间相交，交中的点不属于任何 `N n`。 -/
theorem not_isMeagerSet_Ioo {a b : ℝ} (hab : a < b) : ¬ IsMeagerSet (Ioo a b) := by
  rintro ⟨N, hN, hI⟩
  have hdense : Dense (⋂ n, (closure (N n))ᶜ) :=
    AC.Sec06.baire_of_separable (fun n => (closure (N n))ᶜ)
      (fun n => isClosed_closure.isOpen_compl)
      (fun n => interior_eq_empty_iff_dense_compl.1 (hN n))
  obtain ⟨y, hyI, hy⟩ := hdense.inter_open_nonempty (Ioo a b) isOpen_Ioo (nonempty_Ioo.2 hab)
  rw [hI] at hyI
  obtain ⟨n, hn⟩ := mem_iUnion.1 hyI
  exact mem_iInter.1 hy n (subset_closure hn)

/-! ## Vitali 集 -/

/-- 命题 10.3（Vitali 集）：Vitali 集没有 Baire 性质。 -/
theorem IsVitali.not_hasBaireProperty {V : Set ℝ} (hV : IsVitali V) : ¬ HasBaireProperty V := by
  rintro ⟨U, hUo, hM⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hxU⟩
  · -- `U = ∅`：`V` 是贫集，`[0,1)` 包含于 `N k + q` 之并，也是贫集。
    have hVM : IsMeagerSet V := hM.subset fun y hy => Or.inl ⟨hy, notMem_empty y⟩
    obtain ⟨N, hN, hVN⟩ := hVM
    obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ × ℚ)
    have hI : IsMeagerSet (Ioo (0 : ℝ) 1) := by
      refine isMeagerSet_of_subset (N := fun m => (· + ((g m).2 : ℝ)) '' N (g m).1)
        (fun m => isNowhereDense_translate (hN _) _) ?_
      intro y hy
      obtain ⟨q, -, v, hv, rfl⟩ := mem_iUnion₂.1 (hV.translates_cover.1 (Ioo_subset_Ico_self hy))
      rw [hVN] at hv
      obtain ⟨k, hk⟩ := mem_iUnion.1 hv
      obtain ⟨m, hm⟩ := hg (k, q)
      exact mem_iUnion.2 ⟨m, v, by rw [hm]; exact hk, by rw [hm]⟩
    exact not_isMeagerSet_Ioo one_pos hI
  · -- `U` 非空：取 `U` 中的开区间 `I`，`I \ V` 是贫集。
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo x hxU
    rw [Real.ball_eq_Ioo] at hball
    set I := Ioo (x - ε) (x + ε)
    have hIV : IsMeagerSet (I \ V) := hM.subset fun y hy => Or.inr ⟨hball hy.1, hy.2⟩
    -- 取有理数 `0 < q < ε`，`I' = I ∩ (I + q)` 是非空开区间。
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
    set I' := Ioo (x - ε + q) (x + ε)
    have hI'I : I' ⊆ I := Ioo_subset_Ioo (by linarith) le_rfl
    -- `I' \ V` 和 `I' \ (V + q) ⊆ (I \ V) + q` 都是贫集。
    have h1 : IsMeagerSet (I' \ V) := hIV.subset (sdiff_subset_sdiff_left hI'I)
    have h2 : IsMeagerSet (I' \ (· + (q : ℝ)) '' V) := by
      refine (isMeagerSet_translate hIV q).subset fun y hy => ?_
      rw [mem_translate]
      refine ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, fun hyV => hy.2 ?_⟩
      rw [mem_translate]
      exact hyV
    -- `V ∩ (V + q) = ∅`，所以 `I'` 包含于两者之并。
    have hdisj : Disjoint ((· + ((0 : ℚ) : ℝ)) '' V) ((· + (q : ℝ)) '' V) :=
      hV.translate_disjoint (by exact_mod_cast hq0.ne)
    have hV0 : ((· + ((0 : ℚ) : ℝ)) '' V) = V := by simp
    rw [hV0] at hdisj
    have hI' : IsMeagerSet I' := by
      refine (h1.union h2).subset fun y hy => ?_
      by_cases hyV : y ∈ V
      · exact Or.inr ⟨hy, Set.disjoint_left.1 hdisj hyV⟩
      · exact Or.inl ⟨hy, hyV⟩
    exact not_isMeagerSet_Ioo (by linarith) hI'

/-! ## Bernstein 集 -/

/-- 命题 10.3 的证明所用：在 `[a, b]` 的内部去掉闭集 `F` 的部分中取两个互不相交的闭区间，
长度不超过 `ε`。`F` 是内部为空的闭集，所以这部分是非空开集。 -/
theorem exists_split {a b : ℝ} (hab : a < b) {F : Set ℝ} (hF : IsClosed F)
    (hFi : interior F = ∅) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₀ b₀ a₁ b₁ : ℝ, a < a₀ ∧ a₀ < b₀ ∧ b₀ < a₁ ∧ a₁ < b₁ ∧ b₁ < b ∧
      b₀ - a₀ ≤ ε ∧ b₁ - a₁ ≤ ε ∧ Disjoint (Icc a₀ b₀) F ∧ Disjoint (Icc a₁ b₁) F := by
  -- 取 `x ∈ (a, b) \ F` 和它周围包含于 `(a, b) \ F` 的开区间。
  obtain ⟨x, hxI, hxF⟩ : ((Ioo a b) \ F).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    have := interior_mono h
    rw [interior_Ioo, hFi] at this
    exact (nonempty_Ioo.2 hab).ne_empty (subset_empty_iff.1 this)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.inter hF.isOpen_compl) x ⟨hxI, hxF⟩
  rw [Real.ball_eq_Ioo] at hball
  set r := min (δ / 2) ε with hr
  have hr0 : 0 < r := lt_min (by linarith) hε
  have hrδ : r ≤ δ / 2 := min_le_left _ _
  have hrε : r ≤ ε := min_le_right _ _
  have hin : ∀ y, x - r ≤ y → y ≤ x + r → y ∈ Ioo a b ∩ Fᶜ := fun y h1 h2 =>
    hball ⟨by linarith, by linarith⟩
  refine ⟨x - r, x - r / 2, x + r / 2, x + r, (hin _ le_rfl (by linarith)).1.1, by linarith,
    by linarith, by linarith, (hin _ (by linarith) le_rfl).1.2, by linarith, by linarith, ?_, ?_⟩
  · exact Set.disjoint_left.2 fun y hy => (hin y hy.1 (by linarith [hy.2])).2
  · exact Set.disjoint_left.2 fun y hy => (hin y (by linarith [hy.1]) hy.2).2

/-- 命题 10.3 的证明所用：设 `c < d`，`F n` 是一列内部为空的闭集，则有非空完全集 `Q`，
`Q ⊆ (c, d)` 并且 `Q` 与每个 `F n` 都不相交。对 0-1 串递归地取闭区间 `L s`。 -/
theorem exists_perfect_avoiding {c d : ℝ} (hcd : c < d) (F : ℕ → Set ℝ)
    (hF : ∀ n, IsClosed (F n)) (hFi : ∀ n, interior (F n) = ∅) :
    ∃ Q : Set ℝ, IsPerfectSet Q ∧ Q.Nonempty ∧ Q ⊆ Ioo c d ∧ ∀ n, Disjoint Q (F n) := by
  -- 一个闭区间 `[p.1, p.2]` 和长度为 `n` 的串：在它里面取两个子区间，避开 `F n`，长度不超过 `2^(-n-1)`。
  have hsplit : ∀ (p : {p : ℝ × ℝ // p.1 < p.2}) (n : ℕ), ∃ a₀ b₀ a₁ b₁ : ℝ,
      p.1.1 < a₀ ∧ a₀ < b₀ ∧ b₀ < a₁ ∧ a₁ < b₁ ∧ b₁ < p.1.2 ∧
      b₀ - a₀ ≤ (1 / 2) ^ (n + 1) ∧ b₁ - a₁ ≤ (1 / 2) ^ (n + 1) ∧
      Disjoint (Icc a₀ b₀) (F n) ∧ Disjoint (Icc a₁ b₁) (F n) :=
    fun p n => exists_split p.2 (hF n) (hFi n) (by positivity)
  choose a₀ b₀ a₁ b₁ h using hsplit
  -- 第一个区间：`(c, d)` 中长度不超过 `1` 的闭区间。
  set m := (c + d) / 2 with hm
  set r := min ((d - c) / 4) (1 / 2)
  have hr0 : 0 < r := lt_min (by linarith) (by norm_num)
  have hr1 : r ≤ (d - c) / 4 := min_le_left _ _
  have hr2 : r ≤ 1 / 2 := min_le_right _ _
  let p₀ : {p : ℝ × ℝ // p.1 < p.2} := ⟨(m - r, m + r), by simp only; linarith⟩
  -- `child p n i`：第 `n` 层的区间 `p` 的第 `i` 个子区间。
  let child : {p : ℝ × ℝ // p.1 < p.2} → ℕ → Bool → {p : ℝ × ℝ // p.1 < p.2} := fun p n i =>
    if i then ⟨(a₁ p n, b₁ p n), (h p n).2.2.2.1⟩ else ⟨(a₀ p n, b₀ p n), (h p n).2.1⟩
  let L : List Bool → {p : ℝ × ℝ // p.1 < p.2} := fun l =>
    List.rec (motive := fun _ => {p : ℝ × ℝ // p.1 < p.2}) p₀ (fun i l ih => child ih l.length i) l
  have hLnil : L [] = p₀ := rfl
  have hLcons : ∀ i l, L (i :: l) = child (L l) l.length i := fun _ _ => rfl
  let A : List Bool → Set ℝ := fun l => Icc (L l).1.1 (L l).1.2
  -- 子区间包含于父区间的内部，互不相交，避开 `F n`，长度不超过 `2^(-n-1)`。
  have hchild_sub : ∀ p n i, Icc (child p n i).1.1 (child p n i).1.2 ⊆ Ioo p.1.1 p.1.2 := by
    intro p n i
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := h p n
    cases i
    · show Icc (a₀ p n) (b₀ p n) ⊆ _
      exact Icc_subset_Ioo h1 (by linarith)
    · show Icc (a₁ p n) (b₁ p n) ⊆ _
      exact Icc_subset_Ioo (by linarith) h5
  have hchild_len : ∀ p n i, (child p n i).1.2 - (child p n i).1.1 ≤ (1 / 2) ^ (n + 1) := by
    intro p n i
    cases i
    · exact (h p n).2.2.2.2.2.1
    · exact (h p n).2.2.2.2.2.2.1
  have hchild_F : ∀ p n i, Disjoint (Icc (child p n i).1.1 (child p n i).1.2) (F n) := by
    intro p n i
    cases i
    · exact (h p n).2.2.2.2.2.2.2.1
    · exact (h p n).2.2.2.2.2.2.2.2
  have hlen : ∀ l, (L l).1.2 - (L l).1.1 ≤ (1 / 2) ^ l.length := by
    intro l
    cases l with
    | nil => simp only [hLnil, p₀, List.length_nil, pow_zero]; linarith
    | cons i l => rw [hLcons]; exact hchild_len _ _ _
  -- `A` 是 Mathlib 意义下的 Cantor 格式：闭包单调、直径趋于 `0`、子区间不相交、非空。
  have hanti : CantorScheme.ClosureAntitone A := by
    refine CantorScheme.Antitone.closureAntitone (fun l i => ?_) fun l => isClosed_Icc
    show Icc (L (i :: l)).1.1 (L (i :: l)).1.2 ⊆ Icc (L l).1.1 (L l).1.2
    rw [hLcons]
    exact (hchild_sub _ _ _).trans Ioo_subset_Icc_self
  have hdiam : CantorScheme.VanishingDiam A := by
    intro x
    have hle : ∀ n, Metric.ediam (A (PiNat.res x n)) ≤ ENNReal.ofReal ((1 / 2) ^ n) := by
      intro n
      simp only [A, Real.ediam_Icc]
      apply ENNReal.ofReal_le_ofReal
      have := hlen (PiNat.res x n)
      rwa [PiNat.res_length] at this
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le) hle
  have hdisj : CantorScheme.Disjoint A := by
    intro l i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · show Disjoint (Icc (L (false :: l)).1.1 _) (Icc (L (true :: l)).1.1 _)
      rw [hLcons, hLcons]
      show Disjoint (Icc (a₀ (L l) l.length) (b₀ (L l) l.length))
        (Icc (a₁ (L l) l.length) (b₁ (L l) l.length))
      exact Set.disjoint_left.2 fun y hy1 hy2 => by
        linarith [hy1.2, hy2.1, (h (L l) l.length).2.2.1]
    · show Disjoint (Icc (L (true :: l)).1.1 _) (Icc (L (false :: l)).1.1 _)
      rw [hLcons, hLcons]
      show Disjoint (Icc (a₁ (L l) l.length) (b₁ (L l) l.length))
        (Icc (a₀ (L l) l.length) (b₀ (L l) l.length))
      exact Set.disjoint_left.2 fun y hy1 hy2 => by
        linarith [hy1.1, hy2.2, (h (L l) l.length).2.2.1]
    · exact absurd rfl hij
  have hne : ∀ l, (A l).Nonempty := fun l => nonempty_Icc.2 (L l).2.le
  -- 区间套的唯一公共点给出 `f : {0,1}^ℕ → ℝ`。
  have hdom : ∀ x : ℕ → Bool, x ∈ (CantorScheme.inducedMap A).1 := fun x => by
    rw [hanti.map_of_vanishingDiam hdiam hne]
    exact mem_univ x
  let f : (ℕ → Bool) → ℝ := fun x => (CantorScheme.inducedMap A).2 ⟨x, hdom x⟩
  have hfmem : ∀ x n, f x ∈ A (PiNat.res x n) := fun x n => CantorScheme.map_mem ⟨x, hdom x⟩ n
  have hfcont : Continuous f := hdiam.map_continuous.comp (by fun_prop)
  have hfinj : Function.Injective f := fun x y hxy => by
    simpa only [← Subtype.val_inj] using hdisj.map_injective hxy
  refine ⟨range f, ⟨(isCompact_range hfcont).isClosed, ?_⟩, range_nonempty f, ?_, ?_⟩
  · -- 没有孤立点：把 `x` 的第 `n` 项改掉得到 `x'`，`f x' ≠ f x`，两者都在 `A (x ↾ n)` 中。
    rintro _ ⟨x, rfl⟩ ⟨U, hUo, hU⟩
    have hxU : f x ∈ U := (hU.symm ▸ mem_singleton (f x) : f x ∈ U ∩ range f).1
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo (f x) hxU
    obtain ⟨n, hn⟩ := hdiam.dist_lt ε hε x
    let x' := Function.update x n (!x n)
    have hres : PiNat.res x' n = PiNat.res x n :=
      PiNat.res_eq_res.2 fun k hk => Function.update_of_ne (ne_of_lt hk) _ _
    have hx'U : f x' ∈ U := hball (by
      rw [Metric.mem_ball]
      exact hn _ (hres ▸ hfmem x' n) _ (hfmem x n))
    have : f x' ∈ U ∩ range f := ⟨hx'U, x', rfl⟩
    rw [hU, mem_singleton_iff] at this
    have hxx := congrFun (hfinj this) n
    simp [x'] at hxx
  · -- `f x ∈ A [] ⊆ (c, d)`。
    rintro _ ⟨x, rfl⟩
    have := hfmem x 0
    simp only [PiNat.res_zero, A, hLnil, p₀] at this
    exact ⟨by linarith [this.1, hm], by linarith [this.2, hm]⟩
  · -- `f x ∈ A (x ↾ (n + 1))`，这个区间避开 `F n`。
    intro n
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩
    have := hfmem x (n + 1)
    simp only [A, PiNat.res_succ, hLcons, PiNat.res_length] at this
    exact Set.disjoint_left.1 (hchild_F _ _ _) this

/-- 命题 10.3（Bernstein 集）：Bernstein 集没有 Baire 性质。 -/
theorem IsBernstein.not_hasBaireProperty {B : Set ℝ} (hB : IsBernstein B) :
    ¬ HasBaireProperty B := by
  rintro ⟨U, hUo, N, hN, hM⟩
  -- 取开区间 `(c, d)` 和集合 `A`（`B` 或 `ℝ \ B`），使 `(c, d) \ A` 包含于 `N k` 之并。
  obtain ⟨c, d, A, hcd, hA, hcover⟩ : ∃ c d : ℝ, ∃ A : Set ℝ, c < d ∧ (A = B ∨ A = Bᶜ) ∧
      Ioo c d \ A ⊆ ⋃ k, N k := by
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hxU⟩
    · -- `U = ∅`：`B` 是贫集，取 `(0, 1)` 和 `A = ℝ \ B`。
      refine ⟨0, 1, Bᶜ, one_pos, Or.inr rfl, fun y hy => ?_⟩
      rw [← hM]
      exact Or.inl ⟨by simpa using hy.2, notMem_empty y⟩
    · -- `U` 非空：取 `U` 中的开区间，`A = B`。
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo x hxU
      rw [Real.ball_eq_Ioo] at hball
      refine ⟨x - ε, x + ε, B, by linarith, Or.inl rfl, fun y hy => ?_⟩
      rw [← hM]
      exact Or.inr ⟨hball hy.1, hy.2⟩
  -- 各个 `N k` 的闭包是内部为空的闭集；取避开它们的非空完全集 `Q ⊆ (c, d)`，则 `Q ⊆ A`。
  obtain ⟨Q, hQ, hQne, hQI, hQF⟩ := exists_perfect_avoiding hcd (fun k => closure (N k))
    (fun k => isClosed_closure) hN
  have hQA : Q ⊆ A := by
    intro y hy
    by_contra hyA
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcover ⟨hQI hy, hyA⟩)
    exact Set.disjoint_left.1 (hQF k) hy (subset_closure hk)
  rcases hA with rfl | rfl
  · obtain ⟨y, hyQ, hyB⟩ := (hB Q hQ hQne).2
    exact hyB (hQA hyQ)
  · obtain ⟨y, hyQ, hyB⟩ := (hB Q hQ hQne).1
    exact hQA hyQ hyB

end AC.Ch10
