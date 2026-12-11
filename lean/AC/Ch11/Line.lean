import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import AC.Ch11.Basic

/-!
# 直线上没有悖论分解（定理 11.6）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。直线的等距变换群是 `ℝ ≃ᵢ ℝ`，它按本章的局部实例
`isometryAction` 作用在 `ℝ` 上。

定理 11.6 按正文证明：直线的等距变换都形如 `x ↦ εx + t`；悖论分解给出两个单射
`f : E → A`、`f' : E → A'`，由它们复合出的 `2ʳ` 个点两两不同，而这些点都形如
`εx + Σ c_g t_g`，至多有 `2(2r + 1)ˢ` 个。
-/

namespace AC.Ch11

open Set Pointwise Function

/-- 定理 11.6：`ℝ` 的任何非空子集都没有 `Isom(ℝ)`-悖论分解。 -/
def NoParadoxOnLine : Prop :=
  ∀ E : Set ℝ, E.Nonempty → ¬ HasParadoxicalDecomp (ℝ ≃ᵢ ℝ) E

/-- 定理 11.6 的证明：直线的等距变换都形如 `x ↦ εx + t`，`ε = ±1`。 -/
theorem isometry_real_eq (f : ℝ ≃ᵢ ℝ) :
    ∃ (e : ℤ) (t : ℝ), (e = 1 ∨ e = -1) ∧ ∀ x, f x = e * x + t := by
  set t := f 0 with ht
  set ε := f 1 - t with hε
  have h0 : ∀ x, (f x - t) ^ 2 = x ^ 2 := fun x => by
    have h := f.dist_eq x 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at h
    rw [← sq_abs, h, sq_abs]
  have h1 : ∀ x, (f x - f 1) ^ 2 = (x - 1) ^ 2 := fun x => by
    have h := f.dist_eq x 1
    rw [Real.dist_eq, Real.dist_eq] at h
    rw [← sq_abs, h, sq_abs]
  have hε2 : ε ^ 2 = 1 := by simpa using h0 1
  have hεpm : ε = 1 ∨ ε = -1 := by
    have : (ε - 1) * (ε + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  -- `g(x) = f(x) - f(0)` 满足 `g(x) = g(1) x`。
  have hlin : ∀ x, f x - t = ε * x := by
    intro x
    have hx := h1 x
    have hx0 := h0 x
    have hsplit : f x - f 1 = (f x - t) - ε := by rw [hε]; ring
    rw [hsplit] at hx
    have hεg : ε * (f x - t) = x := by nlinarith
    calc f x - t = ε ^ 2 * (f x - t) := by rw [hε2, one_mul]
      _ = ε * (ε * (f x - t)) := by ring
      _ = ε * x := by rw [hεg]
  rcases hεpm with h | h
  · exact ⟨1, t, Or.inl rfl, fun x => by have := hlin x; rw [h] at this; push_cast; linarith⟩
  · exact ⟨-1, t, Or.inr rfl, fun x => by have := hlin x; rw [h] at this; push_cast; linarith⟩

/-- 定理 11.6 的证明：`2(2r + 1)ⁿ < 2ʳ` 对某个 `r` 成立。 -/
theorem exists_poly_lt_two_pow (n : ℕ) : ∃ r : ℕ, 2 * (2 * r + 1) ^ n < 2 ^ r := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt n (one_lt_two : (1 : ℝ) < 2)
  have hpos : (0 : ℝ) < 1 / (2 * 3 ^ n) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hpos))
  refine ⟨max N 1, ?_⟩
  set r := max N 1 with hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast le_max_right N 1
  have h1 : (r : ℝ) ^ n / 2 ^ r < 1 / (2 * 3 ^ n) := hN r (le_max_left _ _)
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at h1
  have h2 : ((2 * r + 1 : ℕ) : ℝ) ^ n ≤ (3 * r) ^ n := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  have h3 : ((2 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ) ^ n < ((2 ^ r : ℕ) : ℝ) := by
    rw [mul_pow] at h2
    push_cast at h2 ⊢
    nlinarith
  exact_mod_cast h3

/-- 定理 11.6 的证明：`A ∼ E` 给出 `E` 上的单射 `f`，把 `E` 映进 `A`，在每一点由某个群元素给出。 -/
theorem exists_piecewise_inj {A E : Set ℝ} (h : Equidecomposable (ℝ ≃ᵢ ℝ) A E) :
    ∃ (k : ℕ) (s : Fin k → ℝ ≃ᵢ ℝ) (f : ℝ → ℝ), (∀ y ∈ E, f y ∈ A) ∧ InjOn f E ∧
      ∀ y ∈ E, ∃ i, f y = s i y := by
  classical
  obtain ⟨k, P, g, h1, h2, h3, h4⟩ := h
  -- `y ∈ E` 属于某个 `g i • P i`，`f y = (g i)⁻¹ y ∈ P i`。
  let f : ℝ → ℝ := fun y => if hy : ∃ i, y ∈ g i • P i then (g hy.choose)⁻¹ y else y
  have hmem : ∀ y ∈ E, ∃ i, y ∈ g i • P i := fun y hy => mem_iUnion.1 (h4.symm ▸ hy)
  have hf : ∀ y (hy : ∃ i, y ∈ g i • P i), f y = (g hy.choose)⁻¹ y ∧ f y ∈ P hy.choose := by
    intro y hy
    have hfy : f y = (g hy.choose)⁻¹ y := dite_eq_left hy
    refine ⟨hfy, ?_⟩
    rw [hfy]
    exact mem_smul_set_iff_inv_smul_mem.1 hy.choose_spec
  refine ⟨k, fun i => (g i)⁻¹, f, fun y hy => ?_, fun y hy y' hy' hyy' => ?_, fun y hy => ?_⟩
  · exact h2 ▸ mem_iUnion.2 ⟨_, (hf y (hmem y hy)).2⟩
  · obtain ⟨hfy, hfyP⟩ := hf y (hmem y hy)
    obtain ⟨hfy', hfyP'⟩ := hf y' (hmem y' hy')
    -- `f y = f y'` 落在 `P i ∩ P j` 中，所以 `i = j`，再用 `g i` 作用回去。
    have hij : (hmem y hy).choose = (hmem y' hy').choose := by
      by_contra hne
      exact Set.disjoint_left.1 (h1 hne) hfyP (hyy' ▸ hfyP')
    have e1 : y = g (hmem y hy).choose (f y) := by
      rw [hfy]
      exact ((g _).apply_symm_apply y).symm
    have e2 : y' = g (hmem y' hy').choose (f y') := by
      rw [hfy']
      exact ((g _).apply_symm_apply y').symm
    rw [e1, e2, hyy', hij]
  · exact ⟨_, (hf y (hmem y hy)).1⟩

/-- 定理 11.6（直线上没有悖论分解）：`ℝ` 的任何非空子集都没有 `Isom(ℝ)`-悖论分解。 -/
theorem noParadoxOnLine : NoParadoxOnLine := by
  classical
  rintro E ⟨x₀, hx₀⟩ ⟨A, A', -, hAE, hA'E, hdisj, hA, hA'⟩
  obtain ⟨k, s, f, hfA, hfinj, hfs⟩ := exists_piecewise_inj hA
  obtain ⟨k', s', f', hf'A, hf'inj, hf's⟩ := exists_piecewise_inj hA'
  -- 两组块所用的全部群元素，`S u (y) = e u * y + t u`。
  let S : Fin k ⊕ Fin k' → ℝ ≃ᵢ ℝ := Sum.elim s s'
  choose e t he hS using fun u => isometry_real_eq (S u)
  -- `pt [b₁, …, b_r] = h_{b₁} ∘ ⋯ ∘ h_{b_r} (x₀)`，`h_false = f`，`h_true = f'`。
  let F : Bool → ℝ → ℝ := fun b => if b then f' else f
  let pt : List Bool → ℝ := fun bs => bs.foldr F x₀
  have hpt_cons : ∀ b bs, pt (b :: bs) = F b (pt bs) := fun _ _ => rfl
  have hFE : ∀ b, ∀ y ∈ E, F b y ∈ E := by
    rintro (_ | _) y hy
    · exact hAE (hfA y hy)
    · exact hA'E (hf'A y hy)
  have hptE : ∀ bs, pt bs ∈ E := by
    intro bs
    induction bs with
    | nil => exact hx₀
    | cons b bs ih => exact hFE b _ ih
  -- 两个不同的序列给出不同的点。
  have hptinj : ∀ bs bs' : List Bool, bs.length = bs'.length → pt bs = pt bs' → bs = bs' := by
    intro bs
    induction bs with
    | nil =>
      intro bs' hlen _
      exact (List.length_eq_zero_iff.1 hlen.symm).symm
    | cons b bs ih =>
      intro bs' hlen heq
      obtain ⟨b', bs'', rfl⟩ := List.exists_cons_of_length_eq_add_one hlen.symm
      rw [hpt_cons, hpt_cons] at heq
      have hlen' : bs.length = bs''.length := by simpa using hlen
      cases b <;> cases b'
      · exact congrArg _ (ih bs'' hlen' (hfinj (hptE _) (hptE _) heq))
      · have h' : f (pt bs) = f' (pt bs'') := heq
        exact absurd (hf'A _ (hptE bs''))
          (Set.disjoint_left.1 hdisj (h' ▸ hfA _ (hptE bs)))
      · have h' : f' (pt bs) = f (pt bs'') := heq
        exact absurd (hf'A _ (hptE bs))
          (Set.disjoint_left.1 hdisj (h' ▸ hfA _ (hptE bs'')))
      · exact congrArg _ (ih bs'' hlen' (hf'inj (hptE _) (hptE _) heq))
  -- 每个点都形如 `εx₀ + Σ c_u t_u`，`|c_u|` 不超过序列的长度。
  have hptform : ∀ bs : List Bool, ∃ (ε : ℤ) (c : Fin k ⊕ Fin k' → ℤ), (ε = 1 ∨ ε = -1) ∧
      (∀ u, |c u| ≤ bs.length) ∧ pt bs = ε * x₀ + ∑ u, (c u : ℝ) * t u := by
    intro bs
    induction bs with
    | nil => exact ⟨1, 0, Or.inl rfl, fun u => by simp, by simp [pt]⟩
    | cons b bs ih =>
      obtain ⟨ε, c, hε, hc, hpt⟩ := ih
      -- `F b` 在 `pt bs` 处由某个 `S u` 给出。
      obtain ⟨u, hu⟩ : ∃ u, F b (pt bs) = S u (pt bs) := by
        cases b
        · obtain ⟨i, hi⟩ := hfs _ (hptE bs)
          exact ⟨Sum.inl i, hi⟩
        · obtain ⟨i, hi⟩ := hf's _ (hptE bs)
          exact ⟨Sum.inr i, hi⟩
      refine ⟨e u * ε, fun v => e u * c v + if v = u then 1 else 0, ?_, fun v => ?_, ?_⟩
      · rcases he u with h | h <;> rcases hε with h' | h' <;> simp [h, h']
      · have hv := abs_le.1 (hc v)
        rw [List.length_cons, abs_le]
        push_cast
        rcases he u with h | h <;> rw [h] <;> split_ifs <;> constructor <;> linarith [hv.1, hv.2]
      · rw [hpt_cons, hu, hS u, hpt]
        push_cast
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]
        ring
  -- 计数：`2ʳ ≤ 2(2r + 1)ˢ`，与 `r` 的取法矛盾。
  obtain ⟨r, hr⟩ := exists_poly_lt_two_pow (Fintype.card (Fin k ⊕ Fin k'))
  let D : Finset (ℤ × (Fin k ⊕ Fin k' → ℤ)) :=
    ({1, -1} : Finset ℤ) ×ˢ Fintype.piFinset fun _ => Finset.Icc (-(r : ℤ)) r
  let T : Finset ℝ := D.image fun p => (p.1 : ℝ) * x₀ + ∑ u, (p.2 u : ℝ) * t u
  have hcardT : T.card ≤ 2 * (2 * r + 1) ^ Fintype.card (Fin k ⊕ Fin k') := by
    refine (Finset.card_image_le).trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_pair (by decide), Fintype.card_piFinset,
      Finset.prod_const, Finset.card_univ, Int.card_Icc]
    congr 2
    omega
  have hmaps : Set.MapsTo (fun v : Fin r → Bool => pt (List.ofFn v))
      ((Finset.univ : Finset (Fin r → Bool)) : Set (Fin r → Bool)) (T : Set ℝ) := by
    intro v _
    obtain ⟨ε, c, hε, hc, hpt⟩ := hptform (List.ofFn v)
    simp only [List.length_ofFn] at hc
    refine Finset.mem_image.2 ⟨(ε, c), Finset.mem_product.2 ⟨?_, ?_⟩, hpt.symm⟩
    · rcases hε with h | h <;> simp [h]
    · exact Fintype.mem_piFinset.2 fun u => Finset.mem_Icc.2 (abs_le.1 (hc u))
  have hinj : Set.InjOn (fun v : Fin r → Bool => pt (List.ofFn v))
      ((Finset.univ : Finset (Fin r → Bool)) : Set (Fin r → Bool)) := by
    intro v _ v' _ hvv'
    exact List.ofFn_injective (hptinj _ _ (by simp) hvv')
  have hcount := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcount
  omega

end AC.Ch11
