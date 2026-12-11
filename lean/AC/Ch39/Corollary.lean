import AC.Ch08.Additive
import AC.Ch22.Dual
import AC.Ch39.Pathology
import AC.Ch39.Ultrafilter
import AC.Ch39.Transfer

/-!
# 第二种取舍失去的一般定理（推论 39.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

推论 39.1 的假设"每个实数集都有 Baire 性质"写成 `∀ A : Set ℝ, HasBaireProperty A`，`HasBaireProperty`
是第 0.6 节的定义。各条照正文的证明：
* 第 1 条由定理 39.1 第 1、2 条取逆否命题。"有向量空间没有基"等三个结论写成相应一般定理的否定，
  其中两个以第 6 章只有陈述的反方向为假设，与定理 39.1 第 2 条相同。
* 第 2 条前半由习题 10.4 的 Lean 写法（`AC.Ch10.Exercises.exists_vitali_of_wellOrder`）和命题 10.3。
  后半由定理 8.5 和"可加函数都连续"：第 22 章 22.5 节只引用了这个结论（Karagila 的讲义 Corollary 29），
  这里证明它，`eq_mul_of_baire`；可数选择公理由依赖选择公理得到，用在"可数多个贫集的并是贫集"。
* 第 3 条由命题 38.3（`AC.Ch38.not_hasBaireProperty_ultrafilter`，定理 39.1 第 3 条的证明所用）和
  `AC.Ch39.Transfer` 中从实数集到 `{0,1}^ℕ` 的转移（`cantorBaire_of_baire`）。转移的论证不作选取，
  不以依赖选择公理为假设，所以第 3 条的陈述没有这个假设；Lean 不检查这一点。
* 第 4 条由转移和第 22 章推论 22.1 第 2、3 条（`AC.Ch22.not_exists_banachLimit_of_cantorBaire`、
  `AC.Ch22.not_hahnBanach_of_cantorBaire`），可数选择公理由依赖选择公理得到（定理 7.4）。
-/

namespace AC.Ch39

open Set Filter Topology
open scoped BoundedContinuousFunction
open AC.Sec06 (IsMeagerSet HasBaireProperty isMeagerSet_iUnion_of_countableChoice)

/-! ## 第 1 条 -/

/-- 推论 39.1 第 1 条：设每个实数集都有 Baire 性质，则选择公理不成立（定理 39.1 第 1 条的逆否命题）。 -/
theorem not_ac_of_baire (hBP : ∀ A : Set ℝ, HasBaireProperty A) : ¬ AxiomOfChoice.{0} :=
  fun hAC => (pathologicalReals_of_ac hAC).2.elim fun B hB => hB (hBP B)

/-- 推论 39.1 第 1 条：设每个实数集都有 Baire 性质，定理 6.8 的反方向成立，则有向量空间没有基。 -/
theorem not_basis_of_baire (hB : Ch06.BasisImpliesChoice.{0})
    (hBP : ∀ A : Set ℝ, HasBaireProperty A) :
    ¬ ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V],
      ∃ s : Set V, LinearIndepOn K id s ∧ Submodule.span K s = ⊤ :=
  fun h => (pathologicalReals_of_basis hB h).2.elim fun B hB' => hB' (hBP B)

/-- 推论 39.1 第 1 条：设每个实数集都有 Baire 性质，定理 6.9 的反方向成立，则有含单位元、`1 ≠ 0` 的
交换环没有极大理想。 -/
theorem not_maximalIdeal_of_baire (hM : Ch06.MaximalIdealImpliesChoice.{0})
    (hBP : ∀ A : Set ℝ, HasBaireProperty A) :
    ¬ ∀ (R : Type) [CommRing R] [Nontrivial R], ∃ M : Ideal R, M.IsMaximal :=
  fun h => (pathologicalReals_of_maximalIdeal hM h).2.elim fun B hB => hB (hBP B)

/-- 推论 39.1 第 1 条：设每个实数集都有 Baire 性质，则有一族紧空间的乘积不是紧空间。 -/
theorem not_tychonoff_of_baire (hBP : ∀ A : Set ℝ, HasBaireProperty A) :
    ¬ TychonoffTheorem.{0} :=
  fun h => (pathologicalReals_of_tychonoff h).2.elim fun B hB => hB (hBP B)

/-! ## 第 2 条 -/

/-- 推论 39.1 第 2 条：设每个实数集都有 Baire 性质，则 `ℝ` 不能良序化。否则由习题 10.4（Lean 写法在
第 10 章的习题 10.10 中）有 Vitali 集，由命题 10.3 它没有 Baire 性质。 -/
theorem not_realsWellOrderable_of_baire (hBP : ∀ A : Set ℝ, HasBaireProperty A) :
    ¬ Ch07.RealsWellOrderable := by
  rintro ⟨r, hr⟩
  obtain ⟨V, hV⟩ := Ch10.Exercises.exists_vitali_of_wellOrder r
  exact hV.not_hasBaireProperty (hBP V)

/-- 推论 39.1 第 2 条的证明所用（第 22 章 22.5 节）：设可数选择公理成立，每个实数集都有 Baire 性质，
则每个可加函数都形如 `f(x) = f(1) x`。`A n = f⁻¹(-n, n)` 的并是 `ℝ`，其中有一个不是贫集；它有 Baire
性质，在某个区间 `(x₀ - ε, x₀ + ε)` 中只差一个贫集 `M`。`|t| < ε` 时，`M` 与 `M + t` 之并是贫集，
盖不住一个非空开区间，所以有 `a` 使 `a` 和 `a - t` 都属于 `A n`，`|f(t)| = |f(a) - f(a - t)| < 2n`。
于是 `f` 在 `(-ε, ε)` 上有上界，由命题 8.4 得到结论。 -/
theorem eq_mul_of_baire (hCC : CountableChoice.{0}) (hBP : ∀ A : Set ℝ, HasBaireProperty A)
    {f : ℝ → ℝ} (hf : Ch08.IsAdditive f) : ∀ x, f x = f 1 * x := by
  let A : ℕ → Set ℝ := fun n => f ⁻¹' Ioo (-(n : ℝ)) n
  have hcov : ⋃ n, A n = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |f x|
    exact ⟨n, abs_lt.1 hn⟩
  -- 可数选择公理用在这一步：可数多个贫集的并是贫集，而 `(0,1)` 不是贫集。
  obtain ⟨n, hn⟩ : ∃ n, ¬ IsMeagerSet (A n) := by
    by_contra h
    push Not at h
    have hU := isMeagerSet_iUnion_of_countableChoice hCC A h
    rw [hcov] at hU
    exact Ch10.not_isMeagerSet_Ioo zero_lt_one (hU.subset (subset_univ _))
  obtain ⟨U, hU, hM⟩ := hBP (A n)
  have hM' : IsMeagerSet ((A n \ U) ∪ (U \ A n)) := hM
  obtain ⟨x₀, hx₀⟩ : U.Nonempty := by
    rcases U.eq_empty_or_nonempty with rfl | h
    · exact absurd (hM'.subset fun x hx => Or.inl ⟨hx, notMem_empty x⟩) hn
    · exact h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hmem : ∀ y, x₀ - ε < y → y < x₀ + ε → y ∈ U := fun y h1 h2 =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hbound : ∀ t ∈ Ioo (-ε) ε, f t < 2 * n := by
    intro t ht
    have hlohi : x₀ - ε + max t 0 < x₀ + ε + min t 0 := by
      rcases le_total t 0 with h | h
      · rw [max_eq_right h, min_eq_left h]
        linarith [ht.1]
      · rw [max_eq_left h, min_eq_right h]
        linarith [ht.2]
    have hMt : IsMeagerSet (((A n \ U) ∪ (U \ A n)) ∪ (· + t) '' ((A n \ U) ∪ (U \ A n))) :=
      hM'.union (Ch10.isMeagerSet_translate hM' t)
    obtain ⟨a, haJ, haM⟩ : ∃ a ∈ Ioo (x₀ - ε + max t 0) (x₀ + ε + min t 0),
        a ∉ ((A n \ U) ∪ (U \ A n)) ∪ (· + t) '' ((A n \ U) ∪ (U \ A n)) := by
      by_contra h
      push Not at h
      exact Ch10.not_isMeagerSet_Ioo hlohi (hMt.subset h)
    have h1 := le_max_left t 0
    have h2 := le_max_right t 0
    have h3 := min_le_left t 0
    have h4 := min_le_right t 0
    have haU : a ∈ U := hmem a (by linarith [haJ.1]) (by linarith [haJ.2])
    have hatU : a - t ∈ U := hmem (a - t) (by linarith [haJ.1]) (by linarith [haJ.2])
    have haA : a ∈ A n := by
      by_contra h
      exact haM (Or.inl (Or.inr ⟨haU, h⟩))
    have hatA : a - t ∈ A n := by
      by_contra h
      exact haM (Or.inr ⟨a - t, Or.inr ⟨hatU, h⟩, sub_add_cancel a t⟩)
    have hft : f a = f (a - t) + f t := by
      rw [← hf (a - t) t, sub_add_cancel]
    simp only [A, mem_preimage, mem_Ioo] at haA hatA
    linarith [haA.2, hatA.1]
  exact hf.eq_mul_of_bddAbove (neg_lt_self hε)
    ⟨2 * n, by rintro _ ⟨t, ht, rfl⟩; exact (hbound t ht).le⟩

/-- 推论 39.1 第 2 条：设依赖选择公理成立，每个实数集都有 Baire 性质，则 `ℝ` 作为 `ℚ` 上的向量空间
没有基。否则由定理 8.5 有处处不连续的可加函数，而可加函数都形如 `f(x) = f(1) x`。 -/
theorem not_hamelBasis_of_baire (hDC : DependentChoice.{0})
    (hBP : ∀ A : Set ℝ, HasBaireProperty A) : ¬ ∃ B : Set ℝ, Ch08.IsHamelBasis B := by
  rintro ⟨B, hB⟩
  obtain ⟨f, hf, hdisc⟩ := Ch08.exists_discontinuous_of_hamelBasis hB
  have hlin := eq_mul_of_baire (Ch07.countableChoice_of_dependentChoice hDC) hBP hf
  have hfeq : f = fun x => f 1 * x := funext hlin
  apply hdisc 0
  rw [hfeq]
  exact (continuous_const.mul continuous_id).continuousAt

/-! ## 第 3 条 -/

/-- 推论 39.1 第 3 条：设每个实数集都有 Baire 性质，则 `ℕ` 上没有非主超滤子。由转移，`{0,1}^ℕ` 的每个
子集都有 Baire 性质，而由命题 38.3（定理 39.1 第 3 条的证明所用），非主超滤子是没有 Baire 性质的子集。 -/
theorem not_exists_nonprincipal_of_baire (hBP : ∀ A : Set ℝ, HasBaireProperty A) :
    ¬ ∃ 𝓤 : Ultrafilter ℕ, ¬ Ch12.IsPrincipal 𝓤 := by
  rintro ⟨𝓤, h𝓤⟩
  exact Ch38.not_hasBaireProperty_ultrafilter 𝓤 h𝓤 (cantorBaire_of_baire hBP _)

/-- 推论 39.1 第 3 条：设每个实数集都有 Baire 性质，则超滤子引理不成立（定理 12.2）。 -/
theorem not_ultrafilterLemma_of_baire (hBP : ∀ A : Set ℝ, HasBaireProperty A) :
    ¬ UltrafilterLemma.{0} :=
  fun hUL => not_exists_nonprincipal_of_baire hBP (Ch12.exists_nonprincipal_nat hUL)

/-! ## 第 4 条 -/

/-- 推论 39.1 第 4 条：设依赖选择公理成立，每个实数集都有 Baire 性质，则 Hahn–Banach 定理不成立。 -/
theorem not_hahnBanach_of_baire (hDC : DependentChoice.{0})
    (hBP : ∀ A : Set ℝ, HasBaireProperty A) : ¬ Ch07.HahnBanach.{0} :=
  Ch22.not_hahnBanach_of_cantorBaire (Ch07.countableChoice_of_dependentChoice hDC)
    (cantorBaire_of_baire hBP)

/-- 推论 39.1 第 4 条：设依赖选择公理成立，每个实数集都有 Baire 性质，则 `ℓ^∞` 上没有 Banach 极限。 -/
theorem not_exists_banachLimit_of_baire (hDC : DependentChoice.{0})
    (hBP : ∀ A : Set ℝ, HasBaireProperty A) :
    ¬ ∃ L : (ℕ →ᵇ ℝ) →ₗ[ℝ] ℝ, Ch09.IsBanachLimit L :=
  Ch22.not_exists_banachLimit_of_cantorBaire (Ch07.countableChoice_of_dependentChoice hDC)
    (cantorBaire_of_baire hBP)

end AC.Ch39
