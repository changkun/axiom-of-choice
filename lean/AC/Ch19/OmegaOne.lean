import AC.Ch19.Cofinality
import AC.Ch20.Relations
import AC.Ch07.Countable
import AC.Ch07.Finite

/-!
# ω₁ 奇异的条件（定理 19.1、19.2，推论 19.1，命题 19.3 第 1、2 条）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* `ω₁` 与第 20 章一样是 `ℕ` 的 Hartogs 数 `AC.Ch20.omega1`，作为集合是 `Set.Iio omega1`；
  "`α < ω₁` 当且仅当 `α` 能单射进 `ℕ`"是第 20 章的 `AC.Ch20.lt_omega1_iff`，`ω₁` 不可数是
  `AC.Ch20.omega1_not_embedding_nat`。正则、奇异和共尾度是本章 `AC.Ch19.Cofinality` 的定义。
* "有一列可数集 `(A_n)`，它们的并集是 `X`"与第 20、41 章写法相同：
  `∃ A : ℕ → Set X, (∀ n, IsCountable (A n)) ∧ ⋃ n, A n = Set.univ`。
* 定理 19.1：照正文。`ω₁` 是极限序数一步，正文用定理 5.15 的 `δ + 1 ≈ δ`，这里直接把可数集
  `δ` 加上一点 `δ` 仍单射进 `ℕ`（`add_one_lt_omega1`）。(3) 推出 (2) 中的 `δ_n` 是 `A_n` 的上确界 `sSup`，
  它的存在用 `ω₁` 作上界。
* 定理 19.2：第一段照正文由定理 7.2（`AC.Ch07.iUnion_isCountable`）得到。`Set.Iio omega1` 在高一层的类型中，
  可数选择公理用于与它序同构、同在最低一层的 `omega1.ToType`（Mathlib 的 `Ordinal.ToType.mk`）。
  第二段 `isRegular_omega1_of_countableChoiceReal` 只用 `AC_ω(ℝ)`：`W_n` 是第 20 章的 `wBlock`，即 `ℕ` 的
  子集上序型为 `β_n` 的良序关系，所以不必像正文那样去掉有限序数。
* 推论 19.1：照正文，`τ` 是第 20 章的 `AC.Ch20.tau`。
* 命题 19.3 第 1、2 条：照正文。
-/

namespace AC.Ch19

open Ordinal Order Set AC.Ch20

/-! ## ω₁ 是极限序数 -/

/-- 定理 19.1 的证明：`δ < ω₁` 推出 `δ + 1 < ω₁`。`δ` 能单射进 `ℕ`，把 `δ` 送到 `0`、其余元素 `x` 送到
`e(x) + 1`，就得到从 `δ + 1` 到 `ℕ` 的单射。 -/
theorem add_one_lt_omega1 {δ : Ordinal.{0}} (h : δ < omega1) : δ + 1 < omega1 := by
  classical
  obtain ⟨e⟩ := (lt_omega1_iff δ).1 h
  refine (lt_omega1_iff _).2 ⟨⟨fun x => if hx : x.1 < δ then e ⟨x.1, hx⟩ + 1 else 0, ?_⟩⟩
  have hle : ∀ x : Set.Iio (δ + 1), x.1 ≤ δ := fun x => Order.lt_add_one_iff.1 x.2
  intro x y hxy
  by_cases hx : x.1 < δ <;> by_cases hy : y.1 < δ <;> simp only [hx, hy, dite_true, dite_false] at hxy
  · exact Subtype.ext (Subtype.mk.inj (e.injective (Nat.succ_injective hxy)))
  · exact (Nat.succ_ne_zero _ hxy).elim
  · exact (Nat.succ_ne_zero _ hxy.symm).elim
  · exact Subtype.ext ((not_lt.1 hx).antisymm' (hle x) |>.trans ((not_lt.1 hy).antisymm' (hle y)).symm)

/-- 定理 19.1 的证明：`ω₁` 是极限序数。 -/
theorem omega1_isSuccLimit : IsSuccLimit omega1 :=
  Ordinal.isSuccLimit_iff.2 ⟨omega1_pos.ne', isSuccPrelimit_of_succ_lt fun _ h => by
    rw [Order.succ_eq_add_one]
    exact add_one_lt_omega1 h⟩

/-- 定理 19.1 的证明：`ω < ω₁`，`ω` 能单射进 `ℕ`。 -/
theorem omega0_lt_omega1 : (ω : Ordinal.{0}) < omega1 :=
  (lt_omega1_iff _).2 ⟨natIsoOmega.symm.toEquiv.toEmbedding⟩

/-! ## 定理 19.1 -/

/-- 定理 19.1 (1) 推出 (2)：设 `ω₁` 是奇异基数，则 `cf(ω₁) = ω`。序型 `β < ω₁` 的共尾子集可数，再用引理 19.1。 -/
theorem isCof_omega1_of_isSingular (h : IsSingular omega1) : IsCof omega1 ω := by
  obtain ⟨β, hβ, ⟨X, hX, ⟨e⟩⟩, -⟩ := h
  obtain ⟨k⟩ := (lt_omega1_iff β).1 hβ
  exact isCof_omega0_of_countable omega1_isSuccLimit hX
    ((Sec05.isCountable_iff_embedding _).2 ⟨e.symm.toEquiv.toEmbedding.trans k⟩)

/-- 定理 19.1 (2) 推出 (1)：`cf(ω₁) = ω < ω₁`。 -/
theorem isSingular_omega1_of_isCof (h : IsCof omega1 ω) : IsSingular omega1 :=
  ⟨ω, omega0_lt_omega1, h⟩

/-- 定理 19.1 (2) 推出 (3)：设 `cf(ω₁) = ω`，则 `ω₁` 是一列可数集的并集。`f` 是从 `ω` 到序型为 `ω` 的
共尾子集的序同构，`A_n = f(n) + 1`，即不超过 `f(n)` 的序数组成的集合。 -/
theorem countableUnion_omega1_of_isCof (h : IsCof omega1 ω) :
    ∃ A : ℕ → Set (Set.Iio omega1), (∀ n, Sec05.IsCountable (A n)) ∧ ⋃ n, A n = Set.univ := by
  obtain ⟨X, hX, ⟨e⟩⟩ := h.1
  let f : ℕ ≃o X := natIsoOmega.trans e
  refine ⟨fun n => {γ | γ ≤ (f n : Set.Iio omega1)}, fun n => ?_, ?_⟩
  · -- `f(n) + 1 < ω₁`，所以 `A_n` 能单射进 `ℕ`。
    obtain ⟨k⟩ := (lt_omega1_iff _).1 (add_one_lt_omega1 (f n : Set.Iio omega1).2)
    refine (Sec05.isCountable_iff_embedding _).2
      ⟨⟨fun γ => k ⟨γ.1.1, Set.mem_Iio.2 (Order.lt_add_one_iff.2 γ.2)⟩, fun γ γ' hγ => ?_⟩⟩
    exact Subtype.ext (Subtype.ext (Subtype.mk.inj (k.injective hγ)))
  · -- 每个 `γ < ω₁` 不超过某个 `f(n)`。
    refine eq_univ_of_forall fun γ => ?_
    obtain ⟨ξ, hξ, hle⟩ := hX γ
    refine mem_iUnion.2 ⟨f.symm ⟨ξ, hξ⟩, ?_⟩
    show γ ≤ ((f (f.symm ⟨ξ, hξ⟩) : X) : Set.Iio omega1)
    rw [OrderIso.apply_symm_apply]
    exact hle

/-- 定理 19.1 (3) 推出 (2)：设 `ω₁` 是一列可数集 `A_n` 的并集，则 `cf(ω₁) = ω`。某个 `A_n` 是共尾子集时用
引理 19.1；否则每个 `A_n` 有上界 `γ < ω₁`，上确界 `δ_n = sup A_n` 由 `A_n` 确定，`{δ_n}` 是可数的共尾子集。 -/
theorem isCof_omega1_of_countableUnion
    (hA : ∃ A : ℕ → Set (Set.Iio omega1), (∀ n, Sec05.IsCountable (A n)) ∧ ⋃ n, A n = Set.univ) :
    IsCof omega1 ω := by
  obtain ⟨A, hAc, hAU⟩ := hA
  by_cases hcof : ∃ n, IsCofinal (A n)
  · obtain ⟨n, hn⟩ := hcof
    exact isCof_omega0_of_countable omega1_isSuccLimit hn (hAc n)
  · push Not at hcof
    have hbd : ∀ n, ∃ γ : Set.Iio omega1, ∀ ξ ∈ A n, ξ < γ := by
      intro n
      have h := hcof n
      simp only [IsCofinal, not_forall, not_exists, not_and, not_le] at h
      exact h
    -- `δ_n = sup A_n < ω₁`。
    let δ : ℕ → Ordinal.{0} := fun n => sSup (Subtype.val '' A n)
    have hδ : ∀ n, δ n < omega1 := fun n => by
      obtain ⟨γ, hγ⟩ := hbd n
      refine lt_of_le_of_lt (csSup_le' ?_) γ.2
      rintro _ ⟨ξ, hξ, rfl⟩
      exact (hγ ξ hξ).le
    let D : Set (Set.Iio omega1) := range fun n => (⟨δ n, hδ n⟩ : Set.Iio omega1)
    -- `D` 是共尾子集：`γ ∈ A_n` 推出 `γ ≤ δ_n`。
    have hD : IsCofinal D := by
      intro γ
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hAU.symm ▸ mem_univ γ)
      refine ⟨_, ⟨n, rfl⟩, ?_⟩
      show γ.1 ≤ δ n
      refine le_csSup ⟨omega1, ?_⟩ ⟨γ, hn, rfl⟩
      rintro _ ⟨ξ, -, rfl⟩
      exact ξ.2.le
    -- `D` 是 `ℕ` 的满射像，可数。
    have hDc : Sec05.IsCountable D := (Sec05.isCountable_iff_embedding _).2
      ((Sec05.embedding_iff_surjective _).2
        (Or.inr ⟨fun n => ⟨_, n, rfl⟩, fun ⟨_, n, hn⟩ => ⟨n, Subtype.ext hn⟩⟩))
    exact isCof_omega0_of_countable omega1_isSuccLimit hD hDc

/-- 定理 19.1：下面三条等价。(1) `ω₁` 是奇异基数；(2) `cf(ω₁) = ω`；(3) 有一列可数集 `(A_n)`，它们的并集
是 `ω₁`。 -/
theorem omega1_tfae :
    [IsSingular omega1, IsCof omega1 ω,
      ∃ A : ℕ → Set (Set.Iio omega1), (∀ n, Sec05.IsCountable (A n)) ∧ ⋃ n, A n = Set.univ].TFAE := by
  tfae_have 1 → 2 := isCof_omega1_of_isSingular
  tfae_have 2 → 1 := isSingular_omega1_of_isCof
  tfae_have 2 → 3 := countableUnion_omega1_of_isCof
  tfae_have 3 → 2 := isCof_omega1_of_countableUnion
  tfae_finish

/-! ## 定理 19.2 -/

/-- 定理 19.2：设可数选择公理成立，则 `ω₁` 是正则基数。由定理 7.2，可数多个可数集的并集可数；`ω₁` 不可数，
所以不是一列可数集的并集，由定理 19.1 它是正则基数。可数选择公理用于与 `ω₁` 序同构、在最低一层的
`omega1.ToType`。 -/
theorem isRegular_omega1 (hCC : CountableChoice.{0}) : IsRegular omega1 := by
  rw [isRegular_iff_not_isSingular]
  intro hs
  obtain ⟨A, hAc, hAU⟩ := countableUnion_omega1_of_isCof (isCof_omega1_of_isSingular hs)
  let e : Set.Iio omega1 ≃ omega1.ToType := ToType.mk.toEquiv
  let B : ℕ → Set omega1.ToType := fun n => e '' A n
  have hBc : ∀ n, Sec05.IsCountable (B n) := fun n =>
    Sec05.isCountable_of_embedding ⟨(e.image (A n)).symm.toEmbedding⟩ (hAc n)
  -- 定理 7.2：可数选择公理只用在这一步。
  have hU := Ch07.iUnion_isCountable hCC B hBc
  have hBU : ⋃ n, B n = Set.univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hAU.symm ▸ mem_univ (e.symm y))
    exact mem_iUnion.2 ⟨n, e.symm y, hn, e.apply_symm_apply y⟩
  rw [hBU] at hU
  obtain ⟨k⟩ := (Sec05.isCountable_iff_embedding _).1 hU
  exact omega1_not_embedding_nat.false
    ((e.trans (Equiv.Set.univ _).symm).toEmbedding.trans k)

/-- 定理 19.2 的证明第二段：`AC_ω(ℝ)` 推出 `ω₁` 是正则基数。设 `ω₁` 不正则，取序型为 `ω` 的共尾子集
`β_0 < β_1 < ⋯`；`W_n` 是序型为 `β_n` 的良序关系组成的集合（第 20 章的 `wBlock`），它非空；沿双射
`𝒫(ℕ × ℕ) ≈ ℝ` 由 `AC_ω(ℝ)` 取 `r_n ∈ W_n`；`(n, k) ↦ g_n(k)` 是从 `ℕ × ℕ` 映满 `ω₁` 的函数，
`g_n` 是从 `r_n` 到 `β_n` 的序同构，即 Mathlib 的 `Ordinal.typein`。 -/
theorem isRegular_omega1_of_countableChoiceReal (h : Ch02.CountableChoiceReal) :
    IsRegular omega1 := by
  classical
  rw [isRegular_iff_not_isSingular]
  intro hs
  obtain ⟨X, hX, ⟨F₀⟩⟩ := (isCof_omega1_of_isSingular hs).1
  let F : ℕ ≃o X := natIsoOmega.trans F₀
  obtain ⟨e⟩ := set_prod_equiv_real
  -- `AC_ω(ℝ)` 只用在这一步。
  obtain ⟨x, hx⟩ := h (fun n => e '' wBlock (F n).1) fun n => (wBlock_nonempty _).image e
  let r : ℕ → Set (ℕ × ℕ) := fun n => e.symm (x n)
  have hr : ∀ n, IsWellOrderRel (r n) ∧ tau (r n) = (F n).1 := fun n => by
    obtain ⟨s, hs, hsx⟩ := hx n
    simp only [r, ← hsx, Equiv.symm_apply_apply]
    exact hs
  -- `r_n` 的序型是 `β_n`。
  have htype : ∀ n, @Ordinal.type _ (strictOf (r n)) (hr n).1.2 = ((F n : Set.Iio omega1) : Ordinal) :=
    fun n => (tau_of_isWellOrderRel (hr n).1).symm.trans (congrArg Subtype.val (hr n).2)
  have hlt : ∀ n (a : fieldOf (r n)),
      @Ordinal.typein _ (strictOf (r n)) (hr n).1.2 a < omega1 := fun n a =>
    ((@Ordinal.typein_lt_type _ (strictOf (r n)) (hr n).1.2 a).trans_eq (htype n)).trans (F n).1.2
  let g : ℕ × ℕ → Set.Iio omega1 := fun p =>
    if hp : p.2 ∈ fieldOf (r p.1) then
      ⟨@Ordinal.typein _ (strictOf (r p.1)) (hr p.1).1.2 ⟨p.2, hp⟩, hlt p.1 ⟨p.2, hp⟩⟩
    else ⟨0, omega1_pos⟩
  have hg : Function.Surjective g := by
    intro γ
    -- 每个 `γ < ω₁` 小于某个 `β_n`。
    obtain ⟨ξ, hξ, hle⟩ := hX ⟨γ.1 + 1, add_one_lt_omega1 γ.2⟩
    let n := F.symm ⟨ξ, hξ⟩
    have hγn : γ.1 < @Ordinal.type _ (strictOf (r n)) (hr n).1.2 := by
      rw [htype n]
      have hFn : (F n : Set.Iio omega1) = ξ := by
        show ((F (F.symm ⟨ξ, hξ⟩) : X) : Set.Iio omega1) = ξ
        rw [OrderIso.apply_symm_apply]
      rw [hFn]
      exact Order.lt_add_one_iff.2 le_rfl |>.trans_le hle
    let a := @Ordinal.enum _ (strictOf (r n)) (hr n).1.2 ⟨γ.1, hγn⟩
    refine ⟨(n, a.1), ?_⟩
    simp only [g, a.2, dite_true]
    exact Subtype.ext (@Ordinal.typein_enum _ (strictOf (r n)) (hr n).1.2 _ hγn)
  -- `ω₁` 是 `ℕ × ℕ ≈ ℕ` 的满射像，因而能单射进 `ℕ`，矛盾。
  obtain ⟨k⟩ := (Sec05.embedding_iff_surjective (Set.Iio omega1)).2
    (Or.inr ⟨g ∘ Nat.pairEquiv.symm, hg.comp Nat.pairEquiv.symm.surjective⟩)
  exact omega1_not_embedding_nat.false k

/-- 定理 19.2 之后：在 Lean 中 `ω₁` 是正则基数。Lean 中 `ℝ` 可以良序化（第 6 章的 `AC.Ch06.wellOrdering`），
由命题 7.1 第 3 条 `AC_ω(ℝ)` 成立，再用定理 19.2 的证明第二段。所以定理 19.1 的三条在 Lean 中都不成立。 -/
theorem not_isSingular_omega1 : ¬ IsSingular omega1 :=
  not_isSingular_of_isRegular (isRegular_omega1_of_countableChoiceReal
    (Ch07.countableChoiceReal_of_wellOrderable (Ch06.wellOrdering ℝ)))

/-! ## 推论 19.1 -/

/-- 推论 19.1：设 `ℝ` 是一列可数集的并集。则 `ω₁` 也是一列可数集的并集，因而是奇异基数，`cf(ω₁) = ω`。
`τ` 是从 `𝒫(ℕ × ℕ)` 映满 `ω₁` 的函数（定理 20.6），沿双射 `𝒫(ℕ × ℕ) ≈ ℝ`，`B_n` 是 `A_n` 的原像；
`τ[B_n]` 是 `ℕ` 的满射像，可数。 -/
theorem omega1_countableUnion_of_real
    (hA : ∃ A : ℕ → Set ℝ, (∀ n, Sec05.IsCountable (A n)) ∧ ⋃ n, A n = Set.univ) :
    (∃ A : ℕ → Set (Set.Iio omega1), (∀ n, Sec05.IsCountable (A n)) ∧ ⋃ n, A n = Set.univ) ∧
      IsSingular omega1 ∧ IsCof omega1 ω := by
  obtain ⟨A, hAc, hAU⟩ := hA
  obtain ⟨e⟩ := set_prod_equiv_real
  let B : ℕ → Set (Set (ℕ × ℕ)) := fun n => e ⁻¹' A n
  let C : ℕ → Set (Set.Iio omega1) := fun n => tau '' B n
  have hC : ∀ n, Sec05.IsCountable (C n) := by
    intro n
    obtain ⟨k⟩ := (Sec05.isCountable_iff_embedding _).1 (hAc n)
    have hB : Nonempty (B n ↪ ℕ) := ⟨⟨fun b => k ⟨e b.1, b.2⟩, fun b b' hb =>
      Subtype.ext (e.injective (congrArg Subtype.val (k.injective hb)))⟩⟩
    refine (Sec05.isCountable_iff_embedding _).2 ((Sec05.embedding_iff_surjective _).2 ?_)
    rcases (Sec05.embedding_iff_surjective _).1 hB with hE | ⟨s, hs⟩
    · exact Or.inl ⟨fun ⟨_, b, hb, _⟩ => hE.false ⟨b, hb⟩⟩
    · refine Or.inr ⟨fun m => ⟨tau (s m).1, _, (s m).2, rfl⟩, ?_⟩
      rintro ⟨_, b, hb, rfl⟩
      obtain ⟨m, hm⟩ := hs ⟨b, hb⟩
      exact ⟨m, by simp [hm]⟩
  have hU : ⋃ n, C n = Set.univ := by
    refine eq_univ_of_forall fun γ => ?_
    obtain ⟨r, hr⟩ := tau_surjective γ
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hAU.symm ▸ mem_univ (e r))
    exact mem_iUnion.2 ⟨n, r, hn, hr⟩
  have h2 := isCof_omega1_of_countableUnion ⟨C, hC, hU⟩
  exact ⟨⟨C, hC, hU⟩, isSingular_omega1_of_isCof h2, h2⟩

/-! ## 命题 19.3 第 1、2 条 -/

/-- 命题 19.3 第 1 条：设每个不可数的阿列夫都是奇异基数。则 `ω₁` 是一列可数集的并集（定理 19.1）。
阿列夫是无穷的初始序数（第 5 章的 `AC.Ch05.IsInitialOrdinal`），不可数即大于 `ω`。 -/
theorem omega1_countableUnion_of_allSingular
    (h : ∀ κ : Ordinal.{0}, ω < κ → Ch05.IsInitialOrdinal κ → IsSingular κ) :
    ∃ A : ℕ → Set (Set.Iio omega1), (∀ n, Sec05.IsCountable (A n)) ∧ ⋃ n, A n = Set.univ :=
  countableUnion_omega1_of_isCof
    (isCof_omega1_of_isSingular (h omega1 omega0_lt_omega1 (Ch05.isInitialOrdinal_hartogs ℕ)))

/-- 命题 19.3 第 2 条：设每个不可数的阿列夫都是奇异基数。则 `AC_ω(ℝ)` 不成立，`ℝ` 不能良序化。
定理 19.2 的证明说明 `AC_ω(ℝ)` 推出 `ω₁` 正则；由命题 7.1 第 3 条，`ℝ` 可以良序化推出 `AC_ω(ℝ)`。 -/
theorem not_countableChoiceReal_of_allSingular
    (h : ∀ κ : Ordinal.{0}, ω < κ → Ch05.IsInitialOrdinal κ → IsSingular κ) :
    ¬ Ch02.CountableChoiceReal ∧ ¬ Ch07.RealsWellOrderable := by
  have hs := h omega1 omega0_lt_omega1 (Ch05.isInitialOrdinal_hartogs ℕ)
  have hn : ¬ Ch02.CountableChoiceReal := fun hc =>
    not_isSingular_of_isRegular (isRegular_omega1_of_countableChoiceReal hc) hs
  exact ⟨hn, fun hw => hn (Ch07.countableChoiceReal_of_wellOrderable hw)⟩

end AC.Ch19
