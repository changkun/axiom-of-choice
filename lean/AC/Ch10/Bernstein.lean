import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Rat.Denumerable
import AC.Ch06.Lemmas
import AC.Ch06.WellOrdering
import AC.Sec06.Topology
import AC.Ch10.Vitali

/-!
# Bernstein 集（引理 10.4、定义 10.3、定理 10.4、定理 10.5）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 完全集是第 0.6 节的 `AC.Sec06.IsPerfectSet`（没有孤立点的闭集），这里用于 `ℝ`。第 0.6 节的
  `AC.Sec06.isPerfectSet_iff_perfect` 说明它就是 Mathlib 的 `Perfect`（闭集，并且每一点都是它的聚点）。
* 引理 10.4 第 1 条引用 Mathlib 的 `Perfect.exists_nat_bool_injection`：从 `{0,1}^ℕ` 到非空完全集
  有单射；再由 Cantor–Bernstein 定理（`Cardinal.le_antisymm`）。第 2 条按正文的两个单射。
* 定理 10.4 以"`ℝ` 上有良序"为假设，按正文的证明：`κ` 是与 `ℝ` 等势的最小的序数，
  沿 `κ` 用引理 6.1（`AC.Ch06.transfinite_recursion`）递归。选择公理推出这个假设
  （定理 6.1，`AC.Ch06.wellOrdering_of_ac`），这是 `exists_bernstein`。
* 定理 10.5 以可数选择公理为假设，按正文的证明。它只用到正文所引的内正则性
  （Fremlin 第 1 卷 134F）的一个推论：测度为正的可测集包含测度为正的闭集。这个推论在这里
  按 Lebesgue 外测度的定义证明：用开区间覆盖 `[-n, n]` 中不属于 `E` 的部分，剩下的是闭集。
-/

namespace AC.Ch10

open MeasureTheory Set AC.Sec06 Cardinal
open scoped ENNReal

/-! ## 完全集 -/

/-- 引理 10.4 第 2 条的证明所用：`a < b` 时闭区间 `[a, b]` 是完全集。 -/
theorem isPerfectSet_Icc {a b : ℝ} (hab : a < b) : IsPerfectSet (Icc a b) :=
  (isPerfectSet_iff_perfect _).2
    ⟨isClosed_Icc, (isPreconnected_Icc).preperfect_of_nontrivial
      ⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩⟩

/-! ## 引理 10.4 -/

/-- 引理 10.4 第 1 条：每个非空完全集都与 `ℝ` 等势。 -/
theorem equiv_real_of_isPerfectSet {P : Set ℝ} (hP : IsPerfectSet P) (hne : P.Nonempty) :
    Nonempty (P ≃ ℝ) := by
  -- Mathlib：有从 `{0,1}^ℕ` 到 `P` 的单射。
  obtain ⟨f, hfP, -, hfinj⟩ := ((isPerfectSet_iff_perfect P).1 hP).exists_nat_bool_injection hne
  rw [← Cardinal.eq]
  refine le_antisymm (mk_set_le P) ?_
  -- `|ℝ| = 2^ℵ₀ = |{0,1}^ℕ| ≤ |P|`。
  have h1 : #(ℕ → Bool) ≤ #P :=
    mk_le_of_injective (f := fun x => (⟨f x, hfP ⟨x, rfl⟩⟩ : P)) fun x y h =>
      hfinj (congrArg Subtype.val h)
  have h2 : #(ℕ → Bool) = #ℝ := by
    rw [mk_real, ← power_def, mk_bool, mk_nat, two_power_aleph0]
  rwa [h2] at h1

/-- 引理 10.4 第 2 条：全体非空完全集组成的集合 `𝒞` 与 `ℝ` 等势。 -/
theorem perfectSets_equiv_real :
    Nonempty ({P : Set ℝ | IsPerfectSet P ∧ P.Nonempty} ≃ ℝ) := by
  rw [← Cardinal.eq]
  refine le_antisymm ?_ ?_
  · -- 闭集 `F` 对应以有理数为端点、与 `F` 不相交的开区间组成的集合，这是单射。
    let g : {P : Set ℝ | IsPerfectSet P ∧ P.Nonempty} → Set (ℚ × ℚ) :=
      fun P => {p | Disjoint (Ioo (p.1 : ℝ) p.2) P.1}
    have hg : Function.Injective g := by
      -- `ℝ \ F` 是与 `F` 不相交的那些开区间之并。
      have key : ∀ P : {P : Set ℝ | IsPerfectSet P ∧ P.Nonempty}, ∀ x : ℝ,
          x ∉ P.1 ↔ ∃ p ∈ g P, x ∈ Ioo (p.1 : ℝ) p.2 := by
        intro P x
        constructor
        · intro hx
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 P.2.1.1.isOpen_compl x hx
          obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - ε < x by linarith)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
          refine ⟨(p, q), ?_, hp2, hq1⟩
          refine Set.disjoint_left.2 fun y hy hyP => hball ?_ hyP
          rw [Real.ball_eq_Ioo]
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        · rintro ⟨p, hp, hx⟩ hxP
          exact Set.disjoint_left.1 hp hx hxP
      intro P Q h
      apply Subtype.ext
      ext x
      have hP := key P x
      have hQ := key Q x
      rw [h] at hP
      exact not_iff_not.1 (hP.trans hQ.symm)
    calc #{P : Set ℝ | IsPerfectSet P ∧ P.Nonempty} ≤ #(Set (ℚ × ℚ)) := mk_le_of_injective hg
      _ = 2 ^ #(ℚ × ℚ) := mk_set
      _ = 2 ^ #ℕ := by rw [mk_congr (Denumerable.eqv (ℚ × ℚ))]
      _ = #ℝ := by rw [mk_nat, mk_real, two_power_aleph0]
  · -- `x ↦ [x, x+1]` 是从 `ℝ` 到 `𝒞` 的单射。
    refine mk_le_of_injective (f := fun x => (⟨Icc x (x + 1),
      isPerfectSet_Icc (by linarith), nonempty_Icc.2 (by linarith)⟩ :
        {P : Set ℝ | IsPerfectSet P ∧ P.Nonempty})) ?_
    intro x y h
    have h' : Icc x (x + 1) = Icc y (y + 1) := congrArg Subtype.val h
    have hx : x ∈ Icc y (y + 1) := h' ▸ left_mem_Icc.2 (by linarith)
    have hy : y ∈ Icc x (x + 1) := h' ▸ left_mem_Icc.2 (by linarith)
    exact le_antisymm hy.1 hx.1

/-! ## Bernstein 集的存在（定理 10.4） -/

/-- 定义 10.3：`B` 是 Bernstein 集：对每个非空完全集 `P`，`P ∩ B ≠ ∅` 并且 `P \ B ≠ ∅`。 -/
def IsBernstein (B : Set ℝ) : Prop :=
  ∀ P : Set ℝ, IsPerfectSet P → P.Nonempty → (P ∩ B).Nonempty ∧ (P \ B).Nonempty

/-- 定义 10.3 之后：Bernstein 集的补集也是 Bernstein 集。 -/
theorem IsBernstein.compl {B : Set ℝ} (hB : IsBernstein B) : IsBernstein Bᶜ := fun P hP hne =>
  ⟨by simpa [sdiff_eq] using (hB P hP hne).2, by simpa [sdiff_eq] using (hB P hP hne).1⟩

/-- 定理 10.4（正文的证明）：设 `ℝ` 上有良序，则存在 Bernstein 集。 -/
theorem exists_bernstein_of_wellOrder (h : ∃ r : ℝ → ℝ → Prop, IsWellOrder ℝ r) :
    ∃ B : Set ℝ, IsBernstein B := by
  classical
  obtain ⟨r, hr⟩ := h
  -- `κ` 是与 `ℝ` 等势的最小的序数；由假设，这样的序数存在。
  let S : Set Ordinal.{0} := {o | o.card = #ℝ}
  have hS : S.Nonempty := ⟨@Ordinal.type ℝ r hr, @Ordinal.card_type ℝ r hr⟩
  set κ := sInf S with hκdef
  have hκ : κ.card = #ℝ := csInf_mem hS
  -- `κ.ToType` 是与 `κ` 序同构的良序集，`e : κ.ToType → ℝ` 是双射。
  obtain ⟨e⟩ : Nonempty (κ.ToType ≃ ℝ) := by
    rw [← Cardinal.eq, mk_toType, hκ]
  -- 比 `κ` 小的序数都不与 `ℝ` 等势，所以每个前段 `{b | b < a}` 都比 `ℝ` 小。
  have hsmall : ∀ a : κ.ToType, #(Iio a) < #ℝ := by
    intro a
    have hlt : Ordinal.typein (α := κ.ToType) (· < ·) a < κ := by
      have := Ordinal.typein_lt_type (α := κ.ToType) (· < ·) a
      rwa [Ordinal.type_toType] at this
    have hne : (Ordinal.typein (α := κ.ToType) (· < ·) a).card ≠ #ℝ :=
      fun h' => notMem_of_lt_csInf hlt (OrderBot.bddBelow S) h'
    rw [Ordinal.card_typein] at hne
    refine lt_of_le_of_ne ?_ hne
    calc #{y : κ.ToType // y < a} ≤ #κ.ToType := mk_subtype_le _
      _ = #ℝ := by rw [mk_toType, hκ]
  -- `𝒞 × {0,1}` 与 `ℝ` 等势，取定双射 `E : κ.ToType → 𝒞 × {0,1}`。`false` 表示 `0`。
  let 𝒞 := {P : Set ℝ | IsPerfectSet P ∧ P.Nonempty}
  obtain ⟨E⟩ : Nonempty (κ.ToType ≃ 𝒞 × Bool) := by
    rw [← Cardinal.eq, mk_toType, hκ, mk_prod, lift_id, lift_id, mk_bool,
      Cardinal.eq.2 perfectSets_equiv_real, mk_real]
    -- `2^ℵ₀ · 2 = 2^(ℵ₀ + 1) = 2^ℵ₀`：在 0-1 序列前面添上一项；`ℕ ⊕ {∗} ≈ ℕ`。
    have h : (ℵ₀ : Cardinal.{0}) + 1 = ℵ₀ := by
      rw [← mk_nat, ← mk_punit, add_def]
      exact mk_congr Equiv.natSumPUnitEquivNat
    calc 𝔠 = 2 ^ (ℵ₀ + 1) := by rw [h, two_power_aleph0]
      _ = 2 ^ ℵ₀ * 2 ^ (1 : Cardinal) := power_add _ _ _
      _ = 𝔠 * 2 := by rw [power_one, two_power_aleph0]
  let P : κ.ToType → Set ℝ := fun a => ((E a).1 : Set ℝ)
  -- 超限递归：`z a` 是 `P a \ {z b : b < a}` 在 `≺` 下的最小元（`x ≺ y` 即 `e⁻¹ x < e⁻¹ y`）；
  -- 这个集合为空时 `z a = 0`。
  let F : ∀ a : κ.ToType, (∀ b, b < a → ℝ) → ℝ := fun a IH =>
    if hne : (P a \ {w | ∃ b, ∃ hb : b < a, IH b hb = w}).Nonempty then
      e (wellFounded_lt.min (e.symm '' (P a \ {w | ∃ b, ∃ hb : b < a, IH b hb = w}))
        (hne.image _))
    else 0
  obtain ⟨z, hz, -⟩ := Ch06.transfinite_recursion (C := fun _ : κ.ToType => ℝ) wellFounded_lt F
  let used : κ.ToType → Set ℝ := fun a => {w | ∃ b, ∃ _ : b < a, z b = w}
  -- 这个集合从不为空：否则 `P a ⊆ used a`，而 `|P a| = |ℝ|`，`|used a| ≤ |{b | b < a}| < |ℝ|`。
  have hrest : ∀ a, (P a \ used a).Nonempty := by
    intro a
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
    have h1 : #(P a) = #ℝ := Cardinal.eq.2 (equiv_real_of_isPerfectSet (E a).1.2.1 (E a).1.2.2)
    have h2 : #(used a) ≤ #(Iio a) := by
      -- `u ↦` 满足 `z b = u` 的最小的 `b`：从 `used a` 到 `{b | b < a}` 的单射。
      have hex : ∀ u : used a, {b : Iio a | z b = u.1}.Nonempty := fun u => by
        obtain ⟨b, hb, hbu⟩ := u.2
        exact ⟨⟨b, hb⟩, hbu⟩
      refine mk_le_of_injective (f := fun u => wellFounded_lt.min {b : Iio a | z b = u.1} (hex u))
        fun u v huv => ?_
      have hu : z (wellFounded_lt.min {b : Iio a | z b = u.1} (hex u)).1 = u.1 :=
        wellFounded_lt.min_mem _ (hex u)
      have hv : z (wellFounded_lt.min {b : Iio a | z b = v.1} (hex v)).1 = v.1 :=
        wellFounded_lt.min_mem _ (hex v)
      apply Subtype.ext
      rw [← hu, ← hv]
      exact congrArg (fun b : Iio a => z b.1) huv
    have : #ℝ < #ℝ := calc
      #ℝ = #(P a) := h1.symm
      _ ≤ #(used a) := mk_le_mk_of_subset hempty
      _ ≤ #(Iio a) := h2
      _ < #ℝ := hsmall a
    exact lt_irrefl _ this
  -- 所以 `z a ∈ P a`，并且 `z a` 不等于任何 `z b`（`b < a`）。
  have hzmem : ∀ a, z a ∈ P a \ used a := by
    intro a
    have hza : z a = F a (fun b _ => z b) := hz a
    simp only [F] at hza
    rw [dite_eq_left (hrest a)] at hza
    have hmin := wellFounded_lt.min_mem _ (hrest a |>.image e.symm)
    obtain ⟨w, hw, hwe⟩ := hmin
    rw [hza, ← hwe, Equiv.apply_symm_apply]
    exact hw
  have hzinj : Function.Injective z := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hzmem b).2 ⟨a, hlt, hab⟩
    · exact (hzmem a).2 ⟨b, hlt, hab.symm⟩
  -- `B = {z a : i a = 0}`。
  refine ⟨{w | ∃ a, (E a).2 = false ∧ z a = w}, fun Q hQ hQne => ⟨?_, ?_⟩⟩
  · -- 取 `a` 使 `(P a, i a) = (Q, 0)`。
    let a := E.symm (⟨Q, hQ, hQne⟩, false)
    have hEa : E a = (⟨Q, hQ, hQne⟩, false) := E.apply_symm_apply _
    have hPa : P a = Q := by simp only [P, hEa]
    refine ⟨z a, hPa ▸ (hzmem a).1, a, by rw [hEa], rfl⟩
  · -- 取 `b` 使 `(P b, i b) = (Q, 1)`；`B` 的元素都是 `i = 0` 的某个 `z c`，`c ≠ b`。
    let b := E.symm (⟨Q, hQ, hQne⟩, true)
    have hEb : E b = (⟨Q, hQ, hQne⟩, true) := E.apply_symm_apply _
    have hPb : P b = Q := by simp only [P, hEb]
    refine ⟨z b, hPb ▸ (hzmem b).1, ?_⟩
    rintro ⟨c, hc, hcb⟩
    have := hzinj hcb
    rw [this, hEb] at hc
    exact Bool.noConfusion hc

/-- 定理 10.4：设选择公理成立，则存在 Bernstein 集。由选择公理和良序定理（定理 6.1），`ℝ` 上有良序。 -/
theorem exists_bernstein (hAC : AxiomOfChoice.{0}) : ∃ B : Set ℝ, IsBernstein B :=
  exists_bernstein_of_wellOrder (Ch06.wellOrdering_of_ac hAC ℝ)

/-! ## Bernstein 集不可测（定理 10.5） -/

/-- 定理 10.5 的证明所用（内正则性，Fremlin 第 1 卷 134F）：设可数选择公理成立，`E` 是 Lebesgue
可测集，`m(E) > 0`，则有闭集 `F ⊆ E`，`m(F) > 0`。 -/
theorem exists_isClosed_subset_pos (hCC : CountableChoice.{0}) {E : Set ℝ}
    (hE : IsLebesgueMeasurable E) (hpos : 0 < lebesgueOuter E) :
    ∃ F ⊆ E, IsClosed F ∧ 0 < lebesgueOuter F := by
  -- 第一步：有 `n` 使 `m(E ∩ [-n, n]) > 0`（可数次可加性）。
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < lebesgueOuter (E ∩ Icc (-(n : ℝ)) n) := by
    by_contra hall
    push Not at hall
    have hE' : E = ⋃ n : ℕ, E ∩ Icc (-(n : ℝ)) n := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_Icc]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt |x|
        exact ⟨n, hx, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
      · rintro ⟨n, hx, -⟩
        exact hx
    have : lebesgueOuter E = 0 := by
      rw [hE']
      exact lebesgueOuter_iUnion_null hCC _ fun n => le_antisymm (hall n) zero_le
    exact absurd this hpos.ne'
  set K := Icc (-(n : ℝ)) n with hK
  set A := E ∩ K
  have hKfin : lebesgueOuter K ≠ ⊤ := by
    rw [(lebesgueOuter_Ico_Icc (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).2]
    exact ENNReal.ofReal_ne_top
  -- `m*(K) = m*(K ∩ E) + m*(K \ E)`。
  have hsplit : lebesgueOuter K = lebesgueOuter A + lebesgueOuter (K \ E) := by
    rw [hE K, inter_comm]
  have hcfin : lebesgueOuter (K \ E) ≠ ⊤ :=
    ne_top_of_le_ne_top hKfin (lebesgueOuter_mono sdiff_subset)
  have hAfin : lebesgueOuter A ≠ ⊤ := ne_top_of_le_ne_top hKfin (lebesgueOuter_mono inter_subset_right)
  set a := (lebesgueOuter A).toReal
  have hapos : 0 < a := ENNReal.toReal_pos hn.ne' hAfin
  set δ := ENNReal.ofReal (a / 4) with hδ
  have hδpos : δ ≠ 0 := by rw [hδ]; simpa using hapos
  -- 第二步：一列半开区间 `[a k, b k)` 覆盖 `K \ E`，总长小于 `m*(K \ E) + δ`；
  -- 各自向左延长 `η k`（总和小于 `δ`），得到开集 `U ⊇ K \ E`。
  obtain ⟨l, u, hcov, hlt⟩ := exists_cover_lt (ENNReal.lt_add_right hcfin hδpos)
  obtain ⟨η, hηpos, hηsum⟩ := ENNReal.exists_pos_sum_of_countable hδpos ℕ
  let U := ⋃ k, Ioo (l k - η k) (u k)
  have hUo : IsOpen U := isOpen_iUnion fun _ => isOpen_Ioo
  have hKEU : K \ E ⊆ U := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov.2 hx)
    have := NNReal.coe_pos.2 (hηpos k)
    exact mem_iUnion.2 ⟨k, by linarith [hk.1], hk.2⟩
  have hUle : lebesgueOuter U ≤ lebesgueOuter (K \ E) + δ + δ := by
    have hcovU : IsIcoCover U (fun k => l k - η k) u := by
      refine ⟨fun k => by linarith [hcov.1 k, NNReal.coe_nonneg (η k)], fun x hx => ?_⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨k, hk.1.le, hk.2⟩
    calc lebesgueOuter U ≤ ∑' k, ENNReal.ofReal (u k - (l k - η k)) := lebesgueOuter_le_of_cover hcovU
      _ = ∑' k, (ENNReal.ofReal (u k - l k) + η k) := tsum_congr fun k => by
          rw [show u k - (l k - η k) = (u k - l k) + η k by ring,
            ENNReal.ofReal_add (by linarith [hcov.1 k]) (NNReal.coe_nonneg _),
            ENNReal.ofReal_coe_nnreal]
      _ = ∑' k, ENNReal.ofReal (u k - l k) + ∑' k, (η k : ℝ≥0∞) := ENNReal.tsum_add
      _ ≤ lebesgueOuter (K \ E) + δ + δ := add_le_add hlt.le hηsum.le
  -- 第三步：`F = K \ U` 是闭集，`F ⊆ E`。
  refine ⟨K \ U, fun x hx => ?_, isClosed_Icc.sdiff hUo, ?_⟩
  · by_contra hxE
    exact hx.2 (hKEU ⟨hx.1, hxE⟩)
  -- 第四步：`m*(K) ≤ m*(F) + m*(U)`，所以 `m*(A) ≤ m*(F) + 2δ`，`m*(F) > 0`。
  have hKle : lebesgueOuter K ≤ lebesgueOuter (K \ U) + lebesgueOuter U := by
    calc lebesgueOuter K ≤ lebesgueOuter ((K \ U) ∪ U) := lebesgueOuter_mono (by
          intro x hx; by_cases h : x ∈ U
          · exact Or.inr h
          · exact Or.inl ⟨hx, h⟩)
      _ ≤ _ := lebesgueOuter_union_le _ _
  have hA : lebesgueOuter A ≤ lebesgueOuter (K \ U) + δ + δ := by
    have : lebesgueOuter A + lebesgueOuter (K \ E) ≤
        (lebesgueOuter (K \ U) + δ + δ) + lebesgueOuter (K \ E) := by
      rw [← hsplit]
      calc lebesgueOuter K ≤ lebesgueOuter (K \ U) + lebesgueOuter U := hKle
        _ ≤ lebesgueOuter (K \ U) + (lebesgueOuter (K \ E) + δ + δ) := add_le_add le_rfl hUle
        _ = _ := by ring
    exact ENNReal.le_of_add_le_add_right hcfin this
  refine pos_iff_ne_zero.2 fun h0 => ?_
  rw [h0, zero_add, ← ENNReal.ofReal_toReal hAfin, hδ,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hA
  linarith

/-- 定理 10.5 的证明所用：设可数选择公理成立，`F` 是闭集，`m(F) > 0`，则 `F` 包含一个非空完全集。
去掉 `F` 与之相交部分测度为 `0` 的那些以有理数为端点的开区间。 -/
theorem exists_perfect_subset (hCC : CountableChoice.{0}) {F : Set ℝ} (hF : IsClosed F)
    (hpos : 0 < lebesgueOuter F) : ∃ P ⊆ F, IsPerfectSet P ∧ P.Nonempty := by
  -- `N` 是满足 `m(F ∩ (p, q)) = 0` 的开区间 `(p, q)` 之并。
  let J := {pq : ℚ × ℚ // lebesgueOuter (F ∩ Ioo (pq.1 : ℝ) pq.2) = 0}
  let N := ⋃ j : J, Ioo (j.1.1 : ℝ) j.1.2
  have hNo : IsOpen N := isOpen_iUnion fun _ => isOpen_Ioo
  have hFN : lebesgueOuter (F ∩ N) = 0 := by
    rw [inter_iUnion]
    exact lebesgueOuter_iUnion_null hCC _ fun j => j.2
  -- `F' = F \ N`。
  refine ⟨F \ N, sdiff_subset, ⟨hF.sdiff hNo, fun x hx => ?_⟩, ?_⟩
  · -- `F'` 没有孤立点。
    rintro ⟨U, hUo, hUx⟩
    have hxU : x ∈ U := (hUx.symm ▸ mem_singleton x : x ∈ U ∩ (F \ N)).1
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo x hxU
    rw [Real.ball_eq_Ioo] at hball
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - ε < x by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    -- `F ∩ (p, q) ⊆ {x} ∪ (F ∩ N)`，测度为 `0`。
    have hsub : F ∩ Ioo (p : ℝ) q ⊆ {x} ∪ (F ∩ N) := by
      rintro y ⟨hyF, hy⟩
      by_cases hyN : y ∈ N
      · exact Or.inr ⟨hyF, hyN⟩
      · left
        have : y ∈ U ∩ (F \ N) :=
          ⟨hball ⟨by linarith [hy.1], by linarith [hy.2]⟩, hyF, hyN⟩
        rwa [hUx] at this
    have h0 : lebesgueOuter (F ∩ Ioo (p : ℝ) q) = 0 := by
      refine le_antisymm ?_ zero_le
      calc lebesgueOuter (F ∩ Ioo (p : ℝ) q) ≤ lebesgueOuter ({x} ∪ (F ∩ N)) := lebesgueOuter_mono hsub
        _ ≤ lebesgueOuter {x} + lebesgueOuter (F ∩ N) := lebesgueOuter_union_le _ _
        _ = 0 := by rw [lebesgueOuter_countable (countable_singleton x), hFN, add_zero]
    -- 于是 `(p, q) ⊆ N`，`x ∈ N`，矛盾。
    exact hx.2 (mem_iUnion.2 ⟨⟨(p, q), h0⟩, hp2, hq1⟩)
  · -- `m(F \ N) = m(F) > 0`，所以 `F \ N` 非空。
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have : lebesgueOuter F ≤ lebesgueOuter (F \ N) + lebesgueOuter (F ∩ N) := by
      calc lebesgueOuter F = lebesgueOuter ((F \ N) ∪ (F ∩ N)) := by rw [sdiff_union_inter]
        _ ≤ _ := lebesgueOuter_union_le _ _
    rw [hempty, lebesgueOuter_empty, hFN, add_zero] at this
    exact absurd (le_antisymm this zero_le) hpos.ne'

/-- 定理 10.5：设可数选择公理成立，`B` 是 Bernstein 集。则 `B` 和 `ℝ \ B` 的每个 Lebesgue 可测子集的
测度都是 `0`，`B` 是不可测集。 -/
theorem IsBernstein.null_subsets_and_not_measurable (hCC : CountableChoice.{0}) {B : Set ℝ}
    (hB : IsBernstein B) :
    (∀ E ⊆ B, IsLebesgueMeasurable E → lebesgueOuter E = 0) ∧
      (∀ E ⊆ Bᶜ, IsLebesgueMeasurable E → lebesgueOuter E = 0) ∧ ¬ IsLebesgueMeasurable B := by
  -- 对每个 Bernstein 集 `B'`，它的可测子集都是零测集。
  have key : ∀ B' : Set ℝ, IsBernstein B' → ∀ E ⊆ B', IsLebesgueMeasurable E →
      lebesgueOuter E = 0 := by
    intro B' hB' E hEB hE
    by_contra hne
    obtain ⟨F, hFE, hFc, hFpos⟩ := exists_isClosed_subset_pos hCC hE (pos_iff_ne_zero.2 hne)
    obtain ⟨P, hPF, hP, hPne⟩ := exists_perfect_subset hCC hFc hFpos
    obtain ⟨y, hyP, hyB⟩ := (hB' P hP hPne).2
    exact hyB (hEB (hFE (hPF hyP)))
  refine ⟨key B hB, key Bᶜ hB.compl, fun hm => ?_⟩
  -- 若 `B` 可测，则 `m(ℝ) = m(B) + m(ℝ \ B) = 0`，与 `m([0,1)) = 1` 矛盾。
  have hcm : IsLebesgueMeasurable Bᶜ := (lebesgue_sigmaAlgebra_measure hCC).1.2.1 B hm
  have h0 : lebesgueOuter (univ : Set ℝ) = 0 := by
    rw [hm univ, univ_inter, ← compl_eq_univ_sdiff, key B hB B le_rfl hm,
      key Bᶜ hB.compl Bᶜ le_rfl hcm, add_zero]
  have h1 : lebesgueOuter (Ico (0 : ℝ) 1) = 1 := by
    rw [(lebesgueOuter_Ico_Icc zero_le_one).1]
    simp
  have := lebesgueOuter_mono (subset_univ (Ico (0 : ℝ) 1))
  rw [h1, h0] at this
  exact absurd this (by norm_num)

end AC.Ch10
