import AC.Defs
import AC.Ch42.Arrow

/-!
# 决定性联盟构成超滤子，有限与无穷多个选民（第 42 章 42.2、42.3 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 定理 42.1：`isUltrafilterSets_decisive`（第 1 条）、`rel_iff_mem_decisive`（第 2 条）、
  `isDictator_iff`（第 3 条），照正文证明，所用的偏好组合与正文相同。
* 定理 42.2：`swfOf U` 是 `F_𝓤`；`decisive_swfOf` 说 `𝒟_{F_𝓤} = 𝓤`，
  `swfOf_decisiveUltrafilter` 和 `decisiveUltrafilter_swfOf` 说两个映射互逆。
* 定理 42.3（Arrow 不可能定理）：由定理 42.1 和第 12 章的 `Ch12.isPrincipal_of_finite`。
* 定理 42.4：超滤子引理是显式假设 `AC.UltrafilterLemma`，非主超滤子由第 12 章的
  `Ch12.exists_nonprincipal` 从它得到。
* 命题 42.1：两个方向都照正文。
-/

namespace AC.Ch42

universe u v

open Set Function

variable {I : Type u} {X : Type v}

/-- 42.1 节构造偏好的办法：偏好 `a b c ⋯` 中的比较化为排位的比较。 -/
theorem top3_rel_iff {e : X → ℕ} (he : Injective e) {a b c u w : X} :
    (top3 e he a b c).rel u w ↔ rank3 e a b c u < rank3 e a b c w := Iff.rfl

/-! ### 定理 42.1 -/

section Decisive

variable {F : (I → LO X) → LO X}

set_option linter.unusedSimpArgs false in
/-- 定理 42.1 第 1 条：设 `F` 满足 Pareto 条件和无关选项独立性，则 `𝒟_F` 是 `I` 上的超滤子
（定义 7.3）。 -/
theorem isUltrafilterSets_decisive [Nonempty I] [Finite X] (hX : AtLeastThree X)
    (hP : Pareto F) (hI : IIA F) : Ch07.IsUltrafilterSets (decisive F) := by
  classical
  obtain ⟨e, he⟩ := exists_rank (X := X)
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := hX
  have hX' : AtLeastThree X := ⟨x, y, z, hxy, hxz, hyz⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- 由 Pareto 条件，`I ∈ 𝒟_F`。
    intro P a b _ h
    exact hP P a b (eq_univ_of_univ_subset h)
  · -- `∅ ∉ 𝒟_F`：否则 `F(P)` 中 `x` 优于 `y` 并且 `y` 优于 `x`。
    intro h
    let P : I → LO X := fun _ => top3 e he x y z
    exact (F P).asymm (h P x y hxy (empty_subset _)) (h P y x hxy.symm (empty_subset _))
  · -- 交集：按图 42.2 作偏好组合。
    intro C₁ h₁ C₂ h₂
    let P : I → LO X := fun i =>
      if i ∈ C₁ then (if i ∈ C₂ then top3 e he z x y else top3 e he x y z)
      else (if i ∈ C₂ then top3 e he y z x else top3 e he y x z)
    -- `C₁` 中的选民都认为 `x` 优于 `y`，`C₂` 中的选民都认为 `z` 优于 `x`。
    have hxy' : (F P).rel x y := h₁ P x y hxy fun i hi => by
      by_cases hi₂ : i ∈ C₂ <;>
        simp [voters, P, hi, hi₂, top3_rel_iff, rank3_fst, rank3_snd he, rank3_thd he, hxy, hxz,
          hyz, hxy.symm, hxz.symm, hyz.symm]
    have hzx : (F P).rel z x := h₂ P z x hxz.symm fun i hi => by
      by_cases hi₁ : i ∈ C₁ <;>
        simp [voters, P, hi, hi₁, top3_rel_iff, rank3_fst, rank3_snd he, rank3_thd he, hxy, hxz,
          hyz, hxy.symm, hxz.symm, hyz.symm]
    -- 由传递性 `z F(P) y`；认为 `z` 优于 `y` 的恰好是 `C₁ ∩ C₂` 中的选民。
    have hzy : (F P).rel z y := (F P).trans _ _ _ hzx hxy'
    have hC : voters P z y = C₁ ∩ C₂ := by
      ext i
      by_cases hi₁ : i ∈ C₁ <;> by_cases hi₂ : i ∈ C₂ <;>
        simp [voters, P, hi₁, hi₂, top3_rel_iff, rank3_fst, rank3_snd he, rank3_thd he, hxy, hxz,
          hyz, hxy.symm, hxz.symm, hyz.symm]
    exact decisive_of_decides hX' hP hI hyz.symm hC hzy
  · -- 决定性联盟的超集仍是决定性联盟。
    intro C hC D hCD P a b hab hD
    exact hC P a b hab (hCD.trans hD)
  · -- 补集：`C` 中的选民取 `y z x ⋯`，其余的取 `x y z ⋯`。
    intro C
    let P : I → LO X := fun i => if i ∈ C then top3 e he y z x else top3 e he x y z
    -- 每个选民都认为 `y` 优于 `z`。
    have hyz' : (F P).rel y z := hP P y z (eq_univ_of_forall fun i => by
      by_cases hi : i ∈ C <;>
        simp [voters, P, hi, top3_rel_iff, rank3_fst, rank3_snd he, rank3_thd he, hxy, hxz,
          hyz, hxy.symm, hxz.symm, hyz.symm])
    rcases (F P).total y x hxy.symm with h | h
    · -- `y F(P) x`，`I_P(y, x) = C`。
      left
      refine decisive_of_decides hX' hP hI hxy.symm ?_ h
      ext i
      by_cases hi : i ∈ C <;>
        simp [voters, P, hi, top3_rel_iff, rank3_fst, rank3_snd he, rank3_thd he, hxy, hxz,
          hyz, hxy.symm, hxz.symm, hyz.symm]
    · -- `x F(P) y`，由传递性 `x F(P) z`，`I_P(x, z) = I \ C`。
      right
      refine decisive_of_decides hX' hP hI hxz ?_ ((F P).trans _ _ _ h hyz')
      ext i
      by_cases hi : i ∈ C <;>
        simp [voters, P, hi, top3_rel_iff, rank3_fst, rank3_snd he, rank3_thd he, hxy, hxz,
          hyz, hxy.symm, hxz.symm, hyz.symm]

/-- 定理 42.1 第 1 条：`𝒟_F` 作为 Mathlib 的超滤子，成员就是 `F` 的决定性联盟。 -/
noncomputable def decisiveUltrafilter [Nonempty I] [Finite X] (hX : AtLeastThree X)
    (hP : Pareto F) (hI : IIA F) : Ultrafilter I :=
  (isUltrafilterSets_decisive hX hP hI).toUltrafilter

/-- 定理 42.1 第 1 条：`decisiveUltrafilter` 的成员就是 `F` 的决定性联盟。 -/
theorem mem_decisiveUltrafilter [Nonempty I] [Finite X] (hX : AtLeastThree X) (hP : Pareto F)
    (hI : IIA F) (A : Set I) : A ∈ decisiveUltrafilter hX hP hI ↔ A ∈ decisive F :=
  Iff.rfl

/-- 定理 42.1 第 2 条：对每个偏好组合 `P` 和不同的 `x, y`，`x F(P) y` 当且仅当 `I_P(x, y) ∈ 𝒟_F`。 -/
theorem rel_iff_mem_decisive [Nonempty I] [Finite X] (hX : AtLeastThree X) (hP : Pareto F)
    (hI : IIA F) (P : I → LO X) {x y : X} (hxy : x ≠ y) :
    (F P).rel x y ↔ voters P x y ∈ decisive F := by
  refine ⟨fun h => ?_, fun h => h P x y hxy subset_rfl⟩
  -- 若 `I_P(x, y) ∉ 𝒟_F`，它的补集 `I_P(y, x)` 属于 `𝒟_F`，于是 `y F(P) x`。
  by_contra hn
  have hc : (voters P x y)ᶜ ∈ decisive F :=
    ((isUltrafilterSets_decisive hX hP hI).2 _).resolve_left hn
  rw [← voters_swap P hxy] at hc
  exact (F P).asymm h (hc P y x hxy.symm subset_rfl)

/-- 定理 42.1 第 3 条：`d` 是 `F` 的独裁者，当且仅当 `𝒟_F` 是由 `d` 生成的主超滤子，即 `𝒟_F`
的成员恰是含有 `d` 的子集。 -/
theorem isDictator_iff [Nonempty I] [Finite X] (hX : AtLeastThree X) (hP : Pareto F)
    (hI : IIA F) (d : I) : IsDictator F d ↔ ∀ A : Set I, A ∈ decisive F ↔ d ∈ A := by
  have hU := isUltrafilterSets_decisive hX hP hI
  -- 由定义，`d` 是独裁者当且仅当 `{d} ∈ 𝒟_F`。
  have hd : IsDictator F d ↔ ({d} : Set I) ∈ decisive F := by
    constructor
    · intro h P x y _ hsub
      exact h P x y (hsub rfl)
    · intro h P x y hP'
      have hxy : x ≠ y := fun hxy => (P d).irrefl x (hxy ▸ hP')
      exact h P x y hxy (singleton_subset_iff.2 hP')
  rw [hd]
  constructor
  · intro h A
    constructor
    · -- 不含 `d` 的 `A` 不属于 `𝒟_F`，否则 `A ∩ {d} = ∅` 属于它。
      intro hA
      by_contra hdA
      have h₀ := hU.1.2.2.1 A hA {d} h
      rw [inter_singleton_eq_empty.2 hdA] at h₀
      exact hU.1.2.1 h₀
    · -- 含 `d` 的集合是 `{d}` 的超集。
      intro hdA
      exact hU.1.2.2.2 {d} h A (singleton_subset_iff.2 hdA)
  · -- 反过来，这个主超滤子含有 `{d}`。
    intro h
    exact (h {d}).2 rfl

end Decisive

/-! ### 定理 42.2 -/

/-- 定理 42.2：由超滤子 `𝓤` 得到的社会福利函数 `F_𝓤`：`x F_𝓤(P) y` 当且仅当 `I_P(x, y) ∈ 𝓤`。
`F_𝓤(P)` 是严格线序：`I_P(x, x) = ∅ ∉ 𝓤`；`x ≠ y` 时 `I_P(x, y)` 与 `I_P(y, x)` 互为补集；
`I_P(x, y) ∩ I_P(y, z) ⊆ I_P(x, z)`。 -/
def swfOf (U : Ultrafilter I) : (I → LO X) → LO X := fun P =>
  { rel := fun x y => voters P x y ∈ U
    irrefl := fun x h => U.empty_notMem (voters_self P x ▸ h)
    trans := fun x y z h₁ h₂ =>
      Filter.mem_of_superset (Filter.inter_mem h₁ h₂) fun i hi => (P i).trans x y z hi.1 hi.2
    total := fun x y hxy => (U.mem_or_compl_mem (voters P x y)).imp_right fun h => by
      rw [voters_swap P hxy]; exact h }

/-- 定理 42.2：`F_𝓤` 满足 Pareto 条件，因为 `I ∈ 𝓤`。 -/
theorem swfOf_pareto (U : Ultrafilter I) : Pareto (swfOf (X := X) U) := by
  intro P x y h
  show voters P x y ∈ U
  rw [h]
  exact Filter.univ_mem

/-- 定理 42.2：`F_𝓤` 满足无关选项独立性，因为定义只用到 `I_P(x, y)`。 -/
theorem swfOf_iia (U : Ultrafilter I) : IIA (swfOf (X := X) U) := by
  intro P Q x y h
  show voters P x y ∈ U ↔ voters Q x y ∈ U
  rw [h]

set_option linter.unusedSimpArgs false in
/-- 定理 42.2：`𝒟_{F_𝓤} = 𝓤`。 -/
theorem decisive_swfOf [Finite X] (hX : AtLeastThree X) (U : Ultrafilter I) :
    decisive (swfOf (X := X) U) = {C | C ∈ U} := by
  classical
  ext C
  constructor
  · -- 设 `C` 是决定性联盟：`C` 中的选民取 `x y ⋯`，其余的取 `y x ⋯`，则 `C = I_P(x, y) ∈ 𝓤`。
    intro hC
    obtain ⟨e, he⟩ := exists_rank (X := X)
    obtain ⟨x, y, z, hxy, hxz, hyz⟩ := hX
    let P : I → LO X := fun i => if i ∈ C then top3 e he x y z else top3 e he y x z
    have h := hC P x y hxy fun i hi => by
      simp [voters, P, hi, top3_rel_iff, rank3_fst, rank3_snd he, hxy]
    have hP : voters P x y = C := by
      ext i
      by_cases hi : i ∈ C <;>
        simp [voters, P, hi, top3_rel_iff, rank3_fst, rank3_snd he, hxy, hxy.symm]
    show C ∈ U
    rw [← hP]
    exact h
  · -- 若 `C ∈ 𝓤` 且 `C ⊆ I_P(x, y)`，则 `I_P(x, y) ∈ 𝓤`。
    intro hC P x y _ hsub
    exact Filter.mem_of_superset hC hsub

section Bijection

variable [Nonempty I] [Finite X] (hX : AtLeastThree X)

/-- 定理 42.2：`F ↦ 𝒟_F` 之后再取 `𝓤 ↦ F_𝓤`，回到 `F`，即 `F_{𝒟_F} = F`。由定理 42.1 第 2 条。 -/
theorem swfOf_decisiveUltrafilter {F : (I → LO X) → LO X} (hP : Pareto F) (hI : IIA F) :
    swfOf (decisiveUltrafilter hX hP hI) = F := by
  funext P
  refine LO.ext (funext fun x => funext fun y => propext ?_)
  show voters P x y ∈ decisive F ↔ (F P).rel x y
  by_cases hxy : x = y
  · subst hxy
    rw [voters_self]
    exact iff_of_false (isUltrafilterSets_decisive hX hP hI).1.2.1 ((F P).irrefl x)
  · exact (rel_iff_mem_decisive hX hP hI P hxy).symm

/-- 定理 42.2：`𝓤 ↦ F_𝓤` 之后再取 `F ↦ 𝒟_F`，回到 `𝓤`，即 `𝒟_{F_𝓤} = 𝓤`。 -/
theorem decisiveUltrafilter_swfOf (U : Ultrafilter I) :
    decisiveUltrafilter hX (swfOf_pareto U) (swfOf_iia U) = U := by
  ext A
  rw [mem_decisiveUltrafilter, decisive_swfOf hX U]
  rfl

/-- 定理 42.2 的最后一句：`F` 有独裁者当且仅当 `𝒟_F` 是主超滤子（第 12 章的定义 12.1）。
由定理 42.1 第 3 条。 -/
theorem exists_dictator_iff_isPrincipal {F : (I → LO X) → LO X} (hP : Pareto F) (hI : IIA F) :
    (∃ d, IsDictator F d) ↔ Ch12.IsPrincipal (decisiveUltrafilter hX hP hI) := by
  simp only [Ch12.IsPrincipal, mem_decisiveUltrafilter, isDictator_iff hX hP hI]

end Bijection

/-! ### 定理 42.3 -/

/-- 定理 42.3（Arrow 不可能定理）：设 `I` 是非空有限集，`X` 是至少有三个元素的有限集，社会福利
函数 `F` 满足 Pareto 条件和无关选项独立性，则 `F` 有独裁者。由定理 42.1 第 1 条，`𝒟_F` 是有限集
`I` 上的超滤子；由定理 12.1 第 2 条，它是主超滤子；由定理 42.1 第 3 条，生成它的元素是独裁者。 -/
theorem arrow [Nonempty I] [Finite I] [Finite X] (hX : AtLeastThree X) {F : (I → LO X) → LO X}
    (hP : Pareto F) (hI : IIA F) : ∃ d, IsDictator F d :=
  (exists_dictator_iff_isPrincipal hX hP hI).2 (Ch12.isPrincipal_of_finite _)

/-! ### 定理 42.4，命题 42.1 -/

/-- 定理 42.4 和命题 42.1 的证明：`𝓤` 是非主超滤子时，`F_𝓤` 没有独裁者，否则
`𝓤 = 𝒟_{F_𝓤}` 是主超滤子。 -/
theorem not_dictator_swfOf [Nonempty I] [Finite X] (hX : AtLeastThree X) (U : Ultrafilter I)
    (hU : ¬ Ch12.IsPrincipal U) : ¬ ∃ d, IsDictator (swfOf (X := X) U) d := by
  rw [exists_dictator_iff_isPrincipal hX (swfOf_pareto U) (swfOf_iia U),
    decisiveUltrafilter_swfOf hX U]
  exact hU

/-- 定理 42.4（无穷多个选民时的非独裁规则）：设超滤子引理成立，`I` 是无穷集，`X` 是至少有
三个元素的有限集，则存在满足 Pareto 条件和无关选项独立性、没有独裁者的社会福利函数。
`I` 上的非主超滤子由第 12 章的定理 12.2 从假设得到。 -/
theorem exists_nondictatorial (hUL : UltrafilterLemma.{u}) (I : Type u) [Infinite I] [Finite X]
    (hX : AtLeastThree X) :
    ∃ F : (I → LO X) → LO X, Pareto F ∧ IIA F ∧ ¬ ∃ d, IsDictator F d := by
  -- 由定理 12.2，`I` 上有非主超滤子 `𝓤`。这是唯一用到假设的一步。
  obtain ⟨U, hU⟩ := Ch12.exists_nonprincipal hUL I
  exact ⟨swfOf U, swfOf_pareto U, swfOf_iia U, not_dictator_swfOf hX U hU⟩

/-- 命题 42.1（非独裁规则与非主超滤子）：设 `I` 非空，`X` 是至少有三个元素的有限集。则存在满足
Pareto 条件和无关选项独立性、没有独裁者的社会福利函数，当且仅当 `I` 上有非主超滤子。 -/
theorem exists_nondictatorial_iff [Nonempty I] [Finite X] (hX : AtLeastThree X) :
    (∃ F : (I → LO X) → LO X, Pareto F ∧ IIA F ∧ ¬ ∃ d, IsDictator F d) ↔
      ∃ U : Ultrafilter I, ¬ Ch12.IsPrincipal U := by
  constructor
  · -- 由定理 42.1，`𝒟_F` 是 `I` 上的超滤子，并且不是主超滤子。
    rintro ⟨F, hP, hI, hd⟩
    exact ⟨decisiveUltrafilter hX hP hI, fun h => hd ((exists_dictator_iff_isPrincipal hX hP hI).2 h)⟩
  · -- 反过来就是定理 42.4 的证明的后半。
    rintro ⟨U, hU⟩
    exact ⟨swfOf U, swfOf_pareto U, swfOf_iia U, not_dictator_swfOf hX U hU⟩

end AC.Ch42
