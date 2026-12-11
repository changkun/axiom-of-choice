import Mathlib.Order.Filter.CardinalInter
import AC.Ch07.Principles
import AC.Ch12.Ultrafilter
import AC.Ch23.Ulam

/-!
# 可测基数（第 23 章 23.2 节、23.3 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。Mathlib 的基数理论随处用到选择公理，
例如两个基数总可以比较。

正文的超滤子是 Mathlib 的 `Ultrafilter X`（第 12 章），非主超滤子写作 `¬ AC.Ch12.IsPrincipal 𝓤`。
基数 `κ` 作为集合，即小于 `κ` 的序数组成的集合，写成 `κ.ord.ToType`：Mathlib 中序型为 `κ` 的
良序集，它在 `κ` 所在的那一层类型中。

* 定义 23.1：`IsComplete κ 𝓤`，照正文用非零序数 `γ < κ` 为指标的序列写出。
  `isComplete_iff_cardinalInterFilter` 证明它就是 Mathlib 的 `CardinalInterFilter`；
  可数完备是 `IsComplete ℵ₁ 𝓤`，`isComplete_aleph_one_iff` 证明它就是对可数多个成员的交封闭。
* 命题 23.1：三条照正文证明。第 1 条中 `𝓤_μ` 对可数交封闭，引用 Mathlib 的可数次可加性
  `measure_iUnion_null`（正文把补集化成不相交的集合再用可数可加性）。
* 定义 23.2：`IsMeasurable κ`。
* 定理 23.3：照正文证明，搬运超滤子用 `Ultrafilter.map`。
* 定理 23.4：照正文证明。正文先证明小于 `κ` 的序数不属于 `𝓤`，这里对基数小于 `κ` 的集合证明
  （`notMem_of_mk_lt`）。正则基数是 Mathlib 的 `Cardinal.IsRegular`。
* 推论 23.1：照正文证明。不可达基数是 Mathlib 的 `Cardinal.IsInaccessible`。
* 定理 23.7：只有陈述 `InaccessiblesBelowMeasurable`。
-/

namespace AC.Ch23

universe u v

open Set Filter Cardinal Ordinal Function MeasureTheory
open AC.Ch12 (IsPrincipal)
open scoped ENNReal

variable {X : Type u} {Y : Type u}

/-! ### 定义 23.1 -/

/-- 定义 23.1：`X` 上的超滤子 `𝓤` 是 κ 完备的：对每个非零序数 `γ < κ` 和 `𝓤` 的成员组成的序列
`(A ξ)_{ξ<γ}`，交集属于 `𝓤`。序数 `γ` 的元素组成的集合写成 `γ.ToType`。
可数完备是 `IsComplete ℵ₁ 𝓤`。 -/
def IsComplete (κ : Cardinal.{u}) (𝓤 : Ultrafilter X) : Prop :=
  ∀ γ : Ordinal.{u}, γ ≠ 0 → γ < κ.ord → ∀ A : γ.ToType → Set X, (∀ ξ, A ξ ∈ 𝓤) → (⋂ ξ, A ξ) ∈ 𝓤

/-- 定义 23.1：κ 完备就是 Mathlib 的 `CardinalInterFilter 𝓤 κ`：少于 `κ` 个成员的交仍属于 `𝓤`。 -/
theorem isComplete_iff_cardinalInterFilter {κ : Cardinal.{u}} {𝓤 : Ultrafilter X} :
    IsComplete κ 𝓤 ↔ CardinalInterFilter (𝓤 : Filter X) κ := by
  constructor
  · intro h
    refine ⟨fun S hS hmem => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    -- 把 `S` 排成序型为 `|S|` 的序列。
    have hγ0 : (#S).ord ≠ 0 := by
      rw [Ne, ord_eq_zero, mk_eq_zero_iff, isEmpty_coe_sort]
      exact hne.ne_empty
    obtain ⟨e⟩ := Cardinal.eq.1 (mk_ord_toType #S)
    have := h _ hγ0 (ord_lt_ord.2 hS) (fun ξ => (e ξ : Set X)) fun ξ => hmem _ (e ξ).2
    have hS' : ⋂₀ S = ⋂ ξ, (e ξ : Set X) := by
      ext x
      simp only [mem_sInter, mem_iInter]
      exact ⟨fun hx ξ => hx _ (e ξ).2, fun hx s hs => by simpa using hx (e.symm ⟨s, hs⟩)⟩
    rw [hS']
    exact this
  · intro h γ _ hγκ A hA
    have hc : #γ.ToType < κ := by
      rw [mk_toType]
      exact lt_ord.1 hγκ
    exact (cardinal_iInter_mem hc).2 hA

/-- 定义 23.1：可数完备，即 ω₁ 完备，就是对可数多个成员的交封闭。 -/
theorem isComplete_aleph_one_iff {𝓤 : Ultrafilter X} :
    IsComplete ℵ₁ 𝓤 ↔ ∀ A : ℕ → Set X, (∀ n, A n ∈ 𝓤) → (⋂ n, A n) ∈ 𝓤 := by
  rw [isComplete_iff_cardinalInterFilter, cardinalInterFilter_aleph_one_iff]
  constructor
  · intro _ A hA
    exact countable_iInter_mem.2 hA
  · intro h
    refine ⟨fun S hS hmem => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨f, rfl⟩ := hS.exists_eq_range hne
    rw [sInter_range]
    exact h f fun n => hmem _ ⟨n, rfl⟩

/-! ### 关于超滤子的几个引理 -/

/-- 第 23 章所用：超滤子是主超滤子，当且仅当它含有某个单元素集（命题 23.1 第 3 条的证明）。 -/
theorem isPrincipal_iff_singleton_mem (𝓤 : Ultrafilter X) : IsPrincipal 𝓤 ↔ ∃ x, {x} ∈ 𝓤 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (hx {x}).2 rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, fun A => ⟨fun hA => ?_, fun ha => mem_of_superset hx (singleton_subset_iff.2 ha)⟩⟩
    by_contra ha
    have h₀ : A ∩ {x} ∈ 𝓤 := inter_mem hA hx
    rw [inter_singleton_eq_empty.2 ha] at h₀
    exact Ultrafilter.empty_notMem h₀

/-- 习题 23.4 和定理 23.3 的证明：κ 完备的超滤子沿映射 `h` 的像 `h_* 𝓤`（Mathlib 的
`Ultrafilter.map h 𝓤`，成员是原像属于 `𝓤` 的集合）仍是 κ 完备的。 -/
theorem IsComplete.map {κ : Cardinal.{u}} {𝓤 : Ultrafilter X} (h𝓤 : IsComplete κ 𝓤) (h : X → Y) :
    IsComplete κ (𝓤.map h) := by
  intro γ hγ hγκ A hA
  rw [Ultrafilter.mem_map, preimage_iInter]
  exact h𝓤 γ hγ hγκ _ fun ξ => Ultrafilter.mem_map.1 (hA ξ)

/-- 习题 23.4 和定理 23.3 的证明：`h_* 𝓤` 是主超滤子，当且仅当某个 `h⁻¹[{y}]` 属于 `𝓤`。 -/
theorem map_isPrincipal_iff (𝓤 : Ultrafilter X) (h : X → Y) :
    IsPrincipal (𝓤.map h) ↔ ∃ y, h ⁻¹' {y} ∈ 𝓤 := by
  rw [isPrincipal_iff_singleton_mem]
  simp only [Ultrafilter.mem_map]

/-- 定理 23.3 的证明：沿双射 `e` 搬运超滤子，非主和 κ 完备都保持不变。 -/
theorem exists_of_equiv {κ : Cardinal.{u}} (e : X ≃ Y)
    (h : ∃ 𝓤 : Ultrafilter X, ¬ IsPrincipal 𝓤 ∧ IsComplete κ 𝓤) :
    ∃ 𝓦 : Ultrafilter Y, ¬ IsPrincipal 𝓦 ∧ IsComplete κ 𝓦 := by
  obtain ⟨𝓤, hnp, hc⟩ := h
  refine ⟨𝓤.map e, fun hp => hnp ?_, hc.map e⟩
  obtain ⟨y, hy⟩ := (map_isPrincipal_iff 𝓤 e).1 hp
  rw [isPrincipal_iff_singleton_mem]
  refine ⟨e.symm y, ?_⟩
  convert hy using 1
  ext x
  simp [Equiv.eq_symm_apply]

/-- 定理 23.4 的证明的第一段：设 `𝓤` 是 κ 完备的非主超滤子，则基数小于 `κ` 的集合 `S` 不属于 `𝓤`。
`X \ S` 是少于 `κ` 个集合 `X \ {x}`（`x ∈ S`）的交，它们都属于 `𝓤`。 -/
theorem notMem_of_mk_lt {κ : Cardinal.{u}} {𝓤 : Ultrafilter X} (hc : IsComplete κ 𝓤)
    (hnp : ¬ IsPrincipal 𝓤) {S : Set X} (hS : #S < κ) : S ∉ 𝓤 := by
  have := isComplete_iff_cardinalInterFilter.1 hc
  have hsing : ∀ x : S, ({(x : X)}ᶜ : Set X) ∈ 𝓤 := fun x =>
    Ultrafilter.compl_mem_iff_notMem.2 fun hx => hnp ((isPrincipal_iff_singleton_mem 𝓤).2 ⟨x, hx⟩)
  have hSc : Sᶜ ∈ 𝓤 := by
    have := (cardinal_iInter_mem (l := (𝓤 : Filter X)) hS).2 hsing
    have hS' : Sᶜ = ⋂ x : S, ({(x : X)}ᶜ : Set X) := by
      ext y
      simp only [mem_compl_iff, mem_iInter, mem_singleton_iff, Subtype.forall]
      exact ⟨fun h x hx hyx => h (hyx ▸ hx), fun h hy => h y hy rfl⟩
    rw [hS']
    exact this
  exact Ultrafilter.compl_mem_iff_notMem.1 hSc

/-- 定理 23.3 的证明：可数集上没有可数完备的非主超滤子。 -/
theorem isPrincipal_of_countable [Countable X] {𝓤 : Ultrafilter X} (hc : IsComplete ℵ₁ 𝓤) :
    IsPrincipal 𝓤 := by
  by_contra hnp
  refine notMem_of_mk_lt hc hnp ?_ univ_mem
  rw [mk_univ, lt_aleph_one_iff]
  exact mk_le_aleph0

/-! ### 命题 23.1 -/

/-- 命题 23.1 第 1 条：设 `μ` 只取 `0` 和 `1` 两个值，并且满足 (M1)。则有 `X` 上可数完备的超滤子
`𝓤`，它的成员恰好是测度为 `1` 的集合，即 `𝓤_μ`。 -/
theorem exists_ultrafilter_of_twoValued {μ : Set X → ℝ≥0∞} (hμ : IsProbabilityOnAll μ)
    (h01 : ∀ A, μ A = 0 ∨ μ A = 1) :
    ∃ 𝓤 : Ultrafilter X, (∀ A, A ∈ 𝓤 ↔ μ A = 1) ∧ IsComplete ℵ₁ 𝓤 := by
  let _ : MeasurableSpace X := ⊤
  let m := hμ.toMeasure
  have : IsProbabilityMeasure m := hμ.isProbabilityMeasure
  have hm : ∀ s, m s = μ s := hμ.toMeasure_apply
  -- `μ A = 1` 当且仅当 `μ (X \ A) = 0`。
  have hcompl : ∀ A, μ A = 1 ↔ μ Aᶜ = 0 := by
    intro A
    rw [← hm, ← hm, prob_compl_eq_zero_iff (MeasurableSpace.measurableSet_top)]
  -- `𝓤_μ` 对可数交封闭：`X \ ⋂ B n` 是测度为 `0` 的集合 `X \ B n` 之并。
  have hcount : ∀ B : ℕ → Set X, (∀ n, μ (B n) = 1) → μ (⋂ n, B n) = 1 := by
    intro B hB
    rw [hcompl, compl_iInter, ← hm]
    exact measure_iUnion_null fun n => (hm _).trans ((hcompl _).1 (hB n))
  have hU : Ch07.IsUltrafilterSets {A : Set X | μ A = 1} := by
    refine ⟨⟨hμ.2, ?_, ?_, ?_⟩, ?_⟩
    · -- `∅ ∉ 𝓤_μ`。
      simp only [mem_ofPred_eq, hμ.1.1]
      exact zero_ne_one
    · -- 两个集合的交：取序列只含这两个集合。
      intro A hA B hB
      have := hcount (fun n => if n = 0 then A else B) fun n => by split_ifs <;> assumption
      have hAB : A ∩ B = ⋂ n : ℕ, if n = 0 then A else B := by
        ext x
        simp only [mem_inter_iff, mem_iInter]
        exact ⟨fun ⟨ha, hb⟩ n => by split_ifs <;> assumption, fun h => ⟨by simpa using h 0,
          by simpa using h 1⟩⟩
      show μ (A ∩ B) = 1
      rw [hAB]
      exact this
    · -- 对超集封闭：由单调性。
      intro A hA B hAB
      exact le_antisymm (hμ.le_one B) (hA ▸ hμ.mono hAB)
    · -- `A` 与 `X \ A` 恰有一个测度为 `1`。
      intro A
      rcases h01 A with h | h
      · exact Or.inr ((hcompl Aᶜ).2 (by rwa [compl_compl]))
      · exact Or.inl h
  refine ⟨hU.toUltrafilter, fun A => hU.mem_toUltrafilter A, ?_⟩
  rw [isComplete_aleph_one_iff]
  intro B hB
  exact (hU.mem_toUltrafilter _).2 (hcount B fun n => (hU.mem_toUltrafilter _).1 (hB n))

open Classical in
/-- 命题 23.1 第 2 条：设 `𝓤` 是 `X` 上可数完备的超滤子，`μ_𝓤(A)` 在 `A ∈ 𝓤` 时为 `1`，否则为 `0`。
则 `μ_𝓤` 满足 (M1)，并且测度为 `1` 的集合恰好是 `𝓤` 的成员。 -/
theorem twoValued_of_ultrafilter {𝓤 : Ultrafilter X} (hc : IsComplete ℵ₁ 𝓤) :
    IsProbabilityOnAll (fun A => if A ∈ 𝓤 then (1 : ℝ≥0∞) else 0) ∧
      ∀ A, A ∈ 𝓤 ↔ (if A ∈ 𝓤 then (1 : ℝ≥0∞) else 0) = 1 := by
  refine ⟨⟨⟨by simp, fun E _ hd => ?_⟩, by simp [show (univ : Set X) ∈ 𝓤 from univ_mem]⟩,
    fun A => by split_ifs with h <;> simp [h]⟩
  by_cases hm : ∃ m, E m ∈ 𝓤
  · -- 某个 `E m ∈ 𝓤`：其余的 `E n` 包含于 `X \ E m`，不属于 `𝓤`，并集属于 `𝓤`。
    obtain ⟨m, hm⟩ := hm
    have hother : ∀ n, n ≠ m → E n ∉ 𝓤 := fun n hn hEn =>
      Ultrafilter.empty_notMem (by
        rw [← (hd hn).inter_eq]
        exact inter_mem hEn hm)
    have hU : (⋃ n, E n) ∈ 𝓤 := mem_of_superset hm (subset_iUnion E m)
    show (if (⋃ n, E n) ∈ 𝓤 then (1 : ℝ≥0∞) else 0) = ∑' n, (if E n ∈ 𝓤 then (1 : ℝ≥0∞) else 0)
    rw [tsum_eq_single m fun n hn => by simp [hother n hn]]
    simp [hU, hm]
  · -- 每个 `E n` 都不属于 `𝓤`：由可数完备，`X \ ⋃ E n = ⋂ (X \ E n)` 属于 `𝓤`。
    push Not at hm
    have hU : (⋃ n, E n) ∉ 𝓤 := by
      rw [← Ultrafilter.compl_mem_iff_notMem, compl_iUnion]
      exact isComplete_aleph_one_iff.1 hc _ fun n => Ultrafilter.compl_mem_iff_notMem.2 (hm n)
    simp [hU, hm]

/-- 命题 23.1 第 3 条：对第 1 条中的 `μ` 和 `𝓤_μ`，`μ` 满足 (M2) 当且仅当 `𝓤_μ` 不是主超滤子。 -/
theorem nonprincipal_iff_of_twoValued {μ : Set X → ℝ≥0∞} (h01 : ∀ A, μ A = 0 ∨ μ A = 1)
    {𝓤 : Ultrafilter X} (h𝓤 : ∀ A, A ∈ 𝓤 ↔ μ A = 1) :
    (∀ x, μ {x} = 0) ↔ ¬ IsPrincipal 𝓤 := by
  rw [isPrincipal_iff_singleton_mem, not_exists]
  refine forall_congr' fun x => ?_
  rw [h𝓤]
  rcases h01 {x} with h | h <;> simp [h]

/-! ### 定义 23.2 -/

/-- 定义 23.2：不可数基数 `κ` 是可测基数：在 `κ`（写成 `κ.ord.ToType`）上有 κ 完备的非主超滤子。 -/
def IsMeasurable (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ ∃ 𝓤 : Ultrafilter κ.ord.ToType, ¬ IsPrincipal 𝓤 ∧ IsComplete κ 𝓤

/-! ### 定理 23.3 -/

/-- 定理 23.3：设某个集合 `X` 上有可数完备的非主超滤子。则在其上有可数完备非主超滤子的基数中有
最小的一个 `κ`，`κ ≤ |X|`，并且 `κ` 是可测基数。 -/
theorem exists_least_measurable (h : ∃ 𝓤 : Ultrafilter X, ¬ IsPrincipal 𝓤 ∧ IsComplete ℵ₁ 𝓤) :
    ∃ κ : Cardinal.{u},
      IsLeast {c : Cardinal.{u} | ∃ 𝓤 : Ultrafilter c.ord.ToType, ¬ IsPrincipal 𝓤 ∧ IsComplete ℵ₁ 𝓤}
        κ ∧ κ ≤ #X ∧ IsMeasurable κ := by
  set S := {c : Cardinal.{u} | ∃ 𝓤 : Ultrafilter c.ord.ToType, ¬ IsPrincipal 𝓤 ∧ IsComplete ℵ₁ 𝓤}
  -- `X` 与基数 `|X|` 等势，把超滤子搬到 `|X|` 上。
  have hX : #X ∈ S := exists_of_equiv (Cardinal.eq.1 (mk_ord_toType #X).symm).some h
  have hmin : sInf S ∈ S := csInf_mem ⟨_, hX⟩
  have hleast : IsLeast S (sInf S) := ⟨hmin, fun c hc => csInf_le' hc⟩
  refine ⟨sInf S, hleast, hleast.2 hX, ?_⟩
  set κ := sInf S
  obtain ⟨𝓤, hnp, hcc⟩ := hmin
  -- `κ` 不可数：可数集上没有可数完备的非主超滤子。
  have hκ : ℵ₀ < κ := by
    by_contra hle
    rw [not_lt, ← mk_ord_toType κ, mk_le_aleph0_iff] at hle
    exact hnp (isPrincipal_of_countable hcc)
  refine ⟨hκ, 𝓤, hnp, ?_⟩
  -- `𝓤` 是 κ 完备的。假设不然，有 `γ < κ` 和 `𝓤` 的成员 `(A ξ)_{ξ<γ}`，交集不属于 `𝓤`。
  by_contra hnc
  simp only [IsComplete, not_forall] at hnc
  obtain ⟨γ, hγ0, hγκ, A, hA, hAn⟩ := hnc
  have : Nonempty γ.ToType := nonempty_toType_iff.2 hγ0
  -- `B = κ \ ⋂ A ξ ∈ 𝓤`。对 `α ∈ B`，`h α` 是使 `α ∉ A ξ` 的最小的 `ξ`；`B` 以外随意取值。
  let B : Set κ.ord.ToType := (⋂ ξ, A ξ)ᶜ
  have hB : B ∈ 𝓤 := Ultrafilter.compl_mem_iff_notMem.2 hAn
  classical
  let h : κ.ord.ToType → γ.ToType := fun α =>
    if hα : ∃ ξ, α ∉ A ξ then wellFounded_lt.min {ξ | α ∉ A ξ} hα else Classical.arbitrary _
  have hh : ∀ α ∈ B, α ∉ A (h α) := by
    intro α hα
    have hα' : ∃ ξ, α ∉ A ξ := by simpa [B] using hα
    simp only [h, hα', dite_true]
    exact wellFounded_lt.min_mem {ξ | α ∉ A ξ} hα'
  -- `𝓦 = h_* 𝓤` 是 `γ` 上可数完备的超滤子，并且不是主超滤子：`h⁻¹[{ξ}] ⊆ (κ \ A ξ) ∪ (κ \ B)`。
  have hW : ¬ IsPrincipal (𝓤.map h) := by
    rw [map_isPrincipal_iff]
    rintro ⟨ξ, hξ⟩
    have hsub : h ⁻¹' {ξ} ⊆ (A ξ ∩ B)ᶜ := by
      rintro α rfl ⟨hαA, hαB⟩
      exact hh α hαB hαA
    exact Ultrafilter.compl_mem_iff_notMem.1 (mem_of_superset hξ hsub)
      (inter_mem (hA ξ) hB)
  -- 把 `𝓦` 搬到基数 `|γ| < κ` 上，与 `κ` 的最小性矛盾。
  have hγS : γ.card ∈ S := by
    refine exists_of_equiv ?_ ⟨𝓤.map h, hW, hcc.map h⟩
    exact (Cardinal.eq.1 (by rw [mk_toType, mk_ord_toType])).some
  exact absurd (hleast.2 hγS) (not_le.2 (lt_ord.1 hγκ))

/-! ### 定理 23.4 -/

/-- 定理 23.4 的证明所用：`κ` 无穷时，序型为 `κ` 的良序集中每个元素及其之前的元素少于 `κ` 个。 -/
theorem mk_Iic_lt {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (x : κ.ord.ToType) : #(Iic x) < κ := by
  have h1 : #(Iio x) < κ := by simpa using Cardinal.mk_Iio_lt x
  rw [← Iio_union_right]
  refine (mk_union_le _ _).trans_lt (add_lt_of_lt hκ h1 ?_)
  rw [mk_singleton]
  exact one_lt_aleph0.trans_le hκ

/-- 定理 23.4 第 1 条：可测基数是正则基数（Mathlib 的 `Cardinal.IsRegular`：`κ` 无穷，并且 `κ` 的
共尾度等于 `κ`）。假设 `κ` 有基数小于 `κ` 的共尾子集 `s`，各个 `κ \ (β + 1)`（`β ∈ s`）都属于 `𝓤`，
它们的交是空集。 -/
theorem IsMeasurable.isRegular {κ : Cardinal.{u}} (hκ : IsMeasurable κ) : κ.IsRegular := by
  obtain ⟨hκ0, 𝓤, hnp, hc⟩ := hκ
  refine ⟨hκ0.le, ?_⟩
  rw [← cof_toType, Order.le_cof_iff]
  intro s hs
  by_contra hlt
  rw [not_le] at hlt
  have := isComplete_iff_cardinalInterFilter.1 hc
  -- 每个 `κ \ (β + 1)` 属于 `𝓤`。
  have hmem : ∀ β : s, (Iic (β : κ.ord.ToType))ᶜ ∈ 𝓤 := fun β =>
    Ultrafilter.compl_mem_iff_notMem.2 (notMem_of_mk_lt hc hnp (mk_Iic_lt hκ0.le β))
  have h0 := (cardinal_iInter_mem (l := (𝓤 : Filter κ.ord.ToType)) hlt).2 hmem
  -- 它们的交是空集，因为 `s` 共尾。
  have hempty : (⋂ β : s, (Iic (β : κ.ord.ToType))ᶜ) = ∅ := by
    ext y
    simp only [mem_iInter, mem_compl_iff, mem_Iic, mem_empty_iff_false, iff_false, not_forall,
      not_not]
    obtain ⟨β, hβ, hy⟩ := hs y
    exact ⟨⟨β, hβ⟩, hy⟩
  rw [hempty] at h0
  exact Ultrafilter.empty_notMem h0

/-- 定理 23.4 第 2 条：设 `κ` 是可测基数，`α < κ` 是序数。则不存在从 `κ` 到 `𝒫(α)` 的单射。
对每个 `ξ < α`，`{β | ξ ∈ g β}` 与它的补集恰有一个属于 `𝓤`，记为 `C ξ`；`C = ⋂ C ξ` 属于 `𝓤`，
而 `g` 在 `C` 上是常值，所以 `C` 至多一个元素。 -/
theorem IsMeasurable.isEmpty_embedding {κ : Cardinal.{u}} (hκ : IsMeasurable κ) {α : Ordinal.{u}}
    (hα : α < κ.ord) : IsEmpty (κ.ord.ToType ↪ Set α.ToType) := by
  obtain ⟨_, 𝓤, hnp, hc⟩ := hκ
  refine ⟨fun g => ?_⟩
  have := isComplete_iff_cardinalInterFilter.1 hc
  classical
  let C : α.ToType → Set κ.ord.ToType := fun ξ =>
    if {β | ξ ∈ g β} ∈ 𝓤 then {β | ξ ∈ g β} else {β | ξ ∈ g β}ᶜ
  have hC : ∀ ξ, C ξ ∈ 𝓤 := by
    intro ξ
    simp only [C]
    split_ifs with h
    · exact h
    · exact Ultrafilter.compl_mem_iff_notMem.2 h
  have hα' : #α.ToType < κ := by
    rw [mk_toType]
    exact lt_ord.1 hα
  have hCmem := (cardinal_iInter_mem (l := (𝓤 : Filter κ.ord.ToType)) hα').2 hC
  -- `C` 中任意两个元素在 `g` 下的像相同，所以相等。
  have hsub : (⋂ ξ, C ξ).Subsingleton := by
    intro β hβ β' hβ'
    refine g.injective (Set.ext fun ξ => ?_)
    have h1 := mem_iInter.1 hβ ξ
    have h2 := mem_iInter.1 hβ' ξ
    simp only [C] at h1 h2
    split_ifs at h1 h2
    · exact iff_of_true h1 h2
    · exact iff_of_false h1 h2
  -- 至多一个元素的集合不属于非主超滤子。
  rcases hsub.eq_empty_or_singleton with h | ⟨β, h⟩
  · rw [h] at hCmem
    exact Ultrafilter.empty_notMem hCmem
  · rw [h] at hCmem
    exact hnp ((isPrincipal_iff_singleton_mem 𝓤).2 ⟨β, hCmem⟩)

/-! ### 推论 23.1 -/

/-- 推论 23.1：每个可测基数都是不可达基数（Mathlib 的 `Cardinal.IsInaccessible`：不可数、正则、
强极限，强极限指对每个 `λ < κ` 都有 `2 ^ λ < κ`）。若 `2 ^ λ ≥ κ`，就有从 `κ` 到 `𝒫(λ)` 的单射，
与定理 23.4 第 2 条矛盾。 -/
theorem IsMeasurable.isInaccessible {κ : Cardinal.{u}} (hκ : IsMeasurable κ) : κ.IsInaccessible := by
  refine isInaccessible_def.2 ⟨hκ.1, hκ.isRegular, ⟨(aleph0_pos.trans hκ.1).ne', fun c hc => ?_⟩⟩
  by_contra hle
  rw [not_lt] at hle
  -- `2 ^ λ` 是 `𝒫(λ)` 的基数；两个基数可以比较，`κ ≤ 2 ^ λ` 给出单射。
  rw [← mk_ord_toType κ, ← mk_ord_toType c, ← mk_set] at hle
  obtain ⟨g⟩ := hle
  exact (hκ.isEmpty_embedding (ord_lt_ord.2 hc)).false g

/-! ### 定理 23.7 -/

/-- 定理 23.7 的陈述：设 `κ` 是可测基数，则小于 `κ` 的不可达基数组成的集合与 `κ` 等势。这个集合在
高一层的类型中，`Cardinal.lift` 把 `κ` 提升到那一层。只有陈述，没有证明。 -/
def InaccessiblesBelowMeasurable : Prop :=
  ∀ κ : Cardinal.{u}, IsMeasurable κ →
    #{c : Cardinal.{u} // c < κ ∧ c.IsInaccessible} = Cardinal.lift.{u + 1} κ

end AC.Ch23
