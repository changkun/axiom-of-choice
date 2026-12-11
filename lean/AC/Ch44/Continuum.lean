import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Set.Finite.List
import AC.Ch44.Defs

/-!
# 压缩、EMX 可学习性与连续统（定理 44.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 定理 44.2 说"下面两条是 ZFC 的定理"。这里读作关于 Lean 的类型的命题：集合是 `Type u` 中的类型，基数是
  Mathlib 的 `Cardinal`，`ℵ_k` 是 `ℵ_ k`，`2^{ℵ₀}` 是 `𝔠`；在 Lean 中选择公理成立。这不是 ZFC 中的可证性。
* 第 1 条前一半：照 Ben-David 等人的 Theorem 4 对 `k` 归纳，为所有前段同时取定方案用 Lean 的选择公理。
* 第 1 条后一半：照他们的 Theorem 5 和 Lemma 2，关键一步是 `exists_scheme_of_lt`，再对 `k` 归纳。
  两半都不要求 `X` 无穷。
* 第 2 条：只有陈述 `EMXIffAleph`。
-/

namespace AC.Ch44

open Set Cardinal Ordinal

universe u

/-- 定理 44.2 第 1 条前一半：设 `k` 是自然数，`|X| ≤ ℵ_k`，则 `[X]^{<ω}` 有大小为 `k + 1` 的单调压缩方案。
对 `k` 归纳。`k = 0` 时取单射 `f : X → ℕ`，非空的 `S` 压缩成 `f` 值最大的点 `x`，`ρ((x)) = {y | f(y) ≤ f(x)}`。
归纳步把 `X` 单射进 `ω_{k+1}`，每个前段 `{y | g(y) < g(x)}` 的大小不超过 `ℵ_k`，由归纳假设有大小为 `k + 1` 的方案；
同时为所有前段取定方案用的是 Lean 的选择公理（`choose`）。Alice 先交出 `S` 中 `g` 值最大的点 `x`，再用 `x`
前面那一段的方案压缩其余的点；Bob 由序列的第一项 `x` 知道用哪个方案还原。陈述不要求 `X` 无穷。 -/
theorem scheme_of_le_aleph (k : ℕ) :
    ∀ X : Type u, #X ≤ ℵ_ (k : Ordinal) → ∃ ρ : List X → Set X, IsMonotoneScheme (k + 1) ρ := by
  induction k with
  | zero =>
    intro X hX
    rw [Nat.cast_zero, aleph_zero, mk_le_aleph0_iff] at hX
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat X
    refine ⟨fun σ => match σ with
      | [x] => {y | f y ≤ f x}
      | _ => ∅, fun σ _ => ?_, fun S => ?_⟩
    · rcases σ with _ | ⟨x, _ | ⟨y, σ⟩⟩
      · simp
      · exact (finite_Iic (f x)).preimage hf.injOn
      · simp
    · rcases S.eq_empty_or_nonempty with rfl | hS
      · exact ⟨[], by simp, by simp, by simp⟩
      obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image S f hS
      exact ⟨[x], by simp, by simpa using hx, fun y hy => hmax y hy⟩
  | succ k ih =>
    intro X hX
    classical
    -- `X` 单射进 `ω_{k+1}`。
    obtain ⟨g⟩ : Nonempty (X ↪ (ℵ_ ((k + 1 : ℕ) : Ordinal)).ord.ToType) := by
      rw [← Cardinal.le_def, Cardinal.mk_ord_toType]
      exact hX
    -- 每个前段的大小不超过 `ℵ_k`。
    have hseg : ∀ x : X, #{y : X // g y < g x} ≤ ℵ_ (k : Ordinal) := by
      intro x
      have h1 : #{y : X // g y < g x} ≤ #(Iio (g x)) :=
        Cardinal.mk_le_of_injective (f := fun y => (⟨g y.1, y.2⟩ : Iio (g x)))
          fun a b h => Subtype.ext (g.injective (congrArg Subtype.val h))
      have h2 : #(Iio (g x)) < ℵ_ ((k + 1 : ℕ) : Ordinal) := by
        simpa using Cardinal.mk_Iio_lt (g x)
      have h3 : ℵ_ ((k + 1 : ℕ) : Ordinal) = Order.succ (ℵ_ (k : Ordinal)) := by
        rw [Cardinal.succ_aleph]; push_cast; rfl
      exact Order.lt_succ_iff.1 (h3 ▸ h1.trans_lt h2)
    -- 同时为所有前段取定大小为 `k + 1` 的方案。
    choose ρx hρx using fun x => ih {y : X // g y < g x} (hseg x)
    -- 把 `X` 的元素组成的序列限制到 `x` 前面那一段。
    let res : (x : X) → List X → List {y : X // g y < g x} := fun x τ =>
      τ.filterMap fun a => if h : g a < g x then some ⟨a, h⟩ else none
    have hres : ∀ x (τ : List {y : X // g y < g x}), res x (τ.map Subtype.val) = τ := by
      intro x τ
      simp only [res, List.filterMap_map]
      have : ((fun a => if h : g a < g x then some (⟨a, h⟩ : {y : X // g y < g x}) else none) ∘
          Subtype.val) = some := by
        funext b
        simp [b.2]
      rw [this, List.filterMap_some]
    refine ⟨fun σ => match σ with
      | [] => ∅
      | x :: τ => insert x (Subtype.val '' ρx x (res x τ)), fun σ hσ => ?_, fun S => ?_⟩
    · rcases σ with _ | ⟨x, τ⟩
      · simp
      · have hlen : (res x τ).length ≤ k + 1 := by
          have := List.length_filterMap_le (fun a => if h : g a < g x then
            some (⟨a, h⟩ : {y : X // g y < g x}) else none) τ
          simp only [List.length_cons] at hσ
          simp only [res]
          omega
        exact (((hρx x).1 _ hlen).image _).insert x
    · rcases S.eq_empty_or_nonempty with rfl | hS
      · exact ⟨[], by simp, by simp, by simp⟩
      -- `x` 是 `S` 中 `g` 值最大的点，其余的点在 `x` 前面那一段中压缩。
      obtain ⟨x, hxS, hmax⟩ := Finset.exists_max_image S g hS
      obtain ⟨τ, hτlen, hτS, hτsub⟩ := (hρx x).2 (S.subtype fun y => g y < g x)
      refine ⟨x :: τ.map Subtype.val, by simp; omega, ?_, fun w hw => ?_⟩
      · intro a ha
        simp only [List.mem_cons, List.mem_map] at ha
        rcases ha with rfl | ⟨b, hb, rfl⟩
        · exact hxS
        · exact Finset.mem_subtype.1 (hτS b hb)
      · show w ∈ insert x (Subtype.val '' ρx x (res x (τ.map Subtype.val)))
        rw [hres]
        by_cases hwx : w = x
        · exact Or.inl hwx
        · have hlt : g w < g x :=
            lt_of_le_of_ne (hmax w hw) fun h => hwx (g.injective h)
          exact Or.inr ⟨⟨w, hlt⟩, hτsub (Finset.mem_subtype.2 hw), rfl⟩

section Descent

variable {Z : Type u}

/-- 定理 44.2 第 1 条后一半的证明所用：元素都属于 `P` 的序列来自 `P` 的元素组成的序列。 -/
theorem exists_list_lift {P : Set Z} : ∀ σ : List Z, (∀ a ∈ σ, a ∈ P) →
    ∃ τ : List P, τ.map Subtype.val = σ
  | [], _ => ⟨[], rfl⟩
  | a :: σ, h => by
    obtain ⟨τ, hτ⟩ := exists_list_lift σ fun b hb => h b (List.mem_cons_of_mem a hb)
    exact ⟨⟨a, h a List.mem_cons_self⟩ :: τ, by simp [hτ]⟩

/-- 定理 44.2 第 1 条后一半的证明所用：元素都属于有限集 `F`、长度不超过 `n` 的序列只有有限多个。 -/
theorem finite_lists {F : Set Z} (hF : F.Finite) (n : ℕ) :
    {σ : List Z | σ.length ≤ n ∧ ∀ a ∈ σ, a ∈ F}.Finite := by
  have : Finite F := hF.to_subtype
  refine ((List.finite_length_le F n).image (List.map Subtype.val)).subset fun σ ⟨hlen, hσ⟩ => ?_
  obtain ⟨τ, rfl⟩ := exists_list_lift σ hσ
  exact ⟨τ, by simpa using hlen, rfl⟩

/-- 定理 44.2 第 1 条后一半的关键一步：设 `P ⊆ Z` 无穷，`|P| < |Z|`，`ρ` 是 `[Z]^{<ω}` 的 `(j + 2) → (j + 1)`
方案。则 `[P]^{<ω}` 有 `(j + 1) → j` 方案。`P` 的元素组成的、长度不超过 `j + 1` 的序列的 `ρ` 值之并 `Y` 不比 `P`
大（Mathlib 的 `Cardinal.mk_iUnion_le` 和 `Cardinal.mk_list_eq_mk`），于是有 `x ∉ Y`；`P` 的子集添上 `x` 以后，
压缩所得的序列必须含有 `x`，去掉 `x` 就得到 `P` 的方案。Bob 不知道 `x` 在序列中的位置，所以把可能的序列都试一遍。 -/
theorem exists_scheme_of_lt {P : Set Z} [Infinite P] (hlt : #P < #Z) (j : ℕ) (ρ : List Z → Set Z)
    (hρ : IsScheme (j + 2) (j + 1) ρ) : ∃ ρ' : List P → Set P, IsScheme (j + 1) j ρ' := by
  classical
  -- `Y`：`P` 的元素组成的、长度不超过 `j + 1` 的序列的 `ρ` 值之并。
  set Y : Set Z := ⋃ τ : {τ : List P // τ.length ≤ j + 1}, ρ (τ.1.map Subtype.val) with hYdef
  have hY : #Y ≤ #P := by
    calc #Y ≤ #{τ : List P // τ.length ≤ j + 1} *
          ⨆ τ : {τ : List P // τ.length ≤ j + 1}, #(ρ (τ.1.map Subtype.val)) := mk_iUnion_le _
      _ ≤ #P * ℵ₀ := by
          refine mul_le_mul' ((mk_subtype_le _).trans (mk_list_eq_mk P).le) ?_
          refine ciSup_le' fun τ => (hρ.1 _ ?_).lt_aleph0.le
          simpa using τ.2
      _ = #P := mul_aleph0_eq (aleph0_le_mk P)
  -- `|Y| < |Z|`，取 `x ∉ Y`。
  obtain ⟨x, hx⟩ : ∃ x, x ∉ Y := by
    by_contra h
    push Not at h
    have : #Z ≤ #Y := mk_le_of_injective (f := fun z => (⟨z, h z⟩ : Y))
      fun a b hab => congrArg Subtype.val hab
    exact absurd (this.trans hY) (not_le.2 hlt)
  -- `L(τ)`：去掉 `x` 以后是 `τ` 的、长度不超过 `j + 1` 的序列。
  let L : List P → Set (List Z) := fun τ =>
    {σ | σ.length ≤ j + 1 ∧ (∀ a ∈ σ, a ∈ insert x {b | b ∈ τ.map Subtype.val}) ∧
      σ.filter (· ≠ x) = τ.map Subtype.val}
  have hL : ∀ τ, (L τ).Finite := fun τ =>
    (finite_lists ((List.finite_toSet _).insert x) (j + 1)).subset fun σ hσ => ⟨hσ.1, hσ.2.1⟩
  refine ⟨fun τ => Subtype.val ⁻¹' ⋃ σ ∈ L τ, ρ σ, fun τ _ => ?_, fun S hS => ?_⟩
  · exact ((hL τ).biUnion fun σ hσ => hρ.1 σ hσ.1).preimage Subtype.val_injective.injOn
  -- `S ∪ {x}` 至多有 `j + 2` 个元素。
  set S' : Finset Z := insert x (S.map (Function.Embedding.subtype _)) with hS'def
  have hcard : S'.card ≤ j + 2 := (Finset.card_insert_le _ _).trans (by simpa using hS)
  obtain ⟨σ, hlen, hσS, hsub⟩ := hρ.2 S' hcard
  -- 压缩所得的序列含有 `x`，否则它的元素都属于 `P`，`ρ(σ) ⊆ Y`，而 `x ∈ ρ(σ)`。
  have hxσ : x ∈ σ := by
    by_contra hxσ
    have hP : ∀ a ∈ σ, a ∈ P := by
      intro a ha
      have := hσS a ha
      rw [hS'def, Finset.mem_insert] at this
      rcases this with rfl | h
      · exact absurd ha hxσ
      · obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 h
        exact b.2
    obtain ⟨τ, rfl⟩ := exists_list_lift σ hP
    exact hx (mem_iUnion.2 ⟨⟨τ, by simpa using hlen⟩, hsub (by simp [hS'def])⟩)
  -- 去掉 `x`，得到 `P` 的元素组成的序列 `τ`。
  have hfP : ∀ a ∈ σ.filter (· ≠ x), a ∈ P := by
    intro a ha
    rw [List.mem_filter] at ha
    have := hσS a ha.1
    rw [hS'def, Finset.mem_insert] at this
    rcases this with h | h
    · exact absurd h (by simpa using ha.2)
    · obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 h
      exact b.2
  obtain ⟨τ, hτ⟩ := exists_list_lift _ hfP
  refine ⟨τ, ?_, fun b hb => ?_, fun b hb => ?_⟩
  · -- `τ` 比 `σ` 短。
    have h1 : τ.length = (σ.filter (· ≠ x)).length := by rw [← hτ, List.length_map]
    have h2 : (σ.filter (· ≠ x)).length < σ.length :=
      List.length_filter_lt_length_iff_exists.2 ⟨x, hxσ, by simp⟩
    omega
  · -- `τ` 的元素属于 `S`。
    have hmem : (b : Z) ∈ σ.filter (· ≠ x) := by rw [← hτ]; exact List.mem_map_of_mem hb
    rw [List.mem_filter] at hmem
    have := hσS _ hmem.1
    rw [hS'def, Finset.mem_insert] at this
    rcases this with h | h
    · exact absurd h (by simpa using hmem.2)
    · obtain ⟨c, hc, hcb⟩ := Finset.mem_map.1 h
      rwa [show c = b from Subtype.ext hcb] at hc
  · -- `S ⊆ ρ'(τ)`：`σ ∈ L(τ)`，`S ⊆ ρ(σ)`。
    refine mem_iUnion₂.2 ⟨σ, ⟨hlen, fun a ha => ?_, hτ.symm⟩, hsub (by rw [Finset.mem_coe] at hb ⊢; simp [hS'def, hb])⟩
    by_cases hax : a = x
    · exact Or.inl hax
    · refine Or.inr ?_
      show a ∈ τ.map Subtype.val
      rw [hτ, List.mem_filter]
      exact ⟨ha, by simpa using hax⟩

end Descent

/-- 定理 44.2 第 1 条后一半的证明：对 `m` 归纳，`|Z| > ℵ_m` 时 `[Z]^{<ω}` 没有 `(m + 2) → (m + 1)` 方案。
`m = 0` 时取 `Z` 的可数无穷子集 `P`，得到 `[P]^{<ω}` 的 `1 → 0` 方案，即一个包含 `P` 的有限集 `ρ'(∅)`，矛盾。
归纳步取 `Z` 的大小为 `ℵ_{m+1}` 的子集。 -/
theorem no_scheme_of_aleph_lt (m : ℕ) :
    ∀ Z : Type u, ℵ_ (m : Ordinal) < #Z → ¬ ∃ ρ : List Z → Set Z, IsScheme (m + 2) (m + 1) ρ := by
  induction m with
  | zero =>
    rintro Z hZ ⟨ρ, hρ⟩
    rw [Nat.cast_zero, aleph_zero] at hZ
    obtain ⟨P, hP⟩ := le_mk_iff_exists_set.1 hZ.le
    have : Infinite P := Cardinal.infinite_iff.2 hP.ge
    obtain ⟨ρ', hfin, hS⟩ := exists_scheme_of_lt (hP ▸ hZ) 0 ρ hρ
    -- 每个单元素集压缩成空序列，所以 `P ⊆ ρ'(∅)`。
    have hall : ∀ a : P, a ∈ ρ' [] := by
      intro a
      obtain ⟨σ, hlen, -, hsub⟩ := hS {a} (by simp)
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)] at hsub
      exact hsub (by simp)
    exact (Set.infinite_univ (α := P)) ((hfin [] le_rfl).subset fun a _ => hall a)
  | succ m ih =>
    rintro Z hZ ⟨ρ, hρ⟩
    obtain ⟨P, hP⟩ := le_mk_iff_exists_set.1 hZ.le
    have : Infinite P := Cardinal.infinite_iff.2 (hP ▸ aleph0_le_aleph _)
    obtain ⟨ρ', hρ'⟩ := exists_scheme_of_lt (hP ▸ hZ) (m + 1) ρ hρ
    refine ih P ?_ ⟨ρ', hρ'⟩
    rw [hP, aleph_lt_aleph]
    exact_mod_cast Nat.lt_succ_self m

/-- 定理 44.2 第 1 条后一半：设 `k` 是自然数。如果 `[X]^{<ω}` 有 `(k + 2) → (k + 1)` 方案，那么 `|X| ≤ ℵ_k`。
陈述不要求 `X` 无穷。 -/
theorem card_le_of_scheme (k : ℕ) (X : Type u)
    (h : ∃ ρ : List X → Set X, IsScheme (k + 2) (k + 1) ρ) : #X ≤ ℵ_ (k : Ordinal) := by
  by_contra h'
  exact no_scheme_of_aleph_lt k X (not_le.1 h') h

/-- 定理 44.2 第 2 条：设 `X` 是无穷集。`[X]^{<ω}` 是 EMX 可学习的，当且仅当它是弱 EMX 可学习的，当且仅当
有自然数 `k` 使 `|X| ≤ ℵ_k`。特别地，`[[0, 1]]^{<ω}` 是 EMX 可学习的，当且仅当 `2^{ℵ₀} < ℵ_ω`。 -/
def EMXIffAleph : Prop :=
  (∀ X : Type u, Infinite X →
    (EMXLearnable (finiteSets X) ↔ WeakEMXLearnable (finiteSets X)) ∧
      (WeakEMXLearnable (finiteSets X) ↔ ∃ k : ℕ, #X ≤ ℵ_ (k : Ordinal))) ∧
    (EMXLearnable (finiteSets (Icc (0 : ℝ) 1)) ↔ (𝔠 : Cardinal.{0}) < ℵ_ ω)

end AC.Ch44
