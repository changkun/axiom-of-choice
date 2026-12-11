import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Filter.Ultrafilter.Basic
import AC.Defs
import AC.Sec06.Topology

/-!
# 乘积空间的紧性与超滤子（第 9 章 9.1 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

正文的超滤子是 Mathlib 的 `Ultrafilter X`：它是不含空集的滤子，并且对每个子集 `A`，
`A` 与它的补集恰有一个属于它，与第 7 章的定义 7.3 一致。紧空间是 Mathlib 的 `CompactSpace`，
Hausdorff 空间是 `T2Space`，乘积 `∏ i, X i` 是函数类型 `∀ i, X i`，带 Mathlib 的乘积拓扑。

* 命题 9.1：按正文的证明，用"坏的"有限串和"能取 `0` 就取 `0`"的规则。`{0, 1}` 写成 `Bool`，
  它在 Mathlib 中带离散拓扑。
* 定义 9.1 是 `ConvergesTo`，按正文写出；`convergesTo_iff_le_nhds` 说明它就是 Mathlib 的
  `↑U ≤ 𝓝 x`。
* 引理 9.1、9.3：按正文的证明。引理 9.3 第 1 条引用 Mathlib 的 `Ultrafilter.map`。
* 引理 9.2、定理 9.1：超滤子引理是显式假设 `UltrafilterLemma`，证明按正文。
  定理 9.1 的证明不引用 Mathlib 的 Tychonoff 定理 `Pi.compactSpace`，乘积的紧性来自引理 9.2。
* `compactSpace_Icc`：闭区间的紧性，由定理 0.6.4（`AC.Sec06.Icc_finite_subcover`）得到，
  供定理 9.2、9.3 使用。
-/

namespace AC.Ch09

universe u v

open Set Filter Topology

/-! ### 命题 9.1 -/

/-- 命题 9.1 的证明：以有限串 `s` 的前 `n` 位开头的 0-1 序列组成的基本开集 `N_s`。 -/
def cylinder (n : ℕ) (s : ℕ → Bool) : Set (ℕ → Bool) := {x | ∀ i < n, x i = s i}

/-- 命题 9.1 的证明：`N_s` 是 `N_{s0}` 与 `N_{s1}` 的并集，这里 `s0`、`s1` 是在第 `n` 位添上
`0`、`1` 得到的串。 -/
theorem cylinder_eq_union (n : ℕ) (s : ℕ → Bool) :
    cylinder n s =
      cylinder (n + 1) (Function.update s n false) ∪ cylinder (n + 1) (Function.update s n true) := by
  ext x
  simp only [cylinder, mem_ofPred_eq, mem_union]
  constructor
  · intro hx
    cases hxn : x n
    · left
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [Function.update_of_ne hi.ne]
        exact hx i hi
      · rw [Function.update_self, hxn]
    · right
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [Function.update_of_ne hi.ne]
        exact hx i hi
      · rw [Function.update_self, hxn]
  · rintro (hx | hx) i hi
    · have := hx i (Nat.lt_succ_of_lt hi)
      rwa [Function.update_of_ne hi.ne] at this
    · have := hx i (Nat.lt_succ_of_lt hi)
      rwa [Function.update_of_ne hi.ne] at this

/-- 命题 9.1：`{0, 1}` 带全体子集组成的拓扑，则 `{0, 1}^ℕ` 在乘积拓扑下是紧空间。 -/
theorem compactSpace_bool_seq : CompactSpace (ℕ → Bool) := by
  refine ⟨isCompact_of_finite_subcover fun {ι} O hO hcover => ?_⟩
  by_contra hfin
  -- `s` 的前 `n` 位是坏的：`𝒪` 中没有有限多个成员的并集包含 `N_s`。
  let bad : ℕ → (ℕ → Bool) → Prop := fun n s =>
    ¬∃ t : Finset ι, cylinder n s ⊆ ⋃ i ∈ t, O i
  -- 空串是坏的。
  have hbad0 : bad 0 (fun _ => false) := by
    rintro ⟨t, ht⟩
    exact hfin ⟨t, fun x _ => ht fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  -- `s` 坏推出 `s0` 或 `s1` 坏。
  have hstep : ∀ n s, bad n s →
      bad (n + 1) (Function.update s n false) ∨ bad (n + 1) (Function.update s n true) := by
    intro n s hs
    by_contra h
    rw [not_or] at h
    obtain ⟨t₀, ht₀⟩ := not_not.1 h.1
    obtain ⟨t₁, ht₁⟩ := not_not.1 h.2
    classical
    refine hs ⟨t₀ ∪ t₁, ?_⟩
    rw [cylinder_eq_union]
    rintro x (hx | hx)
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht₀ hx)
      exact mem_iUnion₂.2 ⟨i, Finset.mem_union_left _ hi, hxi⟩
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht₁ hx)
      exact mem_iUnion₂.2 ⟨i, Finset.mem_union_right _ hi, hxi⟩
  -- 递归地定义串：如果添上 `0` 是坏的，第 `n` 位取 `0`，否则取 `1`。
  classical
  let y : ℕ → (ℕ → Bool) := fun n =>
    Nat.rec (fun _ => false)
      (fun n s => if bad (n + 1) (Function.update s n false) then Function.update s n false
        else Function.update s n true) n
  have hy_succ : ∀ n, y (n + 1) = if bad (n + 1) (Function.update (y n) n false) then
      Function.update (y n) n false else Function.update (y n) n true := fun n => rfl
  -- 对 `n` 归纳，每个开头都是坏的。
  have hybad : ∀ n, bad n (y n) := by
    intro n
    induction n with
    | zero => exact hbad0
    | succ n ih =>
      rw [hy_succ]
      split_ifs with h
      · exact h
      · exact (hstep n _ ih).resolve_left h
  -- 后面的串不改变前面的位。
  have hy_stable : ∀ n m, n ≤ m → ∀ i < n, y m i = y n i := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hnm ih =>
      intro i hi
      rw [hy_succ]
      split_ifs <;> (rw [Function.update_of_ne (by omega)]; exact ih i hi)
  let x : ℕ → Bool := fun i => y (i + 1) i
  -- `x` 的前 `n` 位就是 `y n` 的前 `n` 位。
  have hx : ∀ n, cylinder n x = cylinder n (y n) := by
    intro n
    ext z
    simp only [cylinder, mem_ofPred_eq]
    refine forall₂_congr fun i hi => ?_
    rw [show x i = y (i + 1) i from rfl, hy_stable (i + 1) n hi i (Nat.lt_succ_self i)]
  -- `x` 属于某个 `O j`，它包含一个含 `x` 的基本开集，只限制有限多个坐标。
  obtain ⟨j, hxj⟩ := mem_iUnion.1 (hcover (mem_univ x))
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.1 (hO j) x hxj
  -- 取 `n` 大于这些坐标，则 `N_{x(0)⋯x(n-1)} ⊆ O j`。
  let n := I.sup id + 1
  have hsub : cylinder n x ⊆ O j := by
    intro z hz
    refine hIu fun a ha => ?_
    have han : a < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)
    rw [hz a han]
    exact (hu a ha).2
  -- 这个 `N` 被 `𝒪` 的一个成员覆盖，与它是坏的矛盾。
  refine hybad n ⟨{j}, ?_⟩
  rw [← hx n]
  intro z hz
  exact mem_iUnion₂.2 ⟨j, Finset.mem_singleton_self j, hsub hz⟩

/-! ### 闭区间的紧性（定理 9.2、9.3 的证明所用） -/

/-- 定理 9.2、9.3 的证明：闭区间 `[a, b]` 作为子空间是紧空间。由定理 0.6.4 的开覆盖形式
`AC.Sec06.Icc_finite_subcover` 得到，不经过 Mathlib 关于闭区间紧性的实例。 -/
theorem compactSpace_Icc (a b : ℝ) : CompactSpace (Icc a b) := by
  refine isCompact_iff_compactSpace.1 (isCompact_of_finite_subcover fun {ι} U hU hcover => ?_)
  by_cases hab : a ≤ b
  · -- 由定理 0.6.4，覆盖中有有限多个成员的并集包含 `[a, b]`，再取出它们的下标。
    obtain ⟨𝒱, h𝒱, hfin, hsub⟩ := AC.Sec06.Icc_finite_subcover hab (range U)
      (by rintro _ ⟨i, rfl⟩; exact hU i) (by rwa [sUnion_range])
    obtain ⟨t, -, htfin, ht⟩ := exists_subset_image_finite_and.1
      (⟨𝒱, by rwa [image_univ], hfin, hsub⟩ : ∃ 𝒱 ⊆ U '' univ, 𝒱.Finite ∧ Icc a b ⊆ ⋃₀ 𝒱)
    refine ⟨htfin.toFinset, fun x hx => ?_⟩
    obtain ⟨_, ⟨i, hi, rfl⟩, hxi⟩ := ht hx
    exact mem_iUnion₂.2 ⟨i, htfin.mem_toFinset.2 hi, hxi⟩
  · -- `a > b` 时区间是空集。
    exact ⟨∅, fun x hx => absurd (hx.1.trans hx.2) hab⟩

/-! ### 定义 9.1、引理 9.1 -/

/-- 定义 9.1：超滤子 `U` 收敛到 `x`，即每个包含 `x` 的开集都属于 `U`。 -/
def ConvergesTo {X : Type u} [TopologicalSpace X] (U : Ultrafilter X) (x : X) : Prop :=
  ∀ O : Set X, IsOpen O → x ∈ O → O ∈ U

/-- 定义 9.1：`ConvergesTo U x` 就是 Mathlib 的 `↑U ≤ 𝓝 x`。 -/
theorem convergesTo_iff_le_nhds {X : Type u} [TopologicalSpace X] (U : Ultrafilter X) (x : X) :
    ConvergesTo U x ↔ (U : Filter X) ≤ 𝓝 x := by
  rw [le_nhds_iff]
  exact ⟨fun h O hxO hO => h O hO hxO, fun h O hO hxO => h O hxO hO⟩

/-- 引理 9.1 第 1 条：紧空间上的超滤子至少有一个极限。 -/
theorem exists_convergesTo_of_compactSpace {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (U : Ultrafilter X) : ∃ x, ConvergesTo U x := by
  by_contra h
  push Not at h
  -- `𝒪` 是不属于 `U` 的全体开集，它覆盖 `X`。
  let 𝒪 := {O : Set X // IsOpen O ∧ O ∉ U}
  have hcover : (univ : Set X) ⊆ ⋃ O : 𝒪, O.1 := by
    intro x _
    unfold ConvergesTo at h
    push Not at h
    obtain ⟨O, hO, hxO, hOU⟩ := h x
    exact mem_iUnion.2 ⟨⟨O, hO, hOU⟩, hxO⟩
  -- 由紧性，有限多个成员 `O₁, …, Oₖ` 覆盖 `X`。
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun O : 𝒪 => O.1) (fun O => O.2.1) hcover
  -- 它们的并集是 `X`，属于 `U`，所以其中一个属于 `U`，矛盾。
  have hmem : (⋃ O ∈ t, (O : 𝒪).1) ∈ U := mem_of_superset univ_mem ht
  obtain ⟨O, -, hO⟩ := (Ultrafilter.finite_biUnion_mem_iff t.finite_toSet).1 hmem
  exact O.2.2 hO

/-- 引理 9.1 第 2 条：Hausdorff 空间上的超滤子至多有一个极限。 -/
theorem convergesTo_unique {X : Type u} [TopologicalSpace X] [T2Space X] (U : Ultrafilter X)
    {x y : X} (hx : ConvergesTo U x) (hy : ConvergesTo U y) : x = y := by
  by_contra hne
  -- 取不相交的开集 `O ∋ x`，`V ∋ y`，两者都属于 `U`，交集是空集。
  obtain ⟨O, V, hO, hV, hxO, hyV, hOV⟩ := t2_separation hne
  have := inter_mem (hx O hO hxO) (hy V hV hyV)
  rw [hOV.inter_eq] at this
  exact U.empty_notMem this

/-! ### 引理 9.2 -/

/-- 引理 9.2 的证明：开集族 `O` 中没有有限多个成员覆盖 `X` 时，
有限多个 `X \ O i` 的交集的超集组成的滤子 `𝓕`。 -/
def complFilter {X : Type u} {ι : Type u} (O : ι → Set X) : Filter X where
  sets := {A | ∃ t : Finset ι, (⋂ i ∈ t, (O i)ᶜ) ⊆ A}
  univ_sets := ⟨∅, subset_univ _⟩
  sets_of_superset := fun ⟨t, ht⟩ hAB => ⟨t, ht.trans hAB⟩
  inter_sets := by
    classical
    rintro A B ⟨t, ht⟩ ⟨t', ht'⟩
    refine ⟨t ∪ t', subset_inter (fun x hx => ht ?_) (fun x hx => ht' ?_)⟩
    · exact mem_iInter₂.2 fun i hi => mem_iInter₂.1 hx i (Finset.mem_union_left _ hi)
    · exact mem_iInter₂.2 fun i hi => mem_iInter₂.1 hx i (Finset.mem_union_right _ hi)

/-- 引理 9.2：设超滤子引理成立，拓扑空间 `X` 上的每个超滤子都至少有一个极限，则 `X` 是紧空间。 -/
theorem compactSpace_of_forall_convergesTo (hUL : UltrafilterLemma.{u}) {X : Type u}
    [TopologicalSpace X] (h : ∀ U : Ultrafilter X, ∃ x, ConvergesTo U x) : CompactSpace X := by
  refine ⟨isCompact_of_finite_subcover fun {ι} O hO hcover => ?_⟩
  -- 假设 `𝒪` 中没有有限多个成员覆盖 `X`。
  by_contra hfin
  push Not at hfin
  -- 于是有限多个 `X \ O i` 的交集都非空，`𝓕` 是滤子（不含空集）。
  have hne : (complFilter O).NeBot := by
    refine ⟨fun hbot => ?_⟩
    obtain ⟨t, ht⟩ : ∅ ∈ complFilter O := hbot ▸ Filter.mem_bot
    obtain ⟨x, hx⟩ := not_subset.1 (hfin t)
    have : x ∈ ⋂ i ∈ t, (O i)ᶜ := by
      refine mem_iInter₂.2 fun i hi hxi => hx.2 ?_
      exact mem_iUnion₂.2 ⟨i, hi, hxi⟩
    exact ht this
  -- 由超滤子引理，有超滤子 `U ⊇ 𝓕`。
  obtain ⟨U, hU⟩ := hUL (complFilter O) hne
  -- 设 `x` 是 `U` 的一个极限，`x` 属于某个 `O i`，所以 `O i ∈ U`。
  obtain ⟨x, hx⟩ := h U
  obtain ⟨i, hxi⟩ := mem_iUnion.1 (hcover (mem_univ x))
  have h1 : O i ∈ U := hx (O i) (hO i) hxi
  -- 又 `X \ O i ∈ 𝓕 ⊆ U`，两者的交是空集，矛盾。
  have h2 : (O i)ᶜ ∈ U := hU ⟨{i}, by simp⟩
  have := inter_mem h1 h2
  rw [inter_compl_self] at this
  exact U.empty_notMem this

/-! ### 引理 9.3 -/

/-- 引理 9.3 第 1 条：`g : X → Y`，`U` 是 `X` 上的超滤子，则 `g_* U = {B | g⁻¹[B] ∈ U}`
是 `Y` 上的超滤子。引用 Mathlib 的 `Ultrafilter.map`。 -/
theorem exists_ultrafilter_map {X : Type u} {Y : Type v} (g : X → Y) (U : Ultrafilter X) :
    ∃ V : Ultrafilter Y, ∀ B : Set Y, B ∈ V ↔ g ⁻¹' B ∈ U :=
  ⟨U.map g, fun _ => Ultrafilter.mem_map⟩

/-- 引理 9.3 第 2 条：乘积 `P = ∏ i, X i` 上的超滤子 `U`，如果每个 `(π_i)_* U` 收敛到 `x i`，
那么 `U` 收敛到 `x`。 -/
theorem convergesTo_pi {ι : Type u} {X : ι → Type v} [∀ i, TopologicalSpace (X i)]
    (U : Ultrafilter (∀ i, X i)) (x : ∀ i, X i)
    (h : ∀ i, ConvergesTo (U.map fun z => z i) (x i)) : ConvergesTo U x := by
  intro G hG hxG
  -- `G` 包含一个含 `x` 的基本开集 `W`，它只限制有限多个坐标 `j ∈ J`。
  obtain ⟨J, u, hu, hJu⟩ := isOpen_pi_iff.1 hG x hxG
  -- 每个 `π_j⁻¹[u j]` 属于 `U`，`W` 是它们的交，属于 `U`。
  have hW : (J : Set ι).pi u ∈ U := by
    rw [Set.pi_def]
    exact (Filter.biInter_finset_mem J).2 fun j hj =>
      Ultrafilter.mem_map.1 (h j (u j) (hu j hj).1 (hu j hj).2)
  exact mem_of_superset hW hJu

/-! ### 定理 9.1 -/

/-- 定理 9.1：设超滤子引理成立，`X i` 都是紧 Hausdorff 空间，则乘积 `∏ i, X i` 是紧空间。 -/
theorem compactSpace_pi_of_ultrafilterLemma (hUL : UltrafilterLemma.{max u v}) (ι : Type u)
    (X : ι → Type v) [∀ i, TopologicalSpace (X i)] (hc : ∀ i, CompactSpace (X i))
    (hT : ∀ i, T2Space (X i)) : CompactSpace (∀ i, X i) := by
  -- 由引理 9.2，只需证明乘积上的每个超滤子 `U` 都有极限。
  refine compactSpace_of_forall_convergesTo hUL fun U => ?_
  -- 每个 `(π_i)_* U` 恰有一个极限：存在性由引理 9.1 第 1 条，唯一性由第 2 条。
  have hlim : ∀ i, ∃! y : X i, ConvergesTo (U.map fun z => z i) y := fun i =>
    let ⟨y, hy⟩ := @exists_convergesTo_of_compactSpace _ _ (hc i) (U.map fun z => z i)
    ⟨y, hy, fun _ hy' => @convergesTo_unique _ _ (hT i) _ _ _ hy' hy⟩
  -- `x i` 是这个唯一的极限。要得到 Lean 的函数，这里用 `Exists.choose` 取出它。
  refine ⟨fun i => (hlim i).choose, convergesTo_pi U _ fun i => (hlim i).choose_spec.1⟩

end AC.Ch09
