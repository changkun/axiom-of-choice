import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order
import Mathlib.Order.Filter.Pi
import Mathlib.Order.BooleanAlgebra.Basic
import AC.Defs
import AC.Ch07.Principles
import AC.Ch07.Ultrafilter

/-!
# 超滤子引理推出布尔素理想定理；紧 Hausdorff 空间的乘积（定理 7.10、7.13）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。每个定理把所用的原理写成显式假设，
证明按正文的证明思路写。证明中唯一的超滤子来自假设：两个关于紧性的事实
（紧空间上的超滤子收敛，`exists_le_nhds_of_compactSpace`；两点空间是紧的，
`compactSpace_two`）在这里由开覆盖直接证明，没有经过 Mathlib 的定理
`Ultrafilter.exists_le`（每个滤子包含于某个超滤子，证明用 Lean 内置的选择公理），
也没有经过由它取出超滤子的 `Ultrafilter.of`。

* 定理 7.13 正方向：用超滤子引理把有限交非空的闭集族扩充成超滤子 `U`，
  每个坐标上 `U` 的像收敛到唯一的一点（紧和 Hausdorff），这些点组成乘积中的一点，
  它属于每个闭集。
* `bpi_of_compactT2Tychonoff`：定理 7.10 证明思路的第二、三步。`{0,1}` 写成
  `ULift Bool`，使它与 `B` 在同一层。对 `B` 的有限子集 `s`，`C s` 是在 `s` 的元素上
  保持 `∧` 和补运算、把 `1` 送到 `1` 的点 `h`；`s` 生成的子代数的一个极小非零元素 `p`
  给出 `C s` 中的点 `c ↦ [p ≤ c]`。所有 `C s` 的公共点 `h` 给出素理想 `{a | h a = 0}`。
* 定理 7.10：第一步是定理 7.13 正方向用于 `{0,1}^B`，再接第二、三步。
* 定理 7.13 反方向：第二、三步给出布尔素理想定理，再用定理 7.9。
-/

namespace AC.Ch07

universe u

open Filter Topology

/-- 定理 7.13 的证明思路：紧空间上的每个超滤子 `U` 收敛到某一点。否则不属于 `U` 的开集
覆盖全空间，取有限子覆盖，它们的并是全空间，属于 `U`，于是其中一个属于 `U`，矛盾。 -/
theorem exists_le_nhds_of_compactSpace {Y : Type u} [TopologicalSpace Y] [CompactSpace Y]
    (U : Ultrafilter Y) : ∃ y, (U : Filter Y) ≤ 𝓝 y := by
  by_contra h
  push Not at h
  -- 不属于 `U` 的开集组成的族。
  let W : {V : Set Y // IsOpen V ∧ V ∉ U} → Set Y := fun V => V.1
  -- 它覆盖全空间：`U` 不收敛到 `y`，所以 `y` 有一个不属于 `U` 的开邻域。
  have hcover : Set.univ ⊆ ⋃ V, W V := by
    intro y _
    obtain ⟨V, hV, hVU⟩ := Filter.not_le.1 (h y)
    obtain ⟨O, hOV, hOo, hyO⟩ := mem_nhds_iff.1 hV
    exact Set.mem_iUnion.2 ⟨⟨O, hOo, fun hO => hVU (mem_of_superset hO hOV)⟩, hyO⟩
  -- 取有限子覆盖。
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W (fun V => V.2.1) hcover
  -- 它们的并是全空间，属于 `U`；`U` 是超滤子，所以其中一个属于 `U`，矛盾。
  have hmem : (⋃ V ∈ (t : Set {V : Set Y // IsOpen V ∧ V ∉ U}), W V) ∈ U :=
    mem_of_superset univ_mem (by simpa using ht)
  obtain ⟨V, -, hV⟩ := (Ultrafilter.finite_biUnion_mem_iff t.finite_toSet).1 hmem
  exact V.2.2 hV

/-- 定理 7.10 的证明思路：两点空间 `{0,1}`（写成 `ULift Bool`，带离散拓扑）是紧的，
直接由开覆盖的定义：两个点各取覆盖中的一个开集。 -/
theorem compactSpace_two : CompactSpace (ULift.{u} Bool) := by
  classical
  refine ⟨isCompact_of_finite_subcover fun U _ hcover => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcover (Set.mem_univ ⟨true⟩))
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover (Set.mem_univ ⟨false⟩))
  refine ⟨{i, j}, fun x _ => ?_⟩
  obtain ⟨b⟩ := x
  cases b
  · exact Set.mem_iUnion₂.2 ⟨j, by simp, hj⟩
  · exact Set.mem_iUnion₂.2 ⟨i, by simp, hi⟩

/-- 定理 7.13：在 ZF 中，超滤子引理推出任意一族紧 Hausdorff 空间的乘积是紧的。 -/
theorem compactT2Tychonoff_of_ultrafilter : UltrafilterLemma.{u} → CompactT2Tychonoff.{u} := by
  intro hUF ι X _ hc ht
  classical
  -- 只需证明：一族闭集 `t k`，任意有限多个的交非空，则全体的交非空。
  refine compactSpace_of_finite_subfamily_closed fun {κ} t htc hempty => ?_
  by_contra hfin
  push Not at hfin
  have hfin' : ∀ u : Finset κ, (⋂ k ∈ u, t k).Nonempty := hfin
  -- 包含这些有限交的集合组成滤子 `F`，它不含空集。
  let F : Filter (∀ i, X i) := ⨅ u : Finset κ, 𝓟 (⋂ k ∈ u, t k)
  have hF : F.NeBot := by
    refine iInf_neBot_of_directed' ?_ fun u => principal_neBot_iff.2 (hfin' u)
    intro u v
    refine ⟨u ∪ v, ?_, ?_⟩ <;>
      exact principal_mono.2 (Set.biInter_subset_biInter_left fun k hk => by
        simp only [Finset.coe_union, Set.mem_union]; tauto)
  have htF : ∀ k, t k ∈ F := fun k =>
    mem_iInf_of_mem {k} (by simp)
  -- 超滤子引理只用在这一步：`F` 包含于超滤子 `U`。
  obtain ⟨U, hU⟩ := hUF F hF
  -- 对每个 `i`，`U` 在第 `i` 个投影下的像收敛到 `X i` 中唯一的一点：
  -- `X i` 紧，所以有这样的点；`X i` 是 Hausdorff 空间，所以它唯一。
  have hlim : ∀ i, ∃! x : X i, (U.map (fun f => f i) : Filter (X i)) ≤ 𝓝 x := by
    intro i
    have := hc i
    obtain ⟨x, hx⟩ := exists_le_nhds_of_compactSpace (U.map (fun f => f i))
    refine ⟨x, hx, fun y hy => ?_⟩
    exact tendsto_nhds_unique (f := id) (l := (U.map (fun f => f i) : Filter (X i)))
      (by simpa [Tendsto] using hy) (by simpa [Tendsto] using hx)
  -- 这些点组成乘积中的一点 `x`。它由 `U` 确定；Lean 中把唯一的点取成函数用 `Exists.choose`。
  let x : ∀ i, X i := fun i => (hlim i).exists.choose
  have hUx : (U : Filter (∀ i, X i)) ≤ 𝓝 x := by
    rw [nhds_pi, le_pi]
    intro i
    exact (hlim i).exists.choose_spec
  -- `x` 的每个邻域都属于 `U`，所以与每个闭集 `t k` 相交，`x` 属于每个 `t k`。
  have hxt : ∀ k, x ∈ t k := by
    intro k
    rw [← (htc k).closure_eq, mem_closure_iff_nhds]
    intro V hV
    exact U.nonempty_of_mem (inter_mem (hUx hV) (hU (htF k)))
  exact (Set.mem_empty_iff_false x).1 (hempty ▸ Set.mem_iInter.2 hxt)

/-- 定理 7.10 证明思路的第二步：`s` 是布尔代数 `B` 的有限子集，`B` 中有非零元素 `p`，
对 `s` 的每个元素 `a`，`p ≤ a` 或 `p ≤ a'`。这样的 `p` 是 `s` 生成的子代数的极小非零元素。 -/
theorem exists_atom_of_finset {B : Type u} [BooleanAlgebra B] (h01 : (⊥ : B) ≠ ⊤)
    (s : Finset B) : ∃ p : B, p ≠ ⊥ ∧ ∀ a ∈ s, p ≤ a ∨ p ≤ aᶜ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, h01.symm, by simp⟩
  | insert a s _ ih =>
    obtain ⟨p, hp, hps⟩ := ih
    by_cases hpa : p ⊓ a = ⊥
    · -- `p ∧ a = 0`，所以 `p ≤ a'`，`p` 本身就行。
      refine ⟨p, hp, fun b hb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact Or.inr (disjoint_iff.2 hpa).le_compl_right
      · exact hps b hb
    · -- 否则取 `p ∧ a`。
      refine ⟨p ⊓ a, hpa, fun b hb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact Or.inl inf_le_right
      · rcases hps b hb with h | h
        · exact Or.inl (inf_le_left.trans h)
        · exact Or.inr (inf_le_left.trans h)

/-- 定理 7.10 证明思路的第二、三步，即定理 7.13 反方向的前一半：若任意一族紧 Hausdorff
空间的乘积是紧的，则布尔素理想定理成立。所用的乘积是 `{0,1}^B`。 -/
theorem bpi_of_compactT2Tychonoff : CompactT2Tychonoff.{u} → BooleanPrimeIdealTheorem.{u} := by
  intro hT B _ h01
  classical
  -- `{0,1}` 写成 `ULift Bool`，带离散拓扑，它紧并且是 Hausdorff 空间。
  let two := ULift.{u} Bool
  have hcpt : CompactSpace (B → two) :=
    hT B (fun _ => two) (fun _ => compactSpace_two) (fun _ => inferInstance)
  -- `C s`：把 `1` 送到 `1`，并且对 `s` 中的 `a`、`b` 保持 `∧` 和补运算的点 `h`。
  let C : Finset B → Set (B → two) := fun s =>
    {h | (h ⊤).down = true ∧ ∀ a ∈ s, ∀ b ∈ s,
      (h (a ⊓ b)).down = ((h a).down && (h b).down) ∧ (h aᶜ).down = !(h a).down}
  -- `C s` 只限制有限多个坐标，是闭集。
  have hCclosed : ∀ s, IsClosed (C s) := by
    intro s
    have hc : ∀ (F : (B → two) → Bool), Continuous F → ∀ v : Bool,
        IsClosed {h : B → two | F h = v} := fun F hF v =>
      isClosed_eq hF continuous_const
    have hev : ∀ a, Continuous fun h : B → two => (h a).down :=
      fun a => continuous_of_discreteTopology.comp (continuous_apply a)
    have hCeq : C s = {h | (h ⊤).down = true} ∩ ⋂ a ∈ s, ⋂ b ∈ s,
        ({h : B → two | (h (a ⊓ b)).down = ((h a).down && (h b).down)} ∩
          {h | (h aᶜ).down = !(h a).down}) := by
      ext h
      simp [C]
    rw [hCeq]
    refine IsClosed.inter (hc _ (hev ⊤) true) ?_
    refine isClosed_biInter fun a _ => isClosed_biInter fun b _ => IsClosed.inter ?_ ?_
    · exact isClosed_eq (hev _)
        ((continuous_of_discreteTopology (f := fun q : Bool × Bool => q.1 && q.2)).comp
          ((hev a).prodMk (hev b)))
    · exact isClosed_eq (hev _)
        ((continuous_of_discreteTopology (f := fun q : Bool => !q)).comp (hev a))
  -- `C s` 非空：取 `p`，令 `h c = 1` 当且仅当 `p ≤ c`。
  have hCne : ∀ s, (C s).Nonempty := by
    intro s
    obtain ⟨p, hp, hps⟩ := exists_atom_of_finset h01 s
    refine ⟨fun c => ⟨decide (p ≤ c)⟩, by simp, fun a ha b _ => ⟨?_, ?_⟩⟩
    · simp [le_inf_iff]
    · -- `p ≤ a` 与 `p ≤ a'` 恰有一个成立，因为 `p ≠ 0`。
      have hne : ¬ (p ≤ a ∧ p ≤ aᶜ) := fun h => hp (le_bot_iff.1 (by
        simpa using le_inf h.1 h.2))
      rcases hps a ha with h | h
      · simp [h, show ¬ p ≤ aᶜ from fun h' => hne ⟨h, h'⟩]
      · simp [h, show ¬ p ≤ a from fun h' => hne ⟨h', h⟩]
  -- `C (s ∪ t) ⊆ C s ∩ C t`，所以任意有限多个 `C s` 的交非空。
  have hCmono : ∀ s t : Finset B, s ⊆ t → C t ⊆ C s := fun s t hst h hh =>
    ⟨hh.1, fun a ha b hb => hh.2 a (hst ha) b (hst hb)⟩
  have hfip : ∀ u : Finset (Finset B), (⋂ s ∈ u, C s).Nonempty := by
    intro u
    obtain ⟨h, hh⟩ := hCne (u.sup id)
    exact ⟨h, Set.mem_iInter₂.2 fun s hs => hCmono s _ (Finset.le_sup (f := id) hs) hh⟩
  -- 第三步：由紧性，所有 `C s` 有公共点 `h`。
  obtain ⟨h, hh⟩ := CompactSpace.iInter_nonempty hCclosed hfip
  have hh' : ∀ s, h ∈ C s := Set.mem_iInter.1 hh
  have htop : (h ⊤).down = true := (hh' ∅).1
  have hinf : ∀ a b, (h (a ⊓ b)).down = ((h a).down && (h b).down) := fun a b =>
    ((hh' {a, b}).2 a (by simp) b (by simp)).1
  have hcompl : ∀ a, (h aᶜ).down = !(h a).down := fun a =>
    ((hh' {a}).2 a (by simp) a (by simp)).2
  -- `h` 保持运算，`{a | h a = 0}` 是素理想。
  refine ⟨{a | (h a).down = false}, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · show (h ⊥).down = false
    rw [← compl_top, hcompl, htop]
    rfl
  · show ¬ (h ⊤).down = false
    simp [htop]
  · intro a ha b hb
    show (h (a ⊔ b)).down = false
    have ha' : (h a).down = false := ha
    have hb' : (h b).down = false := hb
    rw [← compl_compl (a ⊔ b), compl_sup, hcompl, hinf, hcompl, hcompl, ha', hb']
    rfl
  · intro a ha b hba
    show (h b).down = false
    have ha' : (h a).down = false := ha
    rw [← inf_eq_left.2 hba, hinf, ha', Bool.and_false]
  · intro a
    by_cases ha : (h a).down = false
    · exact Or.inl ha
    · right
      show (h aᶜ).down = false
      rw [hcompl]
      simpa using ha

/-- 定理 7.10：在 ZF 中，超滤子引理推出布尔素理想定理。第一步是定理 7.13 正方向用于
`{0,1}^B`，第二、三步是 `bpi_of_compactT2Tychonoff`。 -/
theorem bpi_of_ultrafilter : UltrafilterLemma.{u} → BooleanPrimeIdealTheorem.{u} :=
  fun h => bpi_of_compactT2Tychonoff (compactT2Tychonoff_of_ultrafilter h)

/-- 定理 7.13 反方向：若任意一族紧 Hausdorff 空间的乘积是紧的，则超滤子引理成立。
由定理 7.10 证明思路的第二、三步和定理 7.9。 -/
theorem ultrafilter_of_compactT2Tychonoff : CompactT2Tychonoff.{u} → UltrafilterLemma.{u} :=
  fun h => ultrafilter_of_bpi (bpi_of_compactT2Tychonoff h)

end AC.Ch07
