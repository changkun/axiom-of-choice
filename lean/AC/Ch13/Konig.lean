import Mathlib.Data.Set.Card
import Mathlib.Order.WellFounded
import AC.Defs
import AC.Sec05
import AC.Ch13.Trees

/-!
# Kőnig 引理（13.2 节：定理 13.1、13.2，定义 13.5，命题 13.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 定理 13.1：按正文的证明。后代写成子顶点关系的传递闭包；好的顶点是有无穷多个后代的顶点；
  `g v` 是 `v` 的好的子顶点中按良序最小的一个，枝是 `n ↦ g^[n] r`。
* 定义 13.5：有限集的可数选择公理 `CountableFiniteChoice`。
* 定理 13.2：按正文的证明，所用的选择原理是有限集的可数选择公理，只用在第三步：
  `B n` 是从第 `n` 层到 `{0, …, kₙ - 1}` 的双射，写成在第 `n` 层以外取值 `0` 的函数
  `V → ℕ`，使各个 `B n` 在同一个类型中。由定理 0.5.6（`AC.Sec05.isCountable_iUnion`），
  顶点集可数，再用定理 13.1。
* 命题 13.1：两个方向都按正文的证明。由 1 推出 2 时，树的顶点是满足 `s[j] ∈ F j` 的
  有限序列 `s`，写成列表；父顶点是去掉最后一项，由引理 13.2 这是有根树。
-/

namespace AC.Ch13

open SimpleGraph

universe u

/-! ## 定理 13.1 -/

/-- 定理 13.1：设 `(T, r)` 是有根树，`T` 有无穷多个顶点，有限分支，并且顶点集可以良序化。
则 `(T, r)` 有一条枝。 -/
theorem konig_of_wellOrder {V : Type u} {T : SimpleGraph V} {r : V} (hT : T.IsTree)
    (hV : Infinite V) (hfb : FinitelyBranching T)
    (hwo : ∃ wo : V → V → Prop, IsWellOrder V wo) : ∃ f : ℕ → V, IsBranch T r f := by
  classical
  -- 开头取定 `V` 上的良序 `wo`，这是一次存在量词消去。
  obtain ⟨wo, hwo⟩ := hwo
  let R : V → V → Prop := IsChild T r
  -- `v` 是好的：`v` 有无穷多个后代。后代是子顶点关系的传递闭包。
  let good : V → Prop := fun v => {u | Relation.TransGen R v u}.Infinite
  -- 根以外的每个顶点都是根的后代：对层归纳，经过父顶点。
  have hdesc : ∀ n u, level T r u = n → u ≠ r → Relation.TransGen R r u := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u hu hur
      obtain ⟨w, hw⟩ := exists_parent hT hur
      by_cases hwr : w = r
      · subst hwr
        exact Relation.TransGen.single hw
      · have hl := ((isChild_iff hT).1 hw).2
        exact Relation.TransGen.tail (ih (level T r w) (by omega) w rfl hwr) hw
  -- 第一步，`r` 是好的：`r` 以外的顶点都是 `r` 的后代，而 `V` 是无穷集。
  have hgood_r : good r := by
    refine Set.Infinite.mono (s := {r}ᶜ) (fun u hu => hdesc _ u rfl hu) ?_
    exact (Set.finite_singleton r).infinite_compl
  -- 第二步，好的顶点至少有一个好的子顶点：`v` 的后代组成的集合，是 `w` 取遍 `v` 的子顶点时
  -- `{w}` 与 `w` 的后代组成的集合之并；子顶点只有有限多个，有限多个有限集的并是有限集。
  have hstep : ∀ v, good v → ∃ w, R v w ∧ good w := by
    intro v hv
    by_contra hno
    push Not at hno
    apply hv
    have hsub : {u | Relation.TransGen R v u} ⊆
        ⋃ w ∈ {w | R v w}, insert w {u | Relation.TransGen R w u} := by
      intro u hu
      obtain ⟨w, hvw, hwu⟩ := Relation.TransGen.head'_iff.1 hu
      refine Set.mem_biUnion hvw ?_
      rcases Relation.ReflTransGen.cases_head hwu with rfl | ⟨w', hww', hw'u⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Relation.TransGen.head' hww' hw'u)
    refine Set.Finite.subset ((finite_children hT hfb v).biUnion fun w hw => ?_) hsub
    exact (Set.not_infinite.1 (hno w hw)).insert w
  -- 第三步：`g v` 是 `v` 的好的子顶点中按 `wo` 最小的一个；`v` 不好时 `g v = v`。
  let g : V → V := fun v =>
    if h : good v then hwo.wf.min {w | R v w ∧ good w} (hstep v h) else v
  have hg : ∀ v, good v → R v (g v) ∧ good (g v) := by
    intro v hv
    have hmem := hwo.wf.min_mem {w | R v w ∧ good w} (hstep v hv)
    simp only [g, hv, dite_true]
    exact hmem
  -- 由递归定理，`f 0 = r`，`f (n + 1) = g (f n)`；对 `n` 归纳，每个 `f n` 都是好的。
  let f : ℕ → V := fun n => g^[n] r
  have hf : ∀ n, good (f n) := by
    intro n
    induction n with
    | zero => exact hgood_r
    | succ n ih =>
      show good (g^[n + 1] r)
      rw [Function.iterate_succ_apply']
      exact (hg _ ih).2
  refine ⟨f, rfl, fun n => ?_⟩
  show R (g^[n] r) (g^[n + 1] r)
  rw [Function.iterate_succ_apply']
  exact (hg _ (hf n)).1

/-- 定理 13.1，特别地：顶点集可数（定义 0.5.3 的意义下）时，有无穷多个顶点、有限分支的
有根树有一条枝。 -/
theorem konig_of_isCountable {V : Type u} {T : SimpleGraph V} {r : V} (hT : T.IsTree)
    (hV : Infinite V) (hfb : FinitelyBranching T) (hc : Sec05.IsCountable V) :
    ∃ f : ℕ → V, IsBranch T r f := by
  -- 可数集可以单射进 `ℕ`，沿单射搬回 `ℕ` 的顺序就得到良序。
  rcases hc with hfin | he
  · exact absurd hfin (not_finite_iff_infinite.2 hV)
  obtain ⟨e⟩ := he
  refine konig_of_wellOrder hT hV hfb ⟨InvImage (· < ·) e, ?_⟩
  exact (RelEmbedding.preimage ⟨e, e.injective⟩ (· < ·)).isWellOrder

/-! ## 定义 13.5 与定理 13.2 -/

/-- 定义 13.5（有限集的可数选择公理）：每一族非空有限集 `S n`（`n ∈ ℕ`）都有选择函数。 -/
def CountableFiniteChoice : Prop :=
  ∀ {α : Type u} (S : ℕ → Set α), (∀ n, (S n).Nonempty) → (∀ n, (S n).Finite) →
    ∃ f : ℕ → α, ∀ n, f n ∈ S n

/-- 定义 13.5 之后：有限集的可数选择公理是可数选择公理的特殊情形。 -/
theorem countableFiniteChoice_of_countableChoice :
    CountableChoice.{u} → CountableFiniteChoice.{u} :=
  fun hCC _ S hS _ => hCC S hS

/-- 命题 13.1 第 1 条（Kőnig 引理）：每棵有无穷多个顶点、有限分支的有根树都有枝。 -/
def KonigLemma : Prop :=
  ∀ (V : Type u) (T : SimpleGraph V) (r : V), T.IsTree → Infinite V → FinitelyBranching T →
    ∃ f : ℕ → V, IsBranch T r f

/-- 命题 13.1 由 2 推出 1（定理 13.2 的证明）：有限集的可数选择公理推出 Kőnig 引理。 -/
theorem konig_of_countableFiniteChoice : CountableFiniteChoice.{u} → KonigLemma.{u} := by
  intro hCFC V T r hT hV hfb
  classical
  -- `X n` 是第 `n` 层。
  let X : ℕ → Set V := fun n => {v | level T r v = n}
  -- 第一步，每个 `X n` 是有限集：`X 0 = {r}`，`X (n + 1)` 包含于 `X n` 中各顶点的子顶点
  -- 组成的集合之并。
  have hXfin : ∀ n, (X n).Finite := by
    intro n
    induction n with
    | zero =>
      refine (Set.finite_singleton r).subset fun v hv => ?_
      exact (level_eq_zero_iff hT).1 hv
    | succ n ih =>
      refine (ih.biUnion fun v _ => finite_children (r := r) hT hfb v).subset fun u hu => ?_
      have hur : u ≠ r := fun h => by
        have : level T r u = n + 1 := hu
        rw [h, (level_eq_zero_iff hT).2 rfl] at this
        omega
      obtain ⟨w, hw⟩ := exists_parent hT hur
      have hl := ((isChild_iff hT).1 hw).2
      have hu' : level T r u = n + 1 := hu
      exact Set.mem_biUnion (x := w) (show level T r w = n by omega) hw
  -- 第二步，每个 `X n` 非空：否则每个顶点的层都小于 `n`，`V` 是有限多个有限集的并。
  have hXne : ∀ n, (X n).Nonempty := by
    intro n
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hlt : ∀ v, level T r v < n := by
      intro v
      by_contra hge
      obtain ⟨w, hw⟩ := exists_level_eq hT (not_lt.1 hge)
      have : w ∈ X n := hw
      rw [hne] at this
      exact this
    have hfin : (Set.univ : Set V).Finite := by
      refine ((Set.finite_lt_nat n).biUnion fun m _ => hXfin m).subset fun v _ => ?_
      exact Set.mem_biUnion (x := level T r v) (hlt v) rfl
    exact Set.infinite_univ hfin
  -- 第三步（选取）。`k n` 是 `X n` 的元素个数，`B n` 是从 `X n` 到 `{0, …, k n - 1}` 的
  -- 全体双射，写成在 `X n` 以外取值 `0` 的函数 `V → ℕ`。
  let k : ℕ → ℕ := fun n => (hXfin n).toFinset.card
  let B : ℕ → Set (V → ℕ) := fun n =>
    {h | (∀ v, v ∉ X n → h v = 0) ∧ Set.BijOn h (X n) (Set.Iio (k n))}
  -- `B n` 非空：有限集 `X n` 与 `{0, …, k n - 1}` 之间有双射 `e`。
  have hBne : ∀ n, (B n).Nonempty := by
    intro n
    let e := (hXfin n).toFinset.equivFin
    have hmem : ∀ v, v ∈ (hXfin n).toFinset ↔ v ∈ X n := fun v => (hXfin n).mem_toFinset
    refine ⟨fun v => if hv : v ∈ X n then (e ⟨v, (hmem v).2 hv⟩ : ℕ) else 0,
      fun v hv => by simp [hv], ?_, ?_, ?_⟩
    · intro v hv
      simp only [hv, dite_true, Set.mem_Iio]
      exact (e ⟨v, (hmem v).2 hv⟩).isLt
    · intro v hv w hw hvw
      simp only [hv, hw, dite_true] at hvw
      exact congrArg Subtype.val (e.injective (Fin.ext hvw))
    · intro m hm
      rw [Set.mem_Iio] at hm
      have hv : ((e.symm ⟨m, hm⟩ : _) : V) ∈ X n := (hmem _).1 (e.symm ⟨m, hm⟩).2
      refine ⟨(e.symm ⟨m, hm⟩ : V), hv, ?_⟩
      simp only [hv, dite_true, Subtype.coe_eta, Equiv.apply_symm_apply]
  -- 从有限集到有限集的函数只有有限多个，所以 `B n` 是有限集。
  have hBfin : ∀ n, (B n).Finite := by
    intro n
    have : Finite (X n) := (hXfin n).to_subtype
    let Φ : B n → (X n → Fin (k n)) := fun h v =>
      ⟨h.1 v, h.2.2.mapsTo v.2⟩
    have hΦ : Function.Injective Φ := by
      intro h h' hh
      apply Subtype.ext
      funext v
      by_cases hv : v ∈ X n
      · have := congrFun hh ⟨v, hv⟩
        exact congrArg Fin.val this
      · rw [h.2.1 v hv, h'.2.1 v hv]
    have : Finite (B n) := Finite.of_injective Φ hΦ
    exact Set.toFinite _
  -- 选择只出现在这一步：由有限集的可数选择公理，`(B n)` 有选择函数 `h`。
  obtain ⟨h, hh⟩ := hCFC B hBne hBfin
  -- 第四步。每个 `h n` 是从 `X n` 到 `ℕ` 的单射。由定理 0.5.6，`⋃ n, X n` 可数。
  have hcount : Sec05.IsCountable (⋃ n, X n) :=
    Sec05.isCountable_iUnion X (fun n v => h n v) fun n v w hvw =>
      Subtype.ext ((hh n).2.injOn v.2 w.2 hvw)
  have hunion : (⋃ n, X n) = Set.univ :=
    Set.eq_univ_of_forall fun v => Set.mem_iUnion.2 ⟨level T r v, rfl⟩
  have hcV : Sec05.IsCountable V := by
    rcases hcount with hfin | he
    · left
      rw [hunion] at hfin
      exact Finite.of_equiv _ (Equiv.Set.univ V)
    · right
      obtain ⟨e⟩ := he
      rw [hunion] at e
      exact ⟨(Equiv.Set.univ V).symm.trans e⟩
  -- 由定理 13.1，`(T, r)` 有一条枝。
  exact konig_of_isCountable hT hV hfb hcV

/-- 定理 13.2（Kőnig 引理）：设可数选择公理成立，`(T, r)` 是有根树，`T` 有无穷多个顶点，
并且有限分支。则 `(T, r)` 有一条枝。证明只用到有限集的可数选择公理。 -/
theorem konig_of_countableChoice (hCC : CountableChoice.{u}) {V : Type u} {T : SimpleGraph V}
    {r : V} (hT : T.IsTree) (hV : Infinite V) (hfb : FinitelyBranching T) :
    ∃ f : ℕ → V, IsBranch T r f :=
  konig_of_countableFiniteChoice (countableFiniteChoice_of_countableChoice hCC) V T r hT hV hfb

/-! ## 命题 13.1 由 1 推出 2 -/

section Sequences

variable {α : Type u} (F : ℕ → Set α)

/-- 命题 13.1 的证明：满足 `s[j] ∈ F j` 的有限序列 `s`，写成列表。 -/
def PartialChoice : Type u := {s : List α // ∀ j (hj : j < s.length), s[j] ∈ F j}

variable {F}

/-- 命题 13.1 的证明：去掉最后一项，结果仍满足 `s[j] ∈ F j`。 -/
def PartialChoice.dropLast (s : PartialChoice F) : PartialChoice F :=
  ⟨s.1.dropLast, fun j hj => by
    rw [List.getElem_dropLast]
    exact s.2 j (by rw [List.length_dropLast] at hj; omega)⟩

/-- 命题 13.1 的证明：空序列。 -/
def PartialChoice.nil : PartialChoice F := ⟨[], fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

end Sequences

/-- 命题 13.1 由 1 推出 2：Kőnig 引理推出有限集的可数选择公理。 -/
theorem countableFiniteChoice_of_konig : KonigLemma.{u} → CountableFiniteChoice.{u} := by
  intro hK α F hne hfin
  classical
  -- 顶点是满足 `s j ∈ F j` 的有限序列 `s`，根是空序列，`ℓ s` 是长度，`p s` 是去掉最后一项。
  let W := PartialChoice F
  let r : W := PartialChoice.nil
  let ℓ : W → ℕ := fun s => s.1.length
  let p : W → W := PartialChoice.dropLast
  have hℓ : ∀ s, ℓ s = 0 ↔ s = r := by
    intro s
    constructor
    · intro h
      exact Subtype.ext (List.eq_nil_of_length_eq_zero h)
    · rintro rfl
      rfl
  have hp : ∀ s, s ≠ r → ℓ (p s) = ℓ s - 1 := fun s _ => List.length_dropLast
  -- 由引理 13.2，这是以空序列为根的有根树，第 `m` 层由长度为 `m` 的序列组成。
  obtain ⟨hT, hlev, hchild⟩ := parentGraph_isTree (r := r) (p := p) ℓ hℓ hp
  let T := parentGraph r p
  -- 长度为 `m` 的 `s` 的子顶点是 `s` 添上一项 `x ∈ F m`，只有有限多个。
  have hfb : FinitelyBranching T := by
    intro s
    let C : Set W := {t | t ≠ r ∧ p t = s}
    have hCfin : C.Finite := by
      have : Finite (F s.1.length) := (hfin _).to_subtype
      let ψ : C → F s.1.length := fun t => ⟨t.1.1.getLast (fun h => t.2.1 (Subtype.ext h)), by
        have ht := t.1.2 (t.1.1.length - 1) (by
          have : t.1.1 ≠ [] := fun h => t.2.1 (Subtype.ext h)
          have := List.length_pos_of_ne_nil this
          omega)
        have hlen : t.1.1.length - 1 = s.1.length := by
          have h2 : (p t.1).1 = s.1 := congrArg Subtype.val t.2.2
          change t.1.1.dropLast = s.1 at h2
          rw [← h2, List.length_dropLast]
        rw [List.getLast_eq_getElem, ← hlen]
        exact ht⟩
      have hψ : Function.Injective ψ := by
        intro t t' htt'
        have h1 : t.1.1 ≠ [] := fun h => t.2.1 (Subtype.ext h)
        have h1' : t'.1.1 ≠ [] := fun h => t'.2.1 (Subtype.ext h)
        have hd : t.1.1.dropLast = t'.1.1.dropLast := by
          have a : (p t.1).1 = s.1 := congrArg Subtype.val t.2.2
          have b : (p t'.1).1 = s.1 := congrArg Subtype.val t'.2.2
          exact a.trans b.symm
        have hl : t.1.1.getLast h1 = t'.1.1.getLast h1' := congrArg Subtype.val htt'
        apply Subtype.ext
        apply Subtype.ext
        rw [← List.dropLast_append_getLast h1, ← List.dropLast_append_getLast h1', hd, hl]
      have : Finite C := Finite.of_injective ψ hψ
      exact Set.toFinite _
    refine ((hCfin.insert (p s))).subset fun t ht => ?_
    rcases (parentGraph_adj.1 ht).2 with ⟨-, rfl⟩ | ⟨htr, hpt⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨htr, hpt⟩
  -- 由定理 1.1，每层非空，所以 `ℓ` 是满射，顶点有无穷多个。
  have hlevel_ne : ∀ m, ∃ s : W, ℓ s = m := by
    intro m
    induction m with
    | zero => exact ⟨r, rfl⟩
    | succ m ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨x, hx⟩ := hne m
      refine ⟨⟨s.1 ++ [x], fun j hj => ?_⟩, by simp [ℓ, hs]⟩
      rw [List.getElem_append]
      split_ifs with h
      · exact s.2 j h
      · have hj' : j = s.1.length := by
          simp only [List.length_append, List.length_singleton] at hj
          omega
        subst hj'
        simp only [Nat.sub_self, List.getElem_singleton]
        change ℓ s = m at hs
        rw [show s.1.length = m from hs]
        exact hx
  have hWinf : Infinite W := Infinite.of_surjective ℓ hlevel_ne
  -- 由 1，有一条枝 `n ↦ f n`。
  obtain ⟨f, hf⟩ := hK W T r hT hWinf hfb
  -- `f n` 的长度是 `n`，`f (n + 1)` 去掉最后一项是 `f n`。令 `g j` 为 `f (j + 1)` 的第 `j` 项。
  have hlen : ∀ n, (f n).1.length = n := fun n => by
    have := hf.level_eq hT n
    rw [hlev] at this
    exact this
  refine ⟨fun j => (f (j + 1)).1[j]'(by rw [hlen]; omega), fun j => ?_⟩
  exact (f (j + 1)).2 j _

/-- 命题 13.1：在 ZF 中，Kőnig 引理与有限集的可数选择公理等价。 -/
theorem konig_iff_countableFiniteChoice : KonigLemma.{u} ↔ CountableFiniteChoice.{u} :=
  ⟨countableFiniteChoice_of_konig, konig_of_countableFiniteChoice⟩

end AC.Ch13
