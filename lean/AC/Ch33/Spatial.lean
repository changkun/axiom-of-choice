import AC.Ch07.PrimeIdeal
import AC.Ch07.Ultrafilter
import AC.Ch33.Ideal

/-!
# 超滤子引理与足够多的点（定理 33.4）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。四条命题是值为命题的定义（超滤子引理是
`AC.UltrafilterLemma`），每个"⇒"是一个以前一条为假设的定理，证明照正文写。

* (1)⇒(2)：第一步 `exists_primeFilter_of_ultrafilterLemma` 由超滤子引理得到 `{0,1}^L` 的紧性
  （第 7 章的 `AC.Ch07.compactT2Tychonoff_of_ultrafilter`，`{0,1}` 写成 `ULift Bool`），取闭集
  `C s` 的公共点。`C s` 中的点由 `c` 与 `s` 中若干元素的交 `j` 给出：在使 `c ∧ ⋀T ≰ b` 的
  `T ⊆ s` 中取一个极大的。第二步 `isSpatial_of_ultrafilterLemma` 照正文由紧性和正则性构造点。
* (2)⇒(3)：`ideal_isRegular` 和定理 33.3。
* (3)⇒(4)：`X = pt(Idl(B))`，`h(b) = {p : ↓b ∈ p}`。
* (4)⇒(1)：由第 7 章的定理 7.9（`AC.Ch07.ultrafilter_of_bpi`），素理想照定义 7.5 写成
  `AC.Ch07.IsPrimeIdeal`。
-/

namespace AC.Ch33

universe u

open Order Order.Ideal

/-- 定理 33.4 第 2 条：框架正则的紧 locale 都是空间式的。 -/
def RegularCompactSpatial : Prop :=
  ∀ (L : Type u) [Frame L], IsCompactElement (⊤ : L) → IsRegular L → IsSpatial L

/-- 定理 33.4 第 3 条：对每个布尔代数 `B`（`0 ≠ 1`），以 `Idl(B)` 为框架的 locale 是空间式的。 -/
def IdealSpatial : Prop :=
  ∀ (B : Type u) [BooleanAlgebra B], (⊥ : B) ≠ ⊤ → IsSpatial (Ideal B)

/-- 定义 33.6（Stone 表示定理）：每个布尔代数 `B`（`0 ≠ 1`）都同构于某个非空集合 `X` 上的
集合代数。写法：有单射 `h : B → 𝒫(X)`，把 `0`、`1` 送到 `∅`、`X`，保持 `∨`、`∧` 和补元；
它的像是 `X` 上的集合代数，`h` 是到像的同构。 -/
def StoneRepresentation : Prop :=
  ∀ (B : Type u) [BooleanAlgebra B], (⊥ : B) ≠ ⊤ →
    ∃ (X : Type u) (h : B → Set X), Nonempty X ∧ Function.Injective h ∧ h ⊥ = ∅ ∧
      h ⊤ = Set.univ ∧ (∀ a b, h (a ⊔ b) = h a ∪ h b) ∧ (∀ a b, h (a ⊓ b) = h a ∩ h b) ∧
      ∀ a, h aᶜ = (h a)ᶜ

/-! ### (1)⇒(2) -/

/-- 定理 33.4 证明的第一步：设超滤子引理成立，`L` 是有界分配格，`c ≰ b`。则有 `L` 的子集 `P`：
`1 ∈ P`，`0 ∉ P`，`P` 向上封闭，对 `∧` 封闭，`x ∨ y ∈ P` 推出 `x ∈ P` 或 `y ∈ P`，并且
`c ∈ P`、`b ∉ P`。超滤子引理只用在一处：`{0,1}^L` 是紧的。 -/
theorem exists_primeFilter_of_ultrafilterLemma (hUF : UltrafilterLemma.{u}) {L : Type u}
    [DistribLattice L] [BoundedOrder L] {b c : L} (hcb : ¬ c ≤ b) :
    ∃ P : Set L, ⊤ ∈ P ∧ ⊥ ∉ P ∧ (∀ x y, x ≤ y → x ∈ P → y ∈ P) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ⊓ y ∈ P) ∧ (∀ x y, x ⊔ y ∈ P → x ∈ P ∨ y ∈ P) ∧ c ∈ P ∧ b ∉ P := by
  classical
  -- `{0,1}` 写成 `ULift Bool`，带离散拓扑。由超滤子引理，`{0,1}^L` 是紧的。
  let two := ULift.{u} Bool
  have hcpt : CompactSpace (L → two) :=
    AC.Ch07.compactT2Tychonoff_of_ultrafilter hUF L (fun _ => two)
      (fun _ => AC.Ch07.compactSpace_two) (fun _ => inferInstance)
  -- `C s`：`h(c) = 1`，`h(b) = 0`，`h(0) = 0`，`h(1) = 1`，并且对 `x, y ∈ s` 保持 `∧`、`∨`。
  let C : Finset L → Set (L → two) := fun s =>
    {h | (h c).down = true ∧ (h b).down = false ∧ (h ⊥).down = false ∧ (h ⊤).down = true ∧
      ∀ x ∈ s, ∀ y ∈ s, (h (x ⊓ y)).down = ((h x).down && (h y).down) ∧
        (h (x ⊔ y)).down = ((h x).down || (h y).down)}
  -- `C s` 只限制有限多个坐标，是闭集。
  have hCclosed : ∀ s, IsClosed (C s) := by
    intro s
    have hev : ∀ a, Continuous fun h : L → two => (h a).down :=
      fun a => continuous_of_discreteTopology.comp (continuous_apply a)
    have hpt : ∀ a (v : Bool), IsClosed {h : L → two | (h a).down = v} :=
      fun a v => isClosed_eq (hev a) continuous_const
    have hCeq : C s = {h : L → two | (h c).down = true} ∩ {h | (h b).down = false} ∩
        {h | (h ⊥).down = false} ∩ {h | (h ⊤).down = true} ∩ ⋂ x ∈ s, ⋂ y ∈ s,
          ({h : L → two | (h (x ⊓ y)).down = ((h x).down && (h y).down)} ∩
            {h | (h (x ⊔ y)).down = ((h x).down || (h y).down)}) := by
      ext h
      simp [C, and_assoc]
    rw [hCeq]
    refine (((hpt _ _).inter (hpt _ _)).inter (hpt _ _)).inter (hpt _ _) |>.inter ?_
    refine isClosed_biInter fun x _ => isClosed_biInter fun y _ => IsClosed.inter ?_ ?_
    · exact isClosed_eq (hev _)
        ((continuous_of_discreteTopology (f := fun q : Bool × Bool => q.1 && q.2)).comp
          ((hev x).prodMk (hev y)))
    · exact isClosed_eq (hev _)
        ((continuous_of_discreteTopology (f := fun q : Bool × Bool => q.1 || q.2)).comp
          ((hev x).prodMk (hev y)))
  -- `C s` 非空。在 `s` 的子集 `T` 中取一个使 `c ∧ ⋀T ≰ b` 的极大者，令 `j = c ∧ ⋀T`，
  -- `h(x) = 1` 当且仅当 `j ≤ x`。
  have hCne : ∀ s, (C s).Nonempty := by
    intro s
    obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_maximal
      (s := s.powerset.filter fun T => ¬ c ⊓ T.inf id ≤ b) ⟨∅, by simp [hcb]⟩
    obtain ⟨hTs, hjb⟩ := Finset.mem_filter.1 hTmem
    rw [Finset.mem_powerset] at hTs
    set j := c ⊓ T.inf id with hj
    have hjT : ∀ x ∈ T, j ≤ x := fun x hx => inf_le_right.trans (Finset.inf_le (f := id) hx)
    -- `x ∈ s` 不属于 `T` 时，由 `T` 的极大性，`j ∧ x ≤ b`。
    have hjx : ∀ x ∈ s, x ∉ T → j ⊓ x ≤ b := by
      intro x hxs hxT
      by_contra hle
      have hmem : insert x T ∈ s.powerset.filter fun T => ¬ c ⊓ T.inf id ≤ b := by
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hxs hTs), ?_⟩
        rwa [Finset.inf_insert, id, inf_left_comm, ← hj, inf_comm]
      exact hxT (hTmax hmem (Finset.subset_insert x T) (Finset.mem_insert_self x T))
    refine ⟨fun x => ⟨decide (j ≤ x)⟩, ?_, ?_, ?_, ?_, fun x hx y hy => ⟨?_, ?_⟩⟩
    · simp [j]
    · simpa using hjb
    · simpa using fun h : j ≤ ⊥ => hjb (h.trans bot_le)
    · simp
    · simp [le_inf_iff]
    · -- `j ≤ x ∨ y` 推出 `j ≤ x` 或 `j ≤ y`：否则 `x`、`y` 都不属于 `T`，
      -- `j = (j ∧ x) ∨ (j ∧ y) ≤ b`。
      show decide (j ≤ x ⊔ y) = (decide (j ≤ x) || decide (j ≤ y))
      rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff,
        decide_eq_true_iff]
      constructor
      · intro hxy
        by_contra hn
        push Not at hn
        have hx' : x ∉ T := fun h => hn.1 (hjT x h)
        have hy' : y ∉ T := fun h => hn.2 (hjT y h)
        apply hjb
        calc c ⊓ T.inf id = j := rfl
          _ = j ⊓ (x ⊔ y) := (inf_eq_left.2 hxy).symm
          _ = j ⊓ x ⊔ j ⊓ y := inf_sup_left _ _ _
          _ ≤ b := sup_le (hjx x hx hx') (hjx y hy hy')
      · rintro (h | h)
        exacts [le_sup_of_le_left h, le_sup_of_le_right h]
  -- 有限多个 `C s` 的交非空：`C (s ∪ t) ⊆ C s ∩ C t`。
  have hCmono : ∀ s t : Finset L, s ⊆ t → C t ⊆ C s := fun s t hst h hh =>
    ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, fun x hx y hy => hh.2.2.2.2 x (hst hx) y (hst hy)⟩
  have hfip : ∀ u : Finset (Finset L), (⋂ s ∈ u, C s).Nonempty := by
    intro u
    obtain ⟨h, hh⟩ := hCne (u.sup id)
    exact ⟨h, Set.mem_iInter₂.2 fun s hs => hCmono s _ (Finset.le_sup (f := id) hs) hh⟩
  -- 由紧性，全体 `C s` 有公共点 `h`，`P = {x : h(x) = 1}`。
  obtain ⟨h, hh⟩ := CompactSpace.iInter_nonempty hCclosed hfip
  have hh' : ∀ s, h ∈ C s := Set.mem_iInter.1 hh
  have hinf : ∀ x y, (h (x ⊓ y)).down = ((h x).down && (h y).down) := fun x y =>
    ((hh' {x, y}).2.2.2.2 x (by simp) y (by simp)).1
  have hsup : ∀ x y, (h (x ⊔ y)).down = ((h x).down || (h y).down) := fun x y =>
    ((hh' {x, y}).2.2.2.2 x (by simp) y (by simp)).2
  refine ⟨{x | (h x).down = true}, (hh' ∅).2.2.2.1, by simpa using (hh' ∅).2.2.1, ?_, ?_, ?_,
    (hh' ∅).1, by simpa using (hh' ∅).2.1⟩
  · intro x y hxy hx
    have := hinf x y
    rw [inf_eq_left.2 hxy] at this
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [hx] at this
    simpa using this.symm
  · intro x hx y hy
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [hinf, hx, hy]
    rfl
  · intro x y hxy
    simp only [Set.mem_ofPred_eq] at hxy ⊢
    rw [hsup] at hxy
    simpa using hxy

/-- 定理 33.4 的证明：`P` 对有限并"素"：`t₁ ∨ ⋯ ∨ tₘ ∈ P` 推出某个 `tᵣ ∈ P`（`0 ∉ P`）。 -/
theorem exists_mem_of_finset_sup_mem {L : Type u} [Lattice L] [OrderBot L] {P : Set L}
    (hP0 : ⊥ ∉ P) (hprime : ∀ x y, x ⊔ y ∈ P → x ∈ P ∨ y ∈ P) :
    ∀ t : Finset L, t.sup id ∈ P → ∃ x ∈ t, x ∈ P := by
  classical
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun h => absurd h hP0
  | insert a t _ ih =>
    intro h
    rw [Finset.sup_insert] at h
    rcases hprime _ _ h with ha | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · obtain ⟨x, hx, hxP⟩ := ih ht
      exact ⟨x, Finset.mem_insert_of_mem hx, hxP⟩

/-- 定理 33.4 证明的第二步：设超滤子引理成立，以框架 `L` 为框架的 locale 是紧的，`L` 正则。
则它是空间式的。`a ≰ b` 时由正则性取 `c ⋐ a`、`c ≰ b`，由第一步得到 `P`，
`Q = {x : 有 y ∈ P 使 y ⋐ x}` 是完全素滤子，`a ∈ Q`，`b ∉ Q`。 -/
theorem isSpatial_of_ultrafilterLemma (hUF : UltrafilterLemma.{u}) {L : Type u} [Frame L]
    (hc : IsCompactElement (⊤ : L)) (hreg : IsRegular L) : IsSpatial L := by
  intro a b hab
  -- 由正则性，有 `c ⋐ a` 使 `c ≰ b`。
  obtain ⟨c, hca, hcb⟩ : ∃ c, WellInside c a ∧ ¬ c ≤ b := by
    by_contra hne
    push Not at hne
    exact hab ((hreg a).le.trans (sSup_le fun c hc => hne c hc))
  obtain ⟨P, hP1, hP0, hPup, hPinf, hPprime, hcP, hbP⟩ :=
    exists_primeFilter_of_ultrafilterLemma hUF hcb
  -- `Q`：把 `x` 送到命题"有 `y ∈ P` 使 `y ⋐ x`"。
  let p : Locale.PT L :=
    { toFun := fun x => ∃ y ∈ P, WellInside y x
      map_inf' := by
        intro x₁ x₂
        apply propext
        constructor
        · rintro ⟨y, hy, d, hyd, hdx⟩
          refine ⟨⟨y, hy, d, hyd, top_le_iff.1 ?_⟩, ⟨y, hy, d, hyd, top_le_iff.1 ?_⟩⟩
          · exact hdx.ge.trans (sup_le_sup_left inf_le_left _)
          · exact hdx.ge.trans (sup_le_sup_left inf_le_right _)
        · -- `y₁ ⋐ x₁`、`y₂ ⋐ x₂` 推出 `y₁ ∧ y₂ ⋐ x₁ ∧ x₂`，取两个 `c` 的并。
          rintro ⟨⟨y₁, hy₁, d₁, hyd₁, hdx₁⟩, ⟨y₂, hy₂, d₂, hyd₂, hdx₂⟩⟩
          refine ⟨y₁ ⊓ y₂, hPinf _ hy₁ _ hy₂, d₁ ⊔ d₂, ?_, ?_⟩
          · rw [inf_sup_left, eq_bot_iff]
            refine sup_le ?_ ?_
            · rw [← hyd₁]; exact inf_le_inf_right _ inf_le_left
            · rw [← hyd₂]; exact inf_le_inf_right _ inf_le_right
          · rw [sup_inf_left, eq_top_iff]
            refine le_inf ?_ ?_
            · rw [← hdx₁]; exact sup_le_sup_right le_sup_left _
            · rw [← hdx₂]; exact sup_le_sup_right le_sup_right _
      map_top' := propext ⟨fun _ => trivial, fun _ => ⟨⊤, hP1, ⊥, inf_bot_eq _, bot_sup_eq _⟩⟩
      map_sSup' := by
        intro S
        apply propext
        simp only [sSup_Prop_eq, Set.mem_image, exists_exists_and_eq_and]
        constructor
        · -- `y ∈ P`，`y ∧ c₀ = 0`，`c₀ ∨ ⋁S = 1`。由正则性 `1 = c₀ ∨ ⋁{t : t ⋐ s ∈ S}`，
          -- 由紧性 `y ≤ t₁ ∨ ⋯ ∨ tₘ ∈ P`，`P` 素，某个 `tᵣ ∈ P`，`tᵣ ⋐ sᵣ ∈ S`。
          rintro ⟨y, hy, c₀, hyc, hcS⟩
          let T : Set L := {t | ∃ s ∈ S, WellInside t s}
          have hST : sSup S ≤ sSup T := sSup_le fun s hs =>
            (hreg s).le.trans (sSup_le_sSup fun t ht => ⟨s, hs, ht⟩)
          have hT : c₀ ⊔ sSup T = ⊤ := top_le_iff.1 (hcS.ge.trans (sup_le_sup_left hST _))
          obtain ⟨F, hFT, hyF⟩ := exists_finset_le_of_inf_eq_bot hc hyc hT
          obtain ⟨t, htF, htP⟩ := exists_mem_of_finset_sup_mem hP0 hPprime F
            (hPup _ _ hyF hy)
          obtain ⟨s, hs, hts⟩ := hFT htF
          exact ⟨s, hs, t, htP, hts⟩
        · rintro ⟨s, hs, y, hy, d, hyd, hds⟩
          exact ⟨y, hy, d, hyd, top_le_iff.1 (hds.ge.trans (sup_le_sup_left (le_sSup hs) _))⟩ }
  refine ⟨p, ⟨c, hcP, hca⟩, ?_⟩
  -- 若 `b ∈ Q`，有 `y ∈ P` 使 `y ⋐ b`，则 `y ≤ b`，`b ∈ P`，矛盾。
  rintro ⟨y, hy, hyb⟩
  exact hbP (hPup _ _ hyb.le hy)

/-- 定理 33.4 (1)⇒(2)：在 ZF 中，超滤子引理推出框架正则的紧 locale 都是空间式的。 -/
theorem regularCompactSpatial_of_ultrafilterLemma :
    UltrafilterLemma.{u} → RegularCompactSpatial.{u} :=
  fun hUF _ _ hc hreg => isSpatial_of_ultrafilterLemma hUF hc hreg

/-! ### (2)⇒(3)、(3)⇒(4)、(4)⇒(1) -/

/-- 定理 33.4 的证明：`Idl(B)` 是正则的。`b ∈ J` 时 `↓b ⋐ J`（取 `c = ↓b'`），
`J` 是这些 `↓b` 的上确界。 -/
theorem ideal_isRegular {B : Type u} [BooleanAlgebra B] : IsRegular (Ideal B) := by
  intro J
  refine le_antisymm ?_ (sSup_le fun K hK => hK.le)
  calc J = sSup (principal '' (J : Set B)) := ideal_eq_sSup_principal J
    _ ≤ _ := sSup_le_sSup ?_
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨principal bᶜ, (isCompl_principal b).inf_eq_bot, top_le_iff.1 ?_⟩
  rw [← (isCompl_principal b).sup_eq_top, sup_comm]
  exact sup_le_sup_left (principal_le_iff.2 hb) _

/-- 定理 33.4 (2)⇒(3)：由定理 33.3，`Idl(B)` 给出紧 locale，它的框架是正则的。 -/
theorem idealSpatial_of_regularCompactSpatial : RegularCompactSpatial.{u} → IdealSpatial.{u} :=
  fun h B _ _ => h (Ideal B) ideal_isCompactElement_top ideal_isRegular

/-- 定理 33.4 (3)⇒(4)：令 `X = pt(Idl(B))`，`h(b) = {p ∈ X : ↓b ∈ p}`。`p` 是滤子，所以 `h` 保持
`∧`；`p` 完全素，`↓(b ∨ c) = ↓b ∨ ↓c`，所以 `h` 保持 `∨`；`↓b ∧ ↓b' = 0`，`↓b ∨ ↓b' = 1`，
所以 `h(b') = X ∖ h(b)`。空间式给出单射。 -/
theorem stoneRepresentation_of_idealSpatial : IdealSpatial.{u} → StoneRepresentation.{u} := by
  intro hS B _ h01
  have hsp := hS B h01
  have hle : ∀ b c : B, ¬ b ≤ c → ∃ p : Locale.PT (Ideal B), p (principal b) ∧ ¬ p (principal c) :=
    fun b c hbc => hsp _ _ fun h => hbc (principal_le_iff.1 h)
  refine ⟨Locale.PT (Ideal B), fun b => {p | p (principal b)}, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `1 ≰ 0`，所以有点。
    obtain ⟨p, -, -⟩ := hle ⊤ ⊥ fun h => h01 (le_bot_iff.1 h).symm
    exact ⟨p⟩
  · intro b c hbc
    simp only at hbc
    refine le_antisymm ?_ ?_
    · by_contra h
      obtain ⟨p, hpb, hpc⟩ := hle b c h
      exact hpc (show p ∈ {p : Locale.PT (Ideal B) | p (principal c)} from hbc ▸ hpb)
    · by_contra h
      obtain ⟨p, hpc, hpb⟩ := hle c b h
      exact hpb (show p ∈ {p : Locale.PT (Ideal B) | p (principal b)} from hbc.symm ▸ hpc)
  · ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, principal_bot, map_bot]
    exact id
  · ext p
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, principal_top, map_top]
    trivial
  · intro a c
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union, principal_sup, map_sup]
    rfl
  · intro a c
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, principal_inf, map_inf]
    rfl
  · intro a
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    have h0 : ¬ (p (principal a) ∧ p (principal aᶜ)) := by
      intro h
      have h' : p (principal a ⊓ principal aᶜ) := by rw [map_inf]; exact h
      rw [(isCompl_principal a).inf_eq_bot, map_bot] at h'
      exact h'
    have h1 : p (principal a) ∨ p (principal aᶜ) := by
      have h' : p (principal a ⊔ principal aᶜ) := by
        rw [(isCompl_principal a).sup_eq_top, map_top]
        trivial
      rw [map_sup] at h'
      exact h'
    tauto

/-- 定理 33.4 (4)⇒(1)：由定理 7.9，只需证明每个布尔代数 `B` 有素理想。设 `h` 是从 `B` 到 `X` 上的
集合代数的同构，`0 ≠ 1` 推出 `X` 非空，取 `x ∈ X`，`{b : x ∉ h(b)}` 是素理想。 -/
theorem ultrafilterLemma_of_stoneRepresentation : StoneRepresentation.{u} → UltrafilterLemma.{u} := by
  intro hS
  apply AC.Ch07.ultrafilter_of_bpi
  intro B _ h01
  obtain ⟨X, h, -, hinj, hbot, htop, hsup, hinf, hcompl⟩ := hS B h01
  -- `h(0) = ∅ ≠ X = h(1)`，所以 `X` 非空。
  obtain ⟨x⟩ : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    exact h01 (hinj (by rw [hbot, htop]; exact (Set.univ_eq_empty_iff.2 hX).symm))
  refine ⟨{b | x ∉ h b}, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · simp [hbot]
  · simp [htop]
  · intro a ha b hb
    simp only [Set.mem_ofPred_eq, hsup, Set.mem_union, not_or] at ha hb ⊢
    exact ⟨ha, hb⟩
  · intro a ha b hba
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [← inf_eq_left.2 hba, hinf]
    exact fun hx => ha hx.2
  · intro a
    simp only [Set.mem_ofPred_eq, hcompl, Set.mem_compl_iff, not_not]
    exact (em (x ∈ h a)).symm

end AC.Ch33
