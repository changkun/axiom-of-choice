import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Logic.Equiv.Set
import AC.Sec05
import AC.Ch02.Partition
import AC.Ch05.Cardinals
import AC.Ch20.Partition

/-!
# ℕ 上的二元关系：ω₁ 是实数的满射像，块数多于点数（定理 20.6、20.10、20.11，例 20.4）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

`ω₁` 按例 5.8 写成 `ℕ` 的 Hartogs 数 `omega1 = AC.Ch05.hartogs ℕ`，作为集合写成 `Set.Iio omega1`；
"`α < ω₁` 当且仅当 `α` 能单射进 `ℕ`"由定理 5.12 的 `AC.Ch05.hartogs_spec` 得到（`lt_omega1_iff`）。
`omega1_eq` 说它就是 Mathlib 的 `ω₁`，本章其余的证明不用它。`𝒫(ℕ × ℕ)` 写成 `Set (ℕ × ℕ)`。

* 定理 20.6：按正文。`F_r` 是 `fieldOf r`；"`r` 是 `F_r` 上的良序"写成去掉对角线的关系
  `strictOf r` 是 Mathlib 意义下的良序 `IsWellOrder`。`r` 在 `F_r` 上自反，所以这与 `r` 是自反的良序
  是一回事。序型是 Mathlib 的 `Ordinal.type`。`τ` 按 `r` 是否为良序关系分情形定义，这要判断一个命题，
  经过 Lean 的排中律。`𝒫(ℕ × ℕ) ≈ ℝ` 用 Mathlib 的 `Nat.pairEquiv`（`ℕ × ℕ ≈ ℕ`）和第 0.5 节的
  `AC.Sec05.real_equiv_set_nat`。
* 例 20.4：划分 `Π` 是 `relBlocks`，`W_α` 是 `wBlock α`，`relBlocks_isPartition` 证明它是划分。
* 定理 20.10：按正文。第 1 条只用到从 `𝒫(M)` 到 `U` 的单射 `S ↦ {(0,1), (1,0)} ∪ S`，它是正文的
  双射 `r ↦ r ∩ M` 的逆。
* 定理 20.11：按正文。`α_n` 是使 `j(β) ∉ G_n` 的最小的 `β`，由 Mathlib 的 `WellFounded.min` 取出。
-/

namespace AC.Ch20

open Ordinal Cardinal

/-! ## ω₁ -/

/-- 例 5.8：`ω₁` 是 `ℕ` 的 Hartogs 数 `ℵ(ℕ)`，即不能单射进 `ℕ` 的最小序数。 -/
noncomputable abbrev omega1 : Ordinal.{0} := Ch05.hartogs ℕ

/-- 例 5.8：`ℵ(ℕ)` 就是 Mathlib 的 `ω₁`。由第 5 章的 `AC.Ch05.hartogs_eq_ord_succ`，`ℵ(ℕ)` 是 `ℵ₀` 的
后继基数对应的序数。本章其余的证明不用这个等式。 -/
theorem omega1_eq : omega1 = ω₁ := by
  rw [omega1, Ch05.hartogs_eq_ord_succ, Cardinal.mk_nat, Cardinal.succ_aleph0, Cardinal.ord_aleph]

/-- 例 5.8 和定理 5.12：序数 `α` 小于 `ω₁`，当且仅当 `α` 能单射进 `ℕ`。 -/
theorem lt_omega1_iff (α : Ordinal.{0}) : α < omega1 ↔ Nonempty (Set.Iio α ↪ ℕ) :=
  (Ch05.hartogs_spec ℕ).1 α

/-- 定理 5.12：`ω₁` 不能单射进 `ℕ`。 -/
theorem omega1_not_embedding_nat : IsEmpty (Set.Iio omega1 ↪ ℕ) :=
  (Ch05.hartogs_spec ℕ).2.1

/-- 定理 20.6 的证明所用：`0 < ω₁`，空集能单射进 `ℕ`。 -/
theorem omega1_pos : (0 : Ordinal.{0}) < omega1 :=
  (lt_omega1_iff 0).2 ⟨⟨fun o => (not_lt_of_ge zero_le (Set.mem_Iio.1 o.2)).elim,
    fun o => (not_lt_of_ge zero_le (Set.mem_Iio.1 o.2)).elim⟩⟩

/-! ## 定理 20.6 -/

/-- 定理 20.6 的证明：`F_r = {m | (m, m) ∈ r}`。 -/
def fieldOf (r : Set (ℕ × ℕ)) : Set ℕ := {m | (m, m) ∈ r}

/-- 定理 20.6 的证明：`F_r` 上去掉对角线的关系，`a ≺ b` 当且仅当 `(a, b) ∈ r` 并且 `a ≠ b`。 -/
def strictOf (r : Set (ℕ × ℕ)) (a b : fieldOf r) : Prop := (a.1, b.1) ∈ r ∧ a ≠ b

/-- 定理 20.6 的证明：`r` 是良序关系，即 `r ⊆ F_r × F_r`，并且 `r` 是 `F_r` 上的良序；
后者写成 `strictOf r` 是 `F_r` 上的（严格的）良序。 -/
def IsWellOrderRel (r : Set (ℕ × ℕ)) : Prop :=
  (∀ p ∈ r, p.1 ∈ fieldOf r ∧ p.2 ∈ fieldOf r) ∧ IsWellOrder (fieldOf r) (strictOf r)

/-- 定理 20.6 的证明：良序关系 `r` 的序型小于 `ω₁`，因为 `F_r ⊆ ℕ`。 -/
theorem type_lt_omega1 {r : Set (ℕ × ℕ)} (h : IsWellOrderRel r) :
    @Ordinal.type _ (strictOf r) h.2 < omega1 := by
  rw [lt_omega1_iff]
  exact ⟨(@Ordinal.enum _ (strictOf r) h.2).toEquiv.toEmbedding.trans
    (Function.Embedding.subtype _)⟩

open Classical in
/-- 定理 20.6 的证明：`τ(r)`。`r` 是良序关系时是它的序型，否则是 `0`。 -/
noncomputable def tau (r : Set (ℕ × ℕ)) : Set.Iio omega1 :=
  if h : IsWellOrderRel r then ⟨@Ordinal.type _ (strictOf r) h.2, type_lt_omega1 h⟩
  else ⟨0, omega1_pos⟩

/-- 定理 20.6 的证明：`r` 是良序关系时，`τ(r)` 是它的序型。 -/
theorem tau_of_isWellOrderRel {r : Set (ℕ × ℕ)} (h : IsWellOrderRel r) :
    (tau r : Ordinal.{0}) = @Ordinal.type _ (strictOf r) h.2 := by
  simp only [tau, dite_eq_left h]

/-- 定理 20.6 的证明：对每个 `α < ω₁`，有序型为 `α` 的良序关系 `r`。`α` 可数，有单射
`e : α → ℕ`（对这一个 `α` 用存在量词消去），`r = {(e(β), e(γ)) : β ≤ γ < α}`。 -/
theorem exists_isWellOrderRel (α : Ordinal.{0}) (hα : α < omega1) :
    ∃ r : Set (ℕ × ℕ), ∃ h : IsWellOrderRel r, @Ordinal.type _ (strictOf r) h.2 = α := by
  obtain ⟨e₀⟩ := (lt_omega1_iff α).1 hα
  -- `α` 的元素写成与它序同构的良序集 `α.ToType` 的元素。
  let e : α.ToType ↪ ℕ := Ordinal.ToType.mk.symm.toEquiv.toEmbedding.trans e₀
  let r : Set (ℕ × ℕ) := {p | ∃ b c : α.ToType, b ≤ c ∧ p = (e b, e c)}
  have hmem : ∀ b c, b ≤ c → (e b, e c) ∈ r := fun b c h => ⟨b, c, h, rfl⟩
  have hr : ∀ b c, (e b, e c) ∈ r ↔ b ≤ c := by
    intro b c
    refine ⟨fun ⟨b', c', h, heq⟩ => ?_, hmem b c⟩
    simp only [Prod.mk.injEq] at heq
    rw [e.injective heq.1, e.injective heq.2]
    exact h
  -- `F_r = e[α]`。
  have hfield : ∀ m, m ∈ fieldOf r → ∃ b, e b = m := by
    rintro m ⟨b, c, _, heq⟩
    simp only [Prod.mk.injEq] at heq
    exact ⟨b, heq.1.symm⟩
  let φ : α.ToType → fieldOf r := fun b => ⟨e b, hmem b b le_rfl⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun b c h => e.injective (congrArg Subtype.val h), fun m => ?_⟩
    obtain ⟨b, hb⟩ := hfield m.1 m.2
    exact ⟨b, Subtype.ext hb⟩
  -- `e` 是从 `α` 到 `(F_r, r)` 的序同构。
  have hrel : ∀ b c, strictOf r (φ b) (φ c) ↔ b < c := by
    intro b c
    simp only [strictOf, φ, hr, ne_eq]
    constructor
    · rintro ⟨hle, hne⟩
      exact lt_of_le_of_ne hle fun h => hne (h ▸ rfl)
    · intro hlt
      exact ⟨hlt.le, fun h => hlt.ne (e.injective (congrArg Subtype.val h))⟩
  let iso : ((· < ·) : α.ToType → α.ToType → Prop) ≃r strictOf r :=
    ⟨Equiv.ofBijective φ hφ, fun {b c} => hrel b c⟩
  have hwo : IsWellOrder (fieldOf r) (strictOf r) := iso.symm.toRelEmbedding.isWellOrder
  have hwr : IsWellOrderRel r := by
    refine ⟨?_, hwo⟩
    rintro p ⟨b, c, _, rfl⟩
    exact ⟨hmem b b le_rfl, hmem c c le_rfl⟩
  refine ⟨r, hwr, ?_⟩
  rw [← Ordinal.type_toType α]
  exact Ordinal.type_eq.2 ⟨iso.symm⟩

/-- 定理 20.6 的证明：`τ` 是满射。 -/
theorem tau_surjective : Function.Surjective tau := by
  rintro ⟨α, hα⟩
  obtain ⟨r, h, hr⟩ := exists_isWellOrderRel α hα
  exact ⟨r, Subtype.ext ((tau_of_isWellOrderRel h).trans hr)⟩

/-- 定理 20.6：存在从 `𝒫(ℕ × ℕ)` 到 `ω₁` 的满射。 -/
theorem exists_surjective_omega1 :
    ∃ τ : Set (ℕ × ℕ) → Set.Iio omega1, Function.Surjective τ :=
  ⟨tau, tau_surjective⟩

/-- 定理 20.6 的证明最后一段：`𝒫(ℕ × ℕ) ≈ 𝒫(ℕ) ≈ ℝ`。 -/
theorem set_prod_equiv_real : Nonempty (Set (ℕ × ℕ) ≃ ℝ) := by
  obtain ⟨e⟩ := Sec05.real_equiv_set_nat
  exact ⟨(Equiv.setCongr Nat.pairEquiv).trans e.symm⟩

/-- 定理 20.6（因此）：`|ω₁| ≤* |ℝ|`，即 `ℵ₁ ≤* 2^ℵ₀`。 -/
theorem omega1_surjLE_real : SurjLE (Set.Iio omega1) ℝ := by
  obtain ⟨e⟩ := set_prod_equiv_real
  exact Or.inr ⟨tau ∘ e.symm, tau_surjective.comp e.symm.surjective⟩

/-! ## 例 20.4 -/

/-- 例 20.4：`W_α`，序型为 `α` 的良序关系组成的集合。 -/
def wBlock (α : Set.Iio omega1) : Set (Set (ℕ × ℕ)) :=
  {r | IsWellOrderRel r ∧ tau r = α}

/-- 例 20.4：划分 `Π`。不是良序关系的 `r` 单独成一块 `{r}`，良序关系按序型分块 `W_α`。 -/
def relBlocks : Set (Set (Set (ℕ × ℕ))) :=
  {B | (∃ r, ¬ IsWellOrderRel r ∧ B = {r}) ∨ ∃ α, B = wBlock α}

/-- 例 20.4：由定理 20.6 的证明，每个 `W_α` 非空。 -/
theorem wBlock_nonempty (α : Set.Iio omega1) : (wBlock α).Nonempty := by
  obtain ⟨r, h, hr⟩ := exists_isWellOrderRel α.1 α.2
  exact ⟨r, h, Subtype.ext ((tau_of_isWellOrderRel h).trans hr)⟩

open Classical in
/-- 例 20.4：关系 `r` 所在的块。 -/
noncomputable def blockOf (r : Set (ℕ × ℕ)) : Set (Set (ℕ × ℕ)) :=
  if IsWellOrderRel r then wBlock (tau r) else {r}

/-- 例 20.4：`r` 属于它所在的块，这个块属于 `Π`。 -/
theorem mem_blockOf (r : Set (ℕ × ℕ)) : r ∈ blockOf r ∧ blockOf r ∈ relBlocks := by
  by_cases h : IsWellOrderRel r
  · simp only [blockOf, h, ↓reduceIte]
    exact ⟨⟨h, rfl⟩, Or.inr ⟨_, rfl⟩⟩
  · simp only [blockOf, h, ↓reduceIte]
    exact ⟨rfl, Or.inl ⟨r, h, rfl⟩⟩

/-- 例 20.4：`Π` 中含有 `r` 的块就是 `r` 所在的块。 -/
theorem eq_blockOf {B : Set (Set (ℕ × ℕ))} (hB : B ∈ relBlocks) {r : Set (ℕ × ℕ)} (hr : r ∈ B) :
    B = blockOf r := by
  rcases hB with ⟨r', hr', rfl⟩ | ⟨α, rfl⟩
  · rw [Set.mem_singleton_iff.1 hr]
    simp only [blockOf, hr', ↓reduceIte]
  · simp only [blockOf, hr.1, hr.2, ↓reduceIte]

/-- 例 20.4：`Π` 是 `𝒫(ℕ × ℕ)` 的划分。 -/
theorem relBlocks_isPartition : Ch02.IsPartition relBlocks := by
  refine ⟨?_, ?_, ?_⟩
  · rintro B (⟨r, _, rfl⟩ | ⟨α, rfl⟩)
    · exact Set.singleton_nonempty r
    · exact wBlock_nonempty α
  · intro B hB B' hB' hne
    rw [Set.disjoint_left]
    intro r hr hr'
    exact hne ((eq_blockOf hB hr).trans (eq_blockOf hB' hr').symm)
  · exact Set.eq_univ_of_forall fun r => Set.mem_sUnion.2 ⟨_, (mem_blockOf r).2, (mem_blockOf r).1⟩

/-! ## 定理 20.10 -/

/-- 定理 20.10 的证明：同时含 `(0,1)` 和 `(1,0)` 的关系不是良序关系，因为它不反对称。 -/
theorem not_isWellOrderRel {r : Set (ℕ × ℕ)} (h01 : ((0 : ℕ), (1 : ℕ)) ∈ r)
    (h10 : ((1 : ℕ), (0 : ℕ)) ∈ r) : ¬ IsWellOrderRel r := by
  rintro ⟨hsub, hwo⟩
  have h0 : (0 : ℕ) ∈ fieldOf r := (hsub _ h01).1
  have h1 : (1 : ℕ) ∈ fieldOf r := (hsub _ h01).2
  have hne : (⟨0, h0⟩ : fieldOf r) ≠ ⟨1, h1⟩ := fun h => absurd (congrArg Subtype.val h) (by simp)
  have := hwo
  exact asymm (r := strictOf r) ⟨h01, hne⟩ ⟨h10, hne.symm⟩

/-- 定理 20.10 第 1 条：`|𝒫(ℕ × ℕ)| ≤ |Π|`，并且 `|Π| ≤* |𝒫(ℕ × ℕ)|`。 -/
theorem relBlocks_first :
    Nonempty (Set (ℕ × ℕ) ↪ relBlocks) ∧ SurjLE relBlocks (Set (ℕ × ℕ)) := by
  refine ⟨?_, surjLE_of_isPartition relBlocks_isPartition⟩
  -- `M = (ℕ × ℕ) ∖ {(0,1), (1,0)}`。
  let M : Set (ℕ × ℕ) := {p | p ≠ (0, 1) ∧ p ≠ (1, 0)}
  -- `M` 是可数集 `ℕ × ℕ` 的子集，由定理 0.5.5 可数。
  have hMc : Sec05.IsCountable M := Sec05.isCountable_subset M (Or.inr ⟨Nat.pairEquiv⟩)
  -- `M` 是无穷集：`n ↦ (n + 2, 0)` 是从 `ℕ` 到 `M` 的单射。
  have hMinf : ¬ Finite M := by
    intro hfin
    have hemb : Nonempty (ℕ ↪ M) := ⟨⟨fun n => ⟨(n + 2, 0), by simp, by simp⟩,
      fun a b h => by simpa using congrArg (fun p : M => p.1.1) h⟩⟩
    exact Sec05.nat_infinite.2 (Sec05.finite_of_embedding hemb hfin)
  -- 于是 `M ≈ ℕ ≈ ℕ × ℕ`，`𝒫(ℕ × ℕ) ≈ 𝒫(M)`。
  obtain ⟨eM⟩ := hMc.resolve_left hMinf
  let e : Set (ℕ × ℕ) ≃ Set M := Equiv.setCongr (eM.trans Nat.pairEquiv.symm).symm
  -- `S ↦ {(0,1), (1,0)} ∪ S` 是从 `𝒫(M)` 到 `U` 的单射，它的值都不是良序关系，各自单独成块。
  let g : Set M → Set (ℕ × ℕ) := fun S => insert (0, 1) (insert (1, 0) (Subtype.val '' S))
  have hg01 : ∀ S, ((0 : ℕ), (1 : ℕ)) ∈ g S := fun S => Set.mem_insert _ _
  have hg10 : ∀ S, ((1 : ℕ), (0 : ℕ)) ∈ g S := fun S =>
    Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hginj : Function.Injective g := by
    intro S S' h
    ext m
    have key : ∀ T : Set M, m.1 ∈ g T ↔ m ∈ T := by
      intro T
      simp only [g, Set.mem_insert_iff, Set.mem_image]
      constructor
      · rintro (h | h | ⟨m', hm', heq⟩)
        · exact absurd h m.2.1
        · exact absurd h m.2.2
        · exact Subtype.ext heq ▸ hm'
      · intro hm
        exact Or.inr (Or.inr ⟨m, hm, rfl⟩)
    rw [← key S, ← key S', h]
  let F : Set (ℕ × ℕ) → relBlocks := fun r =>
    ⟨{g (e r)}, Or.inl ⟨g (e r), not_isWellOrderRel (hg01 _) (hg10 _), rfl⟩⟩
  refine ⟨⟨F, fun r r' h => ?_⟩⟩
  have h' : ({g (e r)} : Set (Set (ℕ × ℕ))) = {g (e r')} := congrArg Subtype.val h
  exact e.injective (hginj (Set.singleton_eq_singleton_iff.1 h'))

/-- 定理 20.10 第 2 条：如果 `|Π| ≤ |𝒫(ℕ × ℕ)|`，那么 `|ω₁| ≤ |ℝ|`。`α ↦ W_α` 是从 `ω₁` 到 `Π` 的
单射。 -/
theorem omega1_embedding_real_of_relBlocks (h : Nonempty (relBlocks ↪ Set (ℕ × ℕ))) :
    Nonempty (Set.Iio omega1 ↪ ℝ) := by
  obtain ⟨k⟩ := h
  obtain ⟨e⟩ := set_prod_equiv_real
  -- `W_α` 非空并且两两不相交。
  have hW : Function.Injective fun α => (⟨wBlock α, Or.inr ⟨α, rfl⟩⟩ : relBlocks) := by
    intro α β hαβ
    have h' : wBlock α = wBlock β := congrArg Subtype.val hαβ
    obtain ⟨r, hr⟩ := wBlock_nonempty α
    have hr' : r ∈ wBlock β := h' ▸ hr
    exact hr.2.symm.trans hr'.2
  exact ⟨(⟨_, hW⟩ : Set.Iio omega1 ↪ relBlocks).trans (k.trans e.toEmbedding)⟩

/-- 定理 20.10 最后一句：如果 `ω₁` 不能单射进 `ℝ`，那么 `|𝒫(ℕ × ℕ)| < |Π|`，对偶 Cantor–Bernstein
定理和划分原理都不成立。 -/
theorem relBlocks_larger (h : IsEmpty (Set.Iio omega1 ↪ ℝ)) :
    (Nonempty (Set (ℕ × ℕ) ↪ relBlocks) ∧ ¬ Nonempty (Set (ℕ × ℕ) ≃ relBlocks)) ∧
      ¬ DualCantorBernstein.{0} ∧ ¬ PartitionPrinciple.{0} := by
  -- 由第 2 条，`|Π| ≤ |𝒫(ℕ × ℕ)|` 不成立。
  have hnot : ¬ Nonempty (relBlocks ↪ Set (ℕ × ℕ)) := fun hk =>
    (omega1_embedding_real_of_relBlocks hk).elim h.false
  have hlt : Nonempty (Set (ℕ × ℕ) ↪ relBlocks) ∧ ¬ Nonempty (Set (ℕ × ℕ) ≃ relBlocks) :=
    ⟨relBlocks_first.1, fun ⟨e⟩ => hnot ⟨e.symm.toEmbedding⟩⟩
  -- 由定理 20.9，对偶 Cantor–Bernstein 定理不成立，于是划分原理也不成立。
  have hD : ¬ DualCantorBernstein.{0} := fun hD =>
    no_larger_partition_of_dualCantorBernstein hD _ _ relBlocks_isPartition hlt
  exact ⟨hlt, hD, fun hPP => hD (dualCantorBernstein_of_partitionPrinciple hPP)⟩

/-! ## 定理 20.11 -/

/-- 定理 20.11 的证明：`ℝ^ℕ ≈ 𝒫(ℕ × ℕ)`。`b : ℝ → 𝒫(ℕ)` 是双射，
`(x_n) ↦ {(n, k) : k ∈ b(x_n)}`。 -/
theorem seq_equiv_set_prod : Nonempty ((ℕ → ℝ) ≃ Set (ℕ × ℕ)) := by
  obtain ⟨b⟩ := Sec05.real_equiv_set_nat
  exact ⟨{ toFun := fun x => {p | p.2 ∈ b (x p.1)}
           invFun := fun S n => b.symm {k | (n, k) ∈ S}
           left_inv := fun x => funext fun n => by
             simp only [Set.mem_ofPred_eq, Set.ofPred_mem_eq, Equiv.symm_apply_apply]
           right_inv := fun S => by
             ext p
             simp only [Set.mem_ofPred_eq, Equiv.apply_symm_apply] }⟩

/-- 定理 20.11：设 `ℝ` 是可数多个可数集 `A n` 的并集，则不存在从 `ω₁` 到 `ℝ` 的单射。 -/
theorem not_omega1_embedding_real
    (hA : ∃ A : ℕ → Set ℝ, (∀ n, Sec05.IsCountable (A n)) ∧ ⋃ n, A n = Set.univ) :
    IsEmpty (Set.Iio omega1 ↪ ℝ) := by
  obtain ⟨A, hAc, hAU⟩ := hA
  -- 取一个双射 `φ : ℝ^ℕ → ℝ`，`F_n = φ⁻¹[A_n]`，它们的并是 `ℝ^ℕ`，每个 `F_n` 可数。
  obtain ⟨e₁⟩ := seq_equiv_set_prod
  obtain ⟨e₂⟩ := set_prod_equiv_real
  let φ : (ℕ → ℝ) ≃ ℝ := e₁.trans e₂
  let F : ℕ → Set (ℕ → ℝ) := fun n => φ ⁻¹' A n
  have hFU : ∀ u, ∃ n, u ∈ F n := fun u => by
    have hu : φ u ∈ ⋃ n, A n := hAU.symm ▸ Set.mem_univ (φ u)
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hu
    exact ⟨n, hn⟩
  have hFc : ∀ n, Nonempty (F n ↪ ℕ) := fun n => by
    obtain ⟨k⟩ := (Sec05.isCountable_iff_embedding _).1 (hAc n)
    exact ⟨⟨fun u => k ⟨φ u.1, u.2⟩, fun u v h => Subtype.ext (φ.injective
      (congrArg Subtype.val (k.injective h)))⟩⟩
  refine ⟨fun j => ?_⟩
  -- `G_n`：`F_n` 中的序列出现过的实数。
  let G : ℕ → Set ℝ := fun n => {x | ∃ u ∈ F n, ∃ k, u k = x}
  -- 每个 `G_n` 可数：`F_n` 为空时 `G_n` 为空；否则取从 `ℕ` 到 `F_n` 的满射 `e`，
  -- `(i, k) ↦ e(i)(k)` 是从 `ℕ × ℕ` 到 `G_n` 的满射。
  have hGc : ∀ n, Nonempty (G n ↪ ℕ) := by
    intro n
    rcases (Sec05.embedding_iff_surjective (F n)).1 (hFc n) with hE | ⟨s, hs⟩
    · refine ⟨⟨fun x => (hE.false ⟨x.2.choose, x.2.choose_spec.1⟩).elim,
        fun x => (hE.false ⟨x.2.choose, x.2.choose_spec.1⟩).elim⟩⟩
    · refine (Sec05.embedding_iff_surjective (G n)).2 (Or.inr ⟨fun m =>
        ⟨(s (Nat.unpair m).1).1 (Nat.unpair m).2, _, (s (Nat.unpair m).1).2, _, rfl⟩, ?_⟩)
      rintro ⟨x, u, hu, k, rfl⟩
      obtain ⟨i, hi⟩ := hs ⟨u, hu⟩
      refine ⟨Nat.pair i k, Subtype.ext ?_⟩
      simp only [Nat.unpair_pair, hi]
  -- `{β < ω₁ : j(β) ∈ G_n}` 经 `j` 单射进 `G_n`，可数，所以不是 `ω₁`。
  have hex : ∀ n, {β : Set.Iio omega1 | j β ∉ G n}.Nonempty := by
    intro n
    by_contra hall
    rw [Set.not_nonempty_iff_eq_empty] at hall
    have hin : ∀ β, j β ∈ G n := fun β => by
      by_contra hβ
      exact (Set.eq_empty_iff_forall_notMem.1 hall) β hβ
    obtain ⟨k⟩ := hGc n
    exact omega1_not_embedding_nat.false
      ((⟨fun β => ⟨j β, hin β⟩, fun β β' h => j.injective (congrArg Subtype.val h)⟩ :
        Set.Iio omega1 ↪ G n).trans k)
  -- `α_n` 是使 `j(β) ∉ G_n` 的最小的 `β`，`h(n) = j(α_n)`。
  let α : ℕ → Set.Iio omega1 := fun n => wellFounded_lt.min _ (hex n)
  let h : ℕ → ℝ := fun n => j (α n)
  -- `h ∈ ℝ^ℕ`，所以有 `m` 使 `h ∈ F_m`，于是 `h(m) ∈ G_m`，与 `α_m` 的取法矛盾。
  obtain ⟨m, hm⟩ := hFU h
  exact wellFounded_lt.min_mem _ (hex m) ⟨h, hm, m, rfl⟩

end AC.Ch20
