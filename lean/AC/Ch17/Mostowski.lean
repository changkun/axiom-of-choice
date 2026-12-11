import AC.Ch17.AtomSets
import AC.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Mostowski 有序模型（例 17.4，引理 17.5，定理 17.4）

原子组成的集合是 `ℚ`：有理数 `q` 就是正文的原子 `a_q`，`<_M` 是 `ℚ` 上通常的顺序。这相当于正文
取定的从 `ℚ` 到 `A` 的双射。`orderGroup` 是保持顺序的置换组成的群，模型是 `mostowskiU`。
`SameSegment E p q` 说 `p`、`q` 都不在 `E` 中，并且 `E` 中没有点在它们之间，即它们在 `E` 分出的
同一段中。例 17.4 的分段一次函数是 `bump l r a b`：在 `l` 以左和 `r` 以右是恒等映射，在 `[l, a]` 和
`[a, r]` 上是一次函数，把 `a` 送到 `b`。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里
Lean 没有检查选择公理的使用。
-/

namespace AC.Ch17

open Obj

/-- 17.5 节：保持顺序 `<_M` 的置换组成的群。 -/
def orderGroup : Subgroup (Equiv.Perm ℚ) where
  carrier := {π | StrictMono π}
  one_mem' := strictMono_id
  mul_mem' := fun hπ hσ => hπ.comp hσ
  inv_mem' := fun {π} hπ p q hpq => by
    rw [← hπ.lt_iff_lt]; simpa using hpq

/-- 17.5 节：Mostowski 有序模型。 -/
def mostowskiU : Set (Obj ℚ) := U orderGroup (finSupp orderGroup)

/-- 17.5 节：Mostowski 有序模型用的是正规滤子（引理 17.2）。 -/
theorem isNormalFilter_mostowski : IsNormalFilter orderGroup (finSupp orderGroup) :=
  isNormalFilter_finSupp orderGroup

/-! ### 例 17.4：保持顺序的分段一次函数 -/

/-- 例 17.4：在 `l` 以左和 `r` 以右是恒等映射，在 `[l, a]` 上是把 `l`、`a` 送到 `l`、`b` 的一次函数，
在 `[a, r]` 上是把 `a`、`r` 送到 `b`、`r` 的一次函数。 -/
noncomputable def bump (l r a b : ℚ) (x : ℚ) : ℚ :=
  if x ≤ l then x
  else if x ≤ a then l + (x - l) * ((b - l) / (a - l))
  else if x < r then b + (x - a) * ((r - b) / (r - a))
  else x

/-- 例 17.4：`l < a, b < r` 时，`bump l r a b` 严格递增：两段的斜率都是正有理数。 -/
theorem bump_strictMono {l r a b : ℚ} (hla : l < a) (har : a < r) (hlb : l < b) (hbr : b < r) :
    StrictMono (bump l r a b) := by
  have hs1 : 0 < (b - l) / (a - l) := div_pos (by linarith) (by linarith)
  have hs2 : 0 < (r - b) / (r - a) := div_pos (by linarith) (by linarith)
  have e1 : (a - l) * ((b - l) / (a - l)) = b - l := by field_simp
  have e2 : (r - a) * ((r - b) / (r - a)) = r - b := by field_simp
  set s1 := (b - l) / (a - l)
  set s2 := (r - b) / (r - a)
  intro x y hxy
  unfold bump
  split_ifs <;> nlinarith [mul_pos (sub_pos.2 hxy) hs1, mul_pos (sub_pos.2 hxy) hs2]

/-- 例 17.4：`bump l r b a` 是 `bump l r a b` 的逆映射。 -/
theorem bump_bump {l r a b : ℚ} (hla : l < a) (har : a < r) (hlb : l < b) (hbr : b < r) (x : ℚ) :
    bump l r b a (bump l r a b x) = x := by
  have hs1 : 0 < (b - l) / (a - l) := div_pos (by linarith) (by linarith)
  have hs2 : 0 < (r - b) / (r - a) := div_pos (by linarith) (by linarith)
  have e1 : (a - l) * ((b - l) / (a - l)) = b - l := by field_simp
  have e2 : (r - a) * ((r - b) / (r - a)) = r - b := by field_simp
  have f1 : (b - l) / (a - l) * ((a - l) / (b - l)) = 1 := by field_simp
  have f2 : (r - b) / (r - a) * ((r - a) / (r - b)) = 1 := by field_simp
  set s1 := (b - l) / (a - l)
  set s2 := (r - b) / (r - a)
  set t1 := (a - l) / (b - l)
  set t2 := (r - a) / (r - b)
  unfold bump
  have h1 : a - l ≠ 0 := by linarith
  have h2 : b - l ≠ 0 := by linarith
  have h3 : r - a ≠ 0 := by linarith
  have h4 : r - b ≠ 0 := by linarith
  split_ifs
  all_goals try rfl
  all_goals try (exfalso; nlinarith [mul_pos (sub_pos.2 hla) hs1])
  all_goals field_simp
  all_goals ring

/-- 例 17.4：`bump l r a b` 把 `a` 送到 `b`。 -/
theorem bump_self {l r a b : ℚ} (hla : l < a) : bump l r a b a = b := by
  have : a - l ≠ 0 := by linarith
  simp only [bump, not_le.2 hla, le_refl, ↓reduceIte]
  field_simp
  ring

/-- 例 17.4：`bump l r a b` 不动 `l` 以左的点。 -/
theorem bump_of_le {l r a b x : ℚ} (hx : x ≤ l) : bump l r a b x = x := by
  simp [bump, hx]

/-- 例 17.4：`bump l r a b` 不动 `r` 以右的点。 -/
theorem bump_of_ge {l r a b x : ℚ} (hla : l < a) (har : a < r) (hx : r ≤ x) : bump l r a b x = x := by
  have h₁ : ¬ x ≤ l := by linarith
  have h₂ : ¬ x ≤ a := by linarith
  have h₃ : ¬ x < r := by linarith
  simp [bump, h₁, h₂, h₃]

/-- 例 17.4：`bump l r a b` 作为 `ℚ` 的置换，它保持顺序。 -/
noncomputable def bumpPerm {l r a b : ℚ} (hla : l < a) (har : a < r) (hlb : l < b) (hbr : b < r) :
    Equiv.Perm ℚ :=
  ⟨bump l r a b, bump l r b a, bump_bump hla har hlb hbr, bump_bump hlb hbr hla har⟩

/-! ### 引理 17.5 -/

/-- 引理 17.5：`p`、`q` 在有限集 `E` 分出的同一段中：都不在 `E` 中，`E` 中没有点在它们之间。 -/
def SameSegment (E : Set ℚ) (p q : ℚ) : Prop := p ∉ E ∧ q ∉ E ∧ ∀ e ∈ E, e < p ↔ e < q

/-- 引理 17.5 第 1 条：`<_M` 作为对象，即满足 `p < q` 的有序对 `(a_p, a_q)` 组成的集合。 -/
noncomputable abbrev ltObj : Obj ℚ := relObj (· < ·)

/-- 引理 17.5 第 1 条：`<_M` 属于 `U`，所以在 `U` 中 `A` 可线序化：`≤_M` 属于 `U`，它是 `A` 上的线序。 -/
theorem mostowski_ltObj_mem :
    ltObj ∈ mostowskiU ∧ ∃ R ∈ mostowskiU, IsLinearOrderOn R atoms :=
  ⟨relObj_mem_U isNormalFilter_mostowski fun _ hπ _ _ => (hπ : StrictMono _).lt_iff_lt,
    leObj, relObj_mem_U isNormalFilter_mostowski fun _ hπ _ _ => (hπ : StrictMono _).le_iff_le,
    isLinearOrderOn_leObj⟩

/-- 引理 17.5 第 2 条：对同一段中的任意两个原子 `p`、`q`，有 `π ∈ fix_G(E)` 使 `π p = q`。 -/
theorem exists_fix_move {E : Set ℚ} (hE : E.Finite) {p q : ℚ} (h : SameSegment E p q) :
    ∃ π ∈ fix orderGroup E, π p = q := by
  classical
  obtain ⟨hp, hq, hpq⟩ := h
  -- `l` 是 `E` 在 `p` 之前的点和 `min p q - 1` 中最大的，`r` 是 `E` 在 `p` 之后的点和 `max p q + 1` 中最小的。
  set L : Finset ℚ := insert (min p q - 1) (hE.toFinset.filter (· < p))
  set R : Finset ℚ := insert (max p q + 1) (hE.toFinset.filter (p < ·))
  have hL : L.Nonempty := Finset.insert_nonempty _ _
  have hR : R.Nonempty := Finset.insert_nonempty _ _
  have hlpq : L.max' hL < min p q := by
    rw [Finset.max'_lt_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · linarith
    · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hy
      exact lt_min hy.2 ((hpq y hy.1).1 hy.2)
  have hrpq : max p q < R.min' hR := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · linarith
    · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hy
      refine max_lt hy.2 (lt_of_le_of_ne (not_lt.1 fun hyq => ?_) fun hyq => hq (hyq ▸ hy.1))
      exact (not_lt.2 hy.2.le) ((hpq y hy.1).2 hyq)
  have hla : L.max' hL < p := lt_of_lt_of_le hlpq (min_le_left _ _)
  have hlb : L.max' hL < q := lt_of_lt_of_le hlpq (min_le_right _ _)
  have har : p < R.min' hR := lt_of_le_of_lt (le_max_left _ _) hrpq
  have hbr : q < R.min' hR := lt_of_le_of_lt (le_max_right _ _) hrpq
  refine ⟨bumpPerm hla har hlb hbr, mem_fix.2 ⟨bump_strictMono hla har hlb hbr, fun e he => ?_⟩,
    bump_self hla⟩
  -- `E` 的每个点在 `l` 以左或 `r` 以右，`bump` 不动它。
  change bump _ _ p q e = e
  rcases lt_or_gt_of_ne (fun h : e = p => hp (h ▸ he)) with hep | hep
  · exact bump_of_le (Finset.le_max' _ _ (Finset.mem_insert_of_mem (by simpa using ⟨he, hep⟩)))
  · exact bump_of_ge hla har (Finset.min'_le _ _ (Finset.mem_insert_of_mem (by simpa using ⟨he, hep⟩)))

/-- 引理 17.5 第 3 条的证明：保持顺序并且不动 `E` 的置换把每个原子留在它的段中。 -/
theorem sameSegment_apply {E : Set ℚ} {π : Equiv.Perm ℚ} (hπ : π ∈ fix orderGroup E) {p : ℚ}
    (hp : p ∉ E) : SameSegment E p (π p) := by
  obtain ⟨hmono, hfix⟩ := mem_fix.1 hπ
  have hmono : StrictMono π := hmono
  refine ⟨hp, fun h => hp ?_, fun e he => ?_⟩
  · have := hfix _ h
    rwa [π.injective this] at h
  · conv_rhs => rw [← hfix e he]
    exact hmono.lt_iff_lt.symm

/-- 引理 17.5 第 3 条：设 `S ⊆ A`。`E` 是 `S` 的支撑，当且仅当 `S` 是若干段与 `E` 的若干个元素的并，
即同一段中的两个原子同时属于或同时不属于 `S`。 -/
theorem mostowski_support_iff {E : Set ℚ} (hE : E.Finite) {S : Obj ℚ} (hS : IsSet S)
    (hSA : Subset S atoms) :
    IsSupport orderGroup E S ↔ ∀ p q, SameSegment E p q → (atom p ∈ S ↔ atom q ∈ S) := by
  rw [eq_ofAtoms hS hSA, isSupport_ofAtoms_iff]
  simp only [atom_mem_ofAtoms, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, h⟩ p q hpq
    obtain ⟨π, hπ, rfl⟩ := exists_fix_move hE hpq
    exact (h π hπ p).symm
  · intro h
    refine ⟨hE, fun π hπ p => ?_⟩
    by_cases hp : p ∈ E
    · rw [(mem_fix.1 hπ).2 p hp]
    · exact (h _ _ (sameSegment_apply hπ hp)).symm

/-- 引理 17.5 第 4 条的证明所用：在 `E` 的全部元素之后的那一段（`E = ∅` 时是 `A`）。 -/
def lastSegment (E : Set ℚ) : Set ℚ := {q | ∀ e ∈ E, e < q}

/-- 引理 17.5 第 4 条的证明所用：最后一段以 `E` 为支撑。 -/
theorem isSupport_lastSegment {E : Set ℚ} (hE : E.Finite) :
    IsSupport orderGroup E (ofAtoms (lastSegment E)) := by
  refine (mostowski_support_iff hE (isSet_ofAtoms _) (ofAtoms_subset_atoms _)).2 fun p q h => ?_
  simp only [atom_mem_ofAtoms, lastSegment, Set.mem_ofPred_eq]
  exact ⟨fun hp e he => (h.2.2 e he).1 (hp e he), fun hq e he => (h.2.2 e he).2 (hq e he)⟩

/-- 引理 17.5 第 4 条的证明所用：最后一段中有原子。 -/
theorem lastSegment_nonempty {E : Set ℚ} (hE : E.Finite) : (lastSegment E).Nonempty := by
  obtain ⟨b, hb⟩ := hE.bddAbove
  exact ⟨b + 1, fun e he => lt_of_le_of_lt (hb he) (by linarith)⟩

/-- 引理 17.5 第 4 条：`A` 在类 `C` 中的非空子集组成的集合。 -/
noncomputable def nonemptySubsetsIn (C : Set (Obj ℚ)) : Obj ℚ :=
  sep (powersetIn C atoms) fun S => ∃ z, z ∈ S

/-- 引理 17.5 第 4 条：`S ∈ D` 当且仅当 `S` 是 `A` 的属于 `U` 的非空子集。 -/
theorem mem_nonemptySubsetsIn {C : Set (Obj ℚ)} {S : Obj ℚ} :
    S ∈ nonemptySubsetsIn C ↔ (IsSet S ∧ Subset S atoms) ∧ S ∈ C ∧ ∃ z, z ∈ S := by
  simp only [nonemptySubsetsIn, powersetIn, mem_sep, mem_powerset, and_assoc]
  rfl

/-- 引理 17.5 第 4 条：`A` 在 `U` 中的非空子集组成的集合 `D` 属于 `U`。 -/
theorem mostowski_D_mem : nonemptySubsetsIn mostowskiU ∈ mostowskiU := by
  have hF := isNormalFilter_mostowski
  refine mem_U_iff.2 ⟨isSymmetric_of_forall hF fun π hπ => ?_, fun S hS =>
    (mem_nonemptySubsetsIn.1 hS).2.1⟩
  refine smul_eq_of_mem_iff π (isSet_sep _ _) (isSet_sep _ _) fun z => ?_
  rw [mem_nonemptySubsetsIn, mem_nonemptySubsetsIn, isSet_smul_iff]
  have h₁ : Subset (π⁻¹ • z) atoms ↔ Subset z atoms := by
    constructor
    · intro h w hw
      have := h _ ((smul_mem_smul_iff π⁻¹).2 hw)
      rwa [← smul_atoms π⁻¹, smul_mem_smul_iff] at this
    · intro h w hw
      rw [mem_smul_iff, inv_inv] at hw
      have := (smul_mem_smul_iff π⁻¹).2 (h _ hw)
      rwa [smul_atoms, inv_smul_smul] at this
  have h₂ : (∃ w, w ∈ π⁻¹ • z) ↔ ∃ w, w ∈ z :=
    ⟨fun ⟨w, hw⟩ => ⟨π • w, by rwa [mem_smul_iff, inv_inv] at hw⟩,
      fun ⟨w, hw⟩ => ⟨π⁻¹ • w, (smul_mem_smul_iff _).2 hw⟩⟩
  rw [h₁, h₂]
  unfold mostowskiU
  rw [smul_mem_U_iff hF (orderGroup.inv_mem hπ)]

/-- 引理 17.5 第 4 条：在 Mostowski 有序模型中，`A` 的非空子集组成的集合 `D` 没有选择函数。 -/
theorem mostowski_no_choice :
    ¬ ∃ g ∈ mostowskiU, IsChoiceFunction g (nonemptySubsetsIn mostowskiU) := by
  classical
  have hF := isNormalFilter_mostowski
  rintro ⟨g, hgU, hg, hgx⟩
  obtain ⟨E, hE⟩ := isSymmetric_finSupp_iff.1 (mem_U_iff.1 hgU).1
  -- `S` 是 `E` 之后的那一段，它以 `E` 为支撑，属于 `D`。
  set S := ofAtoms (lastSegment E)
  have hSsupp := isSupport_lastSegment hE.1
  have hSU : S ∈ mostowskiU := (ofAtoms_mem_U_iff hF _).2 (isSymmetric_finSupp_iff.2 ⟨E, hSsupp⟩)
  obtain ⟨q₀, hq₀⟩ := lastSegment_nonempty hE.1
  have hSD : S ∈ nonemptySubsetsIn mostowskiU := mem_nonemptySubsetsIn.2
    ⟨⟨isSet_ofAtoms _, ofAtoms_subset_atoms _⟩, hSU, ⟨atom q₀, atom_mem_ofAtoms.2 hq₀⟩⟩
  obtain ⟨v, hv⟩ := (hg.2 S).1 hSD
  obtain ⟨q, hq, rfl⟩ := mem_ofAtoms.1 (hgx _ _ hv)
  -- 把 `g(S) = a_q` 移到 `S` 中的另一个原子 `a_{q+1}`。
  have hqE : q ∉ E := fun h => lt_irrefl q (hq q h)
  have hq1 : q + 1 ∈ lastSegment E := fun e he => lt_trans (hq e he) (by linarith)
  have hseg : SameSegment E q (q + 1) :=
    ⟨hqE, fun h => lt_irrefl _ (hq1 _ h), fun e he => ⟨fun _ => hq1 e he, fun _ => hq e he⟩⟩
  obtain ⟨π, hπ, hπq⟩ := exists_fix_move hE.1 hseg
  have h₁ := opair_smul_mem_of_isSupport hE hπ hv
  rw [smul_eq_of_isSupport hSsupp hπ, smul_atom, hπq] at h₁
  have := atom_inj.1 (hg.1.2.2 _ _ _ hv h₁)
  linarith

/-! ### 引理 17.5 第 4 条最后一句：`A` 在 `U` 中不能良序化 -/

/-- 引理 17.5 第 4 条的证明所用：`S` 对 `R` 的最小元（存在时）。 -/
noncomputable def leastIn {A : Type*} (R S : Obj A) : Obj A := by
  classical
  exact if h : ∃ m ∈ S, ∀ s ∈ S, opair m s ∈ R then h.choose else empty

/-- 引理 17.5 第 4 条的证明所用：最小元存在时，`leastIn R S` 是最小元。 -/
theorem leastIn_spec {A : Type*} {R S : Obj A} (h : ∃ m ∈ S, ∀ s ∈ S, opair m s ∈ R) :
    leastIn R S ∈ S ∧ ∀ s ∈ S, opair (leastIn R S) s ∈ R := by
  classical
  simp only [leastIn, h, ↓reduceDIte]
  exact h.choose_spec

/-- 引理 17.5 第 4 条的证明所用：反对称的关系的最小元是唯一的。 -/
theorem leastIn_unique {A : Type*} {R S m : Obj A}
    (hR : ∀ x y, opair x y ∈ R → opair y x ∈ R → x = y)
    (hm : m ∈ S ∧ ∀ s ∈ S, opair m s ∈ R) : leastIn R S = m := by
  have h := leastIn_spec ⟨m, hm⟩
  exact hR _ _ (h.2 m hm.1) (hm.2 _ h.1)

/-- 引理 17.5 第 4 条：在 Mostowski 有序模型中，`A` 不能良序化：如果 `R ∈ U` 是 `A` 上的线序，
`A` 的每个属于 `U` 的非空子集都有最小元，那么"取每个非空子集的最小元"是 `D` 的选择函数。 -/
theorem mostowski_not_wellOrderable :
    ¬ ∃ R ∈ mostowskiU, IsWellOrderOnIn mostowskiU R atoms := by
  classical
  have hF := isNormalFilter_mostowski
  rintro ⟨R, hRU, hR, hRmin⟩
  set D := nonemptySubsetsIn mostowskiU
  have hDU := mostowski_D_mem
  have hex : ∀ S ∈ D, ∃ m ∈ S, ∀ s ∈ S, opair m s ∈ R := fun S hS => by
    obtain ⟨⟨hS, hSA⟩, hSU, hne⟩ := mem_nonemptySubsetsIn.1 hS
    exact hRmin S hSU hS hSA hne
  -- `g = {(S, min S) : S ∈ D}`。
  set g := image D fun S => opair S (leastIn R S)
  apply mostowski_no_choice
  refine ⟨g, mem_U_iff.2 ⟨?_, fun p hp => ?_⟩, ⟨⟨isSet_image _ _, fun p hp => ?_, ?_⟩, ?_⟩, ?_⟩
  · -- `g` 以 `sym(R) ∩ sym(D)` 中的置换为不动的置换。
    refine isSymmetric_of_le hF (sym_inf_mem hF (mem_U_iff.1 hRU).1 (mem_U_iff.1 hDU).1)
      fun π hπ => ?_
    have hπR : π • R = R := (mem_sym.1 (Subgroup.mem_inf.1 hπ).1).2
    have hπD : π • D = D := (mem_sym.1 (Subgroup.mem_inf.1 hπ).2).2
    rw [smul_image, hπD]
    refine image_congr fun S hS => ?_
    have hS' : π⁻¹ • S ∈ D := by rw [← mem_smul_iff, hπD]; exact hS
    rw [smul_opair, smul_inv_smul]
    have hm := leastIn_spec (hex _ hS')
    have : leastIn R S = π • leastIn R (π⁻¹ • S) := by
      refine leastIn_unique hR.2.2.2.1 ⟨?_, fun s hs => ?_⟩
      · have := (smul_mem_smul_iff π).2 hm.1
        rwa [smul_inv_smul] at this
      · have h1 := hm.2 (π⁻¹ • s) ((smul_mem_smul_iff π⁻¹).2 hs)
        have h2 := (opair_mem_smul_iff π).2 h1
        rwa [smul_inv_smul, hπR] at h2
    rw [this]
  · obtain ⟨S, hS, rfl⟩ := mem_image.1 hp
    obtain ⟨-, hSU, -⟩ := mem_nonemptySubsetsIn.1 hS
    exact opair_mem_U hF hSU (U_trans hSU (leastIn_spec (hex S hS)).1)
  · obtain ⟨S, -, rfl⟩ := mem_image.1 hp
    exact ⟨_, _, rfl⟩
  · intro x y y' h h'
    obtain ⟨S, -, hS⟩ := mem_image.1 h
    obtain ⟨S', -, hS'⟩ := mem_image.1 h'
    obtain ⟨rfl, rfl⟩ := opair_inj.1 hS
    obtain ⟨rfl, rfl⟩ := opair_inj.1 hS'
    rfl
  · intro x
    constructor
    · intro hx; exact ⟨_, mem_image.2 ⟨x, hx, rfl⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨S, hS, h⟩ := mem_image.1 hy
      obtain ⟨rfl, -⟩ := opair_inj.1 h
      exact hS
  · intro x y h
    obtain ⟨S, hS, h⟩ := mem_image.1 h
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h
    exact (leastIn_spec (hex S hS)).1

/-! ### 定理 17.4 -/

/-- 定理 17.4 第一句（线序原理在 Mostowski 有序模型中成立）：设超滤子引理成立，则 `U` 中的每个集合
在 `U` 中都有线序。 -/
def MostowskiOrderingPrinciple : Prop :=
  AC.UltrafilterLemma.{0} → ∀ x ∈ mostowskiU, IsSet x → ∃ R ∈ mostowskiU, IsLinearOrderOn R x

/-- 定理 17.4 第二句：选择公理在 Mostowski 有序模型中不成立：`U` 中有一个由非空集合组成的集合，
它在 `U` 中没有选择函数。 -/
theorem mostowski_not_ac :
    ∃ D ∈ mostowskiU, (∀ S ∈ D, ∃ z, z ∈ S) ∧ ¬ ∃ g ∈ mostowskiU, IsChoiceFunction g D :=
  ⟨_, mostowski_D_mem, fun _ hS => (mem_nonemptySubsetsIn.1 hS).2.2, mostowski_no_choice⟩

end AC.Ch17
