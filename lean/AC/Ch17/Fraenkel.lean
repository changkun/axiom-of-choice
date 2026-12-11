import AC.Ch17.AtomSets
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Order

/-!
# 基本 Fraenkel 模型（引理 17.4，定理 17.2）

`G` 是 `A` 的全体置换组成的群，即 `⊤ : Subgroup (Equiv.Perm A)`，正规滤子是引理 17.2 的
`finSupp ⊤`，置换模型是 `fraenkelU A`。定理 17.2 的每一条都说：属于 `fraenkelU A` 的对象中，
没有某种函数或关系。这些函数和关系都是宇宙 `Obj A` 中的对象，按第 0.3 节写成有序对的集合；
同一种对象在整个宇宙中是存在的（`exists_injection_omega_atoms`、`exists_linearOrder_atoms`），
只是不在模型中。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里
Lean 没有检查选择公理的使用。
-/

namespace AC.Ch17

universe u

open Obj

variable {A : Type u}

/-- 17.3 节：基本 Fraenkel 模型，`G` 是全体置换，正规滤子由有限支撑给出。 -/
def fraenkelU (A : Type u) : Set (Obj A) := U ⊤ (finSupp (⊤ : Subgroup (Equiv.Perm A)))

/-- 17.3 节：基本 Fraenkel 模型用的是正规滤子（引理 17.2）。 -/
theorem isNormalFilter_fraenkel : IsNormalFilter (⊤ : Subgroup (Equiv.Perm A)) (finSupp ⊤) :=
  isNormalFilter_finSupp ⊤

/-- 引理 17.4 第一句：`G` 是全体置换，`S ⊆ A`，`E` 是 `S` 的支撑，则 `S ⊆ E` 或 `A ∖ S ⊆ E`。 -/
theorem fraenkel_subset_or {S : Obj A} (hSA : Subset S atoms) {E : Set A} (hE : IsSupport ⊤ E S) :
    (∀ z ∈ S, ∃ a ∈ E, atom a = z) ∨ ∀ a, a ∉ E → atom a ∈ S := by
  classical
  by_cases h : ∃ a, a ∉ E ∧ atom a ∈ S
  · obtain ⟨a, haE, haS⟩ := h
    refine Or.inr fun b hb => ?_
    by_cases hab : a = b
    · exact hab ▸ haS
    · -- 交换 `a` 与 `b` 的置换固定 `E`，所以不动 `S`。
      have hτ := swap_mem_fix (G := ⊤) haE hb (Subgroup.mem_top _)
      have : Equiv.swap a b • atom a ∈ Equiv.swap a b • S := (smul_mem_smul_iff _).2 haS
      rwa [smul_eq_of_isSupport hE hτ, smul_atom, Equiv.swap_apply_left] at this
  · push Not at h
    refine Or.inl fun z hz => ?_
    obtain ⟨a, rfl⟩ := mem_atoms.1 (hSA z hz)
    exact ⟨a, by_contra fun haE => h a haE hz, rfl⟩

/-- 引理 17.4 第二句（写成 `ofAtoms T`）：`T ⊆ A` 作为对象属于基本 Fraenkel 模型，当且仅当
`T` 有限或补集有限。 -/
theorem fraenkel_ofAtoms_mem_iff (T : Set A) : ofAtoms T ∈ fraenkelU A ↔ T.Finite ∨ Tᶜ.Finite := by
  rw [fraenkelU, ofAtoms_mem_U_iff isNormalFilter_fraenkel, isSymmetric_finSupp_iff]
  constructor
  · rintro ⟨E, hE⟩
    rcases fraenkel_subset_or (ofAtoms_subset_atoms T) hE with h | h
    · refine Or.inl (hE.1.subset fun a ha => ?_)
      obtain ⟨b, hb, hab⟩ := h _ (atom_mem_ofAtoms.2 ha)
      exact atom_inj.1 hab ▸ hb
    · exact Or.inr (hE.1.subset fun a ha => by_contra fun haE => ha (atom_mem_ofAtoms.1 (h a haE)))
  · rintro (hT | hT)
    · refine ⟨T, isSupport_ofAtoms_iff.2 ⟨hT, fun π hπ a => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
      · have := (mem_fix.1 hπ).2 _ h
        rwa [π.injective this] at h
      · rwa [(mem_fix.1 hπ).2 _ h]
    · refine ⟨Tᶜ, isSupport_ofAtoms_iff.2 ⟨hT, fun π hπ a => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
      · by_contra ha
        rw [(mem_fix.1 hπ).2 a ha] at h
        exact ha h
      · by_contra ha
        have := (mem_fix.1 hπ).2 _ ha
        rw [π.injective this] at ha
        exact ha h

/-- 引理 17.4 第二句：在基本 Fraenkel 模型中，`A` 的子集恰好是有限子集和补集有限的子集。 -/
theorem fraenkel_subsets {S : Obj A} (hS : IsSet S) (hSA : Subset S atoms) :
    S ∈ fraenkelU A ↔ {a | atom a ∈ S}.Finite ∨ {a | atom a ∈ S}ᶜ.Finite := by
  conv_lhs => rw [eq_ofAtoms hS hSA]
  exact fraenkel_ofAtoms_mem_iff _

/-! ### 定理 17.2 -/

/-- 定理 17.2 第 1 条的证明：`A` 是无穷集时，没有从自然数 `n` 到 `A` 的双射。 -/
theorem not_isBijection_nat_atoms [Infinite A] (n : ℕ) (f : Obj A) :
    ¬ IsBijection f (nat n) atoms := by
  rintro ⟨⟨⟨hfun, hdom⟩, _⟩, _, hsurj⟩
  have key : ∀ a : A, ∃ k : Fin n, opair (nat k) (atom a) ∈ f := by
    intro a
    obtain ⟨x, hx⟩ := hsurj _ (mem_atoms.2 ⟨a, rfl⟩)
    obtain ⟨k, hk, rfl⟩ := mem_nat.1 ((hdom x).2 ⟨_, hx⟩)
    exact ⟨⟨k, hk⟩, hx⟩
  choose g hg using key
  have hg' : Function.Injective g := fun a b hab =>
    atom_inj.1 (hfun.2.2 _ _ _ (hg a) (hab ▸ hg b))
  have := Finite.of_injective g hg'
  exact not_finite A

/-- 定理 17.2 第 1 条：在基本 Fraenkel 模型中 `A` 是无穷集：模型中没有从自然数到 `A` 的双射。 -/
theorem fraenkel_atoms_infinite [Infinite A] :
    ∀ n ∈ (omega : Obj A), ¬ ∃ f ∈ fraenkelU A, IsBijection f n atoms := by
  intro n hn ⟨f, _, hf⟩
  obtain ⟨k, rfl⟩ := mem_omega.1 hn
  exact not_isBijection_nat_atoms k f hf

/-- 定理 17.2 第 2 条：在基本 Fraenkel 模型中，没有从 `ℕ` 到 `A` 的单射。 -/
theorem fraenkel_no_injection [Infinite A] :
    ¬ ∃ f ∈ fraenkelU A, IsFunctionFromTo f omega atoms ∧ IsInjective f := by
  classical
  rintro ⟨f, hfU, hf, hinj⟩
  obtain ⟨E, hE⟩ := isSymmetric_finSupp_iff.1 (mem_U_iff.1 hfU).1
  have key : ∀ n : ℕ, ∃ a : A, opair (nat n) (atom a) ∈ f := fun n => by
    obtain ⟨v, hv⟩ := hf.1.exists_value n
    obtain ⟨a, rfl⟩ := mem_atoms.1 (hf.2 _ _ hv)
    exact ⟨a, hv⟩
  choose g hg using key
  have hg' : Function.Injective g := fun m n h => nat_inj.1 (hinj _ _ _ (hg m) (h ▸ hg n))
  -- `f` 取无穷多个值，有 `n` 使 `f(n) ∉ E`。
  obtain ⟨n, hn⟩ : ∃ n, g n ∉ E := by
    by_contra h
    push Not at h
    exact Set.infinite_range_of_injective hg' (hE.1.subset (by rintro _ ⟨n, rfl⟩; exact h n))
  -- 取 `E ∪ {f(n)}` 以外的原子 `b`，交换 `f(n)` 与 `b`。
  obtain ⟨b, hb⟩ := exists_not_mem_of_finite (hE.1.union (Set.finite_singleton (g n)))
  have hτ := swap_mem_fix (G := ⊤) hn (fun h => hb (Or.inl h)) (Subgroup.mem_top _)
  have := smul_value_of_isSupport hE hτ hf.1.1 (isPure_nat n) (hg n)
  rw [smul_atom, Equiv.swap_apply_left, atom_inj] at this
  exact hb (Or.inr this)

/-- 定理 17.2 第 3 条：在基本 Fraenkel 模型中，没有从 `ℕ` 到 `A` 的幂集的单射。 -/
theorem fraenkel_no_injection_powerset [Infinite A] :
    ¬ ∃ f ∈ fraenkelU A, IsFunctionFromTo f omega (powersetIn (fraenkelU A) atoms) ∧ IsInjective f := by
  classical
  rintro ⟨f, hfU, hf, hinj⟩
  obtain ⟨E, hE⟩ := isSymmetric_finSupp_iff.1 (mem_U_iff.1 hfU).1
  have key : ∀ n : ℕ, ∃ T : Set A, opair (nat n) (ofAtoms T) ∈ f := fun n => by
    obtain ⟨v, hv⟩ := hf.1.exists_value n
    have hv' := hf.2 _ _ hv
    rw [powersetIn, mem_sep, mem_powerset] at hv'
    exact ⟨_, eq_ofAtoms hv'.1.1 hv'.1.2 ▸ hv⟩
  choose T hT using key
  have hT' : Function.Injective T := fun m n h => nat_inj.1 (hinj _ _ _ (hT m) (h ▸ hT n))
  -- 由引理 17.3，`E` 是每个 `f(n)` 的支撑；由引理 17.4，`f(n) ⊆ E` 或 `A ∖ f(n) ⊆ E`。
  have hsub : ∀ n, T n ∈ {S : Set A | S ⊆ E} ∪ compl '' {S | S ⊆ E} := fun n => by
    have hsupp : IsSupport ⊤ E (ofAtoms (T n)) := ⟨hE.1, fun π hπ =>
      mem_sym.2 ⟨Subgroup.mem_top _, smul_value_of_isSupport hE hπ hf.1.1 (isPure_nat n) (hT n)⟩⟩
    rcases fraenkel_subset_or (ofAtoms_subset_atoms _) hsupp with h | h
    · left
      intro a ha
      obtain ⟨b, hb, hab⟩ := h _ (atom_mem_ofAtoms.2 ha)
      exact atom_inj.1 hab ▸ hb
    · right
      exact ⟨(T n)ᶜ, fun a ha => by_contra fun haE => ha (atom_mem_ofAtoms.1 (h a haE)),
        compl_compl _⟩
  -- 这样的子集只有有限多个。
  have hfin : ({S : Set A | S ⊆ E} ∪ compl '' {S | S ⊆ E}).Finite :=
    hE.1.finite_subsets.union (hE.1.finite_subsets.image _)
  exact Set.infinite_range_of_injective hT' (hfin.subset (by rintro _ ⟨n, rfl⟩; exact hsub n))

/-- 定理 17.2 第 4 条：`A` 的全体二元子集组成的集合 `D`。 -/
noncomputable def pairsOfAtoms : Obj A :=
  range fun p : {p : A × A // p.1 ≠ p.2} => pair (atom p.1.1) (atom p.1.2)

/-- 定理 17.2 第 4 条：`s ∈ D` 当且仅当 `s = {a, b}`，`a ≠ b` 是原子。 -/
theorem mem_pairsOfAtoms {s : Obj A} :
    s ∈ (pairsOfAtoms : Obj A) ↔ ∃ a b, a ≠ b ∧ pair (atom a) (atom b) = s := by
  simp only [pairsOfAtoms, mem_range]
  exact ⟨fun ⟨p, h⟩ => ⟨p.1.1, p.1.2, p.2, h⟩, fun ⟨a, b, hab, h⟩ => ⟨⟨(a, b), hab⟩, h⟩⟩

/-- 定理 17.2 第 4 条：`D` 属于基本 Fraenkel 模型。 -/
theorem fraenkel_pairs_mem : (pairsOfAtoms : Obj A) ∈ fraenkelU A := by
  refine mem_U_iff.2 ⟨isSymmetric_of_forall isNormalFilter_fraenkel fun π _ => ?_, fun s hs => ?_⟩
  · simp only [pairsOfAtoms, smul_range, smul_pair, smul_atom]
    refine range_ext fun s => ?_
    simp only [mem_range]
    constructor
    · rintro ⟨⟨⟨a, b⟩, hab⟩, h⟩
      exact ⟨⟨(π a, π b), fun h' => hab (π.injective h')⟩, h⟩
    · rintro ⟨⟨⟨a, b⟩, hab⟩, h⟩
      exact ⟨⟨(π⁻¹ a, π⁻¹ b), fun h' => hab (π⁻¹.injective h')⟩, by simpa using h⟩
  · obtain ⟨a, b, _, rfl⟩ := mem_pairsOfAtoms.1 hs
    exact pair_mem_U isNormalFilter_fraenkel (atom_mem_U isNormalFilter_fraenkel a)
      (atom_mem_U isNormalFilter_fraenkel b)

/-- 定理 17.2 第 4 条：在基本 Fraenkel 模型中，`A` 的全体二元子集组成的集合 `D` 没有选择函数。 -/
theorem fraenkel_no_choice_pairs [Infinite A] :
    ¬ ∃ g ∈ fraenkelU A, IsChoiceFunction g pairsOfAtoms := by
  classical
  rintro ⟨g, hgU, hg, hgx⟩
  obtain ⟨E, hE⟩ := isSymmetric_finSupp_iff.1 (mem_U_iff.1 hgU).1
  -- 取 `E` 以外的两个原子 `a ≠ b`，令 `τ` 交换它们。
  obtain ⟨a, ha⟩ := exists_not_mem_of_finite hE.1
  obtain ⟨b, hb⟩ := exists_not_mem_of_finite (hE.1.union (Set.finite_singleton a))
  have hbE : b ∉ E := fun h => hb (Or.inl h)
  have hab : a ≠ b := fun h => hb (Or.inr h.symm)
  have hτ := swap_mem_fix (G := ⊤) ha hbE (Subgroup.mem_top _)
  have hp : pair (atom a) (atom b) ∈ (pairsOfAtoms : Obj A) := mem_pairsOfAtoms.2 ⟨a, b, hab, rfl⟩
  obtain ⟨v, hv⟩ := (hg.2 _).1 hp
  have hτp : Equiv.swap a b • pair (atom a) (atom b) = pair (atom a) (atom b) := by
    rw [smul_pair, smul_atom, smul_atom, Equiv.swap_apply_left, Equiv.swap_apply_right, pair_comm]
  have h₁ := opair_smul_mem_of_isSupport hE hτ hv
  rw [hτp] at h₁
  have h₂ := hg.1.2.2 _ _ _ h₁ hv
  rcases mem_pair.1 (hgx _ _ hv) with rfl | rfl
  · rw [smul_atom, Equiv.swap_apply_left, atom_inj] at h₂; exact hab h₂.symm
  · rw [smul_atom, Equiv.swap_apply_right, atom_inj] at h₂; exact hab h₂

/-- 定理 17.2 第 5 条：在基本 Fraenkel 模型中，`A` 上没有线序。 -/
theorem fraenkel_no_linearOrder [Infinite A] :
    ¬ ∃ R ∈ fraenkelU A, IsLinearOrderOn R atoms := by
  classical
  rintro ⟨R, hRU, hR⟩
  obtain ⟨E, hE⟩ := isSymmetric_finSupp_iff.1 (mem_U_iff.1 hRU).1
  obtain ⟨a, ha⟩ := exists_not_mem_of_finite hE.1
  obtain ⟨b, hb⟩ := exists_not_mem_of_finite (hE.1.union (Set.finite_singleton a))
  have hbE : b ∉ E := fun h => hb (Or.inl h)
  have hab : a ≠ b := fun h => hb (Or.inr h.symm)
  have hτ := swap_mem_fix (G := ⊤) ha hbE (Subgroup.mem_top _)
  -- `τ R = R`，所以 `(a, b) ∈ R` 推出 `(b, a) ∈ R`，与反对称性矛盾。
  have flip : ∀ x y, (x = a ∧ y = b ∨ x = b ∧ y = a) → opair (atom x) (atom y) ∈ R →
      opair (atom y) (atom x) ∈ R := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) h <;>
    · have := opair_smul_mem_of_isSupport hE hτ h
      simpa [smul_atom, Equiv.swap_apply_left, Equiv.swap_apply_right] using this
  rcases hR.2.2.2.2.2 _ (mem_atoms.2 ⟨a, rfl⟩) _ (mem_atoms.2 ⟨b, rfl⟩) with h | h
  · exact hab (atom_inj.1 (hR.2.2.2.1 _ _ h (flip a b (Or.inl ⟨rfl, rfl⟩) h)))
  · exact hab (atom_inj.1 (hR.2.2.2.1 _ _ (flip b a (Or.inr ⟨rfl, rfl⟩) h) h))

/-! ### 定理 17.2 之后的说明：这些对象在整个宇宙中存在 -/

/-- 定理 17.2 之后的说明：`A` 是无穷集时，整个宇宙中有从 `ℕ` 到 `A` 的单射；由定理 17.2 第 2 条，
它们都不在基本 Fraenkel 模型中。 -/
theorem exists_injection_omega_atoms [Infinite A] :
    ∃ f : Obj A, IsFunctionFromTo f omega atoms ∧ IsInjective f := by
  let e := Infinite.natEmbedding A
  refine ⟨graphNat fun n => atom (e n), ⟨isFunctionOn_graphNat _, fun x y h => ?_⟩, ?_⟩
  · obtain ⟨n, -, rfl⟩ := opair_mem_graphNat.1 h
    exact mem_atoms.2 ⟨_, rfl⟩
  · intro x x' y h h'
    obtain ⟨m, rfl, rfl⟩ := opair_mem_graphNat.1 h
    obtain ⟨n, rfl, hn⟩ := opair_mem_graphNat.1 h'
    rw [e.injective (atom_inj.1 hn)]

/-- 定理 17.2 之后的说明：整个宇宙中有 `A` 上的线序（Lean 中由选择公理得到）；由定理 17.2
第 5 条，它们都不在基本 Fraenkel 模型中。 -/
theorem exists_linearOrder_atoms : ∃ R : Obj A, IsLinearOrderOn R atoms :=
  let _ : LinearOrder A := IsWellOrder.linearOrder (WellOrderingRel (α := A))
  ⟨leObj, isLinearOrderOn_leObj⟩

end AC.Ch17
