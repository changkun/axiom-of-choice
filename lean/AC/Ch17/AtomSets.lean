import AC.Ch17.Symmetric

/-!
# 原子组成的集合（引理 17.4、17.5 和定理 17.2 至 17.4 所用）

`ofAtoms T` 是 `A` 的子集 `T` 作为宇宙中的对象，即由 `T` 中的原子组成的集合。`A` 的子集都是这种
形式（`eq_ofAtoms`），置换作用在它上面就是作用在 `T` 上（`smul_ofAtoms`）。`graphNat g` 是由
`(n, g n)` 组成的函数，它的定义域是 `ω`。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里
Lean 没有检查选择公理的使用。
-/

namespace AC.Ch17

universe u

open Obj

variable {A : Type u}

namespace Obj

/-- 引理 17.4 所用：`A` 的子集 `T` 作为对象，即 `T` 中的原子组成的集合。 -/
noncomputable def ofAtoms (T : Set A) : Obj A := range fun a : T => atom a.1

/-- 引理 17.4 所用：`ofAtoms T` 的元素恰好是 `T` 中的原子。 -/
@[simp] theorem mem_ofAtoms {T : Set A} {y : Obj A} : y ∈ ofAtoms T ↔ ∃ a ∈ T, atom a = y := by
  simp [ofAtoms]

/-- 引理 17.4 所用：`atom a ∈ ofAtoms T` 当且仅当 `a ∈ T`。 -/
@[simp] theorem atom_mem_ofAtoms {T : Set A} {a : A} : atom a ∈ ofAtoms T ↔ a ∈ T := by
  simp

/-- 引理 17.4 所用：`ofAtoms T` 是集合。 -/
theorem isSet_ofAtoms (T : Set A) : IsSet (ofAtoms T) := isSet_range _

/-- 引理 17.4 所用：`ofAtoms T ⊆ A`。 -/
theorem ofAtoms_subset_atoms (T : Set A) : Subset (ofAtoms T) atoms := fun z hz => by
  obtain ⟨a, _, rfl⟩ := mem_ofAtoms.1 hz
  exact mem_atoms.2 ⟨a, rfl⟩

/-- 引理 17.4 所用：`A` 的每个子集都是某个 `ofAtoms T`。 -/
theorem eq_ofAtoms {S : Obj A} (hS : IsSet S) (hSA : Subset S atoms) :
    S = ofAtoms {a | atom a ∈ S} := by
  refine ext hS (isSet_ofAtoms _) fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨a, rfl⟩ := mem_atoms.1 (hSA z hz)
    exact atom_mem_ofAtoms.2 hz
  · obtain ⟨a, ha, rfl⟩ := mem_ofAtoms.1 hz
    exact ha

/-- 引理 17.4 所用：`ofAtoms T = ofAtoms T'` 当且仅当 `T = T'`。 -/
theorem ofAtoms_inj {T T' : Set A} : ofAtoms T = ofAtoms T' ↔ T = T' := by
  refine ⟨fun h => Set.ext fun a => ?_, fun h => h ▸ rfl⟩
  rw [← atom_mem_ofAtoms (T := T), h, atom_mem_ofAtoms]

/-- 引理 17.4 所用：`π (ofAtoms T) = ofAtoms (π[T])`。 -/
theorem smul_ofAtoms (π : Equiv.Perm A) (T : Set A) : π • ofAtoms T = ofAtoms (π '' T) := by
  refine ext ((isSet_smul_iff π).2 (isSet_ofAtoms T)) (isSet_ofAtoms _) fun z => ?_
  rw [mem_smul_iff]
  constructor
  · intro hz
    obtain ⟨a, ha, h⟩ := mem_ofAtoms.1 hz
    refine mem_ofAtoms.2 ⟨π a, ⟨a, ha, rfl⟩, ?_⟩
    rw [← smul_atom, h, smul_inv_smul]
  · intro hz
    obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := mem_ofAtoms.1 hz
    simpa using ha

/-- 引理 17.4 所用：`π (ofAtoms T) = ofAtoms T` 当且仅当对每个原子 `a`，`π a ∈ T ↔ a ∈ T`。 -/
theorem smul_ofAtoms_eq_iff (π : Equiv.Perm A) (T : Set A) :
    π • ofAtoms T = ofAtoms T ↔ ∀ a, π a ∈ T ↔ a ∈ T := by
  rw [smul_ofAtoms, ofAtoms_inj]
  constructor
  · intro h a
    constructor
    · intro ha
      have : π a ∈ π '' T := by rw [h]; exact ha
      obtain ⟨b, hb, hba⟩ := this
      exact π.injective hba ▸ hb
    · intro ha; rw [← h]; exact ⟨a, ha, rfl⟩
  · intro h
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩; exact (h a).2 ha
    · intro hb
      refine ⟨π⁻¹ b, (h _).1 ?_, by simp⟩
      simpa using hb

/-- 定理 17.2、17.3 所用：由 `(n, g n)` 组成的函数，定义域是 `ω`。 -/
noncomputable def graphNat (g : ℕ → Obj A) : Obj A :=
  range fun n : ULift.{u} ℕ => opair (nat n.down) (g n.down)

/-- 定理 17.2、17.3 所用：`(x, y) ∈ graphNat g` 当且仅当有 `n` 使 `x = n`、`y = g n`。 -/
theorem opair_mem_graphNat {g : ℕ → Obj A} {x y : Obj A} :
    opair x y ∈ graphNat g ↔ ∃ n, nat n = x ∧ g n = y := by
  simp only [graphNat, mem_range, opair_inj]
  exact ⟨fun ⟨n, h₁, h₂⟩ => ⟨n.down, h₁, h₂⟩, fun ⟨n, h₁, h₂⟩ => ⟨⟨n⟩, h₁, h₂⟩⟩

/-- 定理 17.2、17.3 所用：`graphNat g` 是定义域为 `ω` 的函数。 -/
theorem isFunctionOn_graphNat (g : ℕ → Obj A) : IsFunctionOn (graphNat g) omega := by
  refine ⟨⟨isSet_range _, fun p hp => ?_, fun x y y' h₁ h₂ => ?_⟩, fun x => ?_⟩
  · obtain ⟨n, rfl⟩ := mem_range.1 hp
    exact ⟨_, _, rfl⟩
  · obtain ⟨m, rfl, rfl⟩ := opair_mem_graphNat.1 h₁
    obtain ⟨n, hn, rfl⟩ := opair_mem_graphNat.1 h₂
    rw [nat_inj.1 hn]
  · rw [mem_omega]
    exact ⟨fun ⟨n, h⟩ => ⟨g n, opair_mem_graphNat.2 ⟨n, h, rfl⟩⟩,
      fun ⟨_, h⟩ => let ⟨n, h, _⟩ := opair_mem_graphNat.1 h; ⟨n, h⟩⟩

/-- 定理 17.2、17.3 所用：定义域为 `ω` 的函数在每个自然数处有值。 -/
theorem IsFunctionOn.exists_value {f : Obj A} (hf : IsFunctionOn f omega) (n : ℕ) :
    ∃ v, opair (nat n) v ∈ f :=
  (hf.2 _).1 (mem_omega.2 ⟨n, rfl⟩)

/-- 定理 17.2、引理 17.5 所用：原子之间的关系 `r` 作为对象，即满足 `r a b` 的有序对 `(a, b)`
组成的集合。 -/
noncomputable def relObj (r : A → A → Prop) : Obj A :=
  range fun p : {p : A × A // r p.1 p.2} => opair (atom p.1.1) (atom p.1.2)

/-- 定理 17.2、引理 17.5 所用：`(x, y) ∈ relObj r` 当且仅当 `x`、`y` 是满足 `r a b` 的原子。 -/
theorem opair_mem_relObj {r : A → A → Prop} {x y : Obj A} :
    opair x y ∈ relObj r ↔ ∃ a b, r a b ∧ atom a = x ∧ atom b = y := by
  simp only [relObj, mem_range, opair_inj]
  exact ⟨fun ⟨p, h₁, h₂⟩ => ⟨p.1.1, p.1.2, p.2, h₁, h₂⟩,
    fun ⟨a, b, hab, h₁, h₂⟩ => ⟨⟨(a, b), hab⟩, h₁, h₂⟩⟩

/-- 定理 17.2、引理 17.5 所用：`(a, b) ∈ relObj r` 当且仅当 `r a b`。 -/
theorem atom_opair_mem_relObj {r : A → A → Prop} {a b : A} :
    opair (atom a) (atom b) ∈ relObj r ↔ r a b := by
  rw [opair_mem_relObj]
  exact ⟨fun ⟨a', b', h, h₁, h₂⟩ => atom_inj.1 h₁ ▸ atom_inj.1 h₂ ▸ h, fun h => ⟨a, b, h, rfl, rfl⟩⟩

/-- 引理 17.5 所用：保持关系 `r` 的置换不动 `relObj r`。 -/
theorem smul_relObj {r : A → A → Prop} {π : Equiv.Perm A} (h : ∀ a b, r (π a) (π b) ↔ r a b) :
    π • relObj r = relObj r := by
  simp only [relObj, smul_range, smul_opair, smul_atom]
  refine range_ext fun s => ?_
  simp only [mem_range]
  constructor
  · rintro ⟨⟨⟨a, b⟩, hab⟩, h'⟩
    exact ⟨⟨(π a, π b), (h a b).2 hab⟩, h'⟩
  · rintro ⟨⟨⟨a, b⟩, hab⟩, h'⟩
    refine ⟨⟨(π⁻¹ a, π⁻¹ b), (h _ _).1 (by simpa using hab)⟩, by simpa using h'⟩

/-- 定理 17.2、引理 17.5 所用：`A` 上的线序 `≤` 作为对象。 -/
noncomputable abbrev leObj [LinearOrder A] : Obj A := relObj (· ≤ ·)

/-- 定理 17.2、引理 17.5 所用：`leObj` 是 `A` 上的线序。 -/
theorem isLinearOrderOn_leObj [LinearOrder A] : IsLinearOrderOn (leObj : Obj A) atoms := by
  refine ⟨isSet_range _, fun p hp => ?_, fun x hx => ?_, fun x y h₁ h₂ => ?_,
    fun x y z h₁ h₂ => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨⟨⟨a, b⟩, _⟩, rfl⟩ := mem_range.1 hp
    exact ⟨_, mem_atoms.2 ⟨a, rfl⟩, _, mem_atoms.2 ⟨b, rfl⟩, rfl⟩
  · obtain ⟨a, rfl⟩ := mem_atoms.1 hx
    exact atom_opair_mem_relObj.2 le_rfl
  · obtain ⟨a, b, -, rfl, rfl⟩ := opair_mem_relObj.1 h₁
    exact congrArg atom (le_antisymm (atom_opair_mem_relObj.1 h₁) (atom_opair_mem_relObj.1 h₂))
  · obtain ⟨a, b, hab, rfl, rfl⟩ := opair_mem_relObj.1 h₁
    obtain ⟨b', c, hbc, hb', rfl⟩ := opair_mem_relObj.1 h₂
    rw [atom_inj] at hb'; subst hb'
    exact atom_opair_mem_relObj.2 (le_trans hab hbc)
  · obtain ⟨a, rfl⟩ := mem_atoms.1 hx
    obtain ⟨b, rfl⟩ := mem_atoms.1 hy
    rcases le_total a b with h | h
    · exact Or.inl (atom_opair_mem_relObj.2 h)
    · exact Or.inr (atom_opair_mem_relObj.2 h)

end Obj

section Model

variable {G : Subgroup (Equiv.Perm A)} {F : Set (Subgroup (Equiv.Perm A))}

/-- 引理 17.4 所用：`ofAtoms T ∈ U` 当且仅当它是对称的；它的元素是原子，都属于 `U`。 -/
theorem ofAtoms_mem_U_iff (hF : IsNormalFilter G F) (T : Set A) :
    ofAtoms T ∈ U G F ↔ IsSymmetric G F (ofAtoms T) := by
  refine ⟨fun h => (mem_U_iff.1 h).1, fun h => mem_U_iff.2 ⟨h, fun y hy => ?_⟩⟩
  obtain ⟨a, _, rfl⟩ := mem_ofAtoms.1 hy
  exact atom_mem_U hF a

/-- 引理 17.4 所用：`E` 是 `ofAtoms T` 的支撑，当且仅当 `E` 有限，并且 `fix_G(E)` 中的置换
把 `T` 映到自身。 -/
theorem isSupport_ofAtoms_iff {E : Set A} {T : Set A} :
    IsSupport G E (ofAtoms T) ↔ E.Finite ∧ ∀ π ∈ fix G E, ∀ a, π a ∈ T ↔ a ∈ T := by
  simp only [IsSupport, ← smul_ofAtoms_eq_iff]
  exact and_congr_right fun _ => ⟨fun h π hπ => (mem_sym.1 (h hπ)).2,
    fun h π hπ => mem_sym.2 ⟨(mem_fix.1 hπ).1, h π hπ⟩⟩

/-- 引理 17.5 所用：`G` 中的置换都保持关系 `r` 时，`relObj r ∈ U`。 -/
theorem relObj_mem_U (hF : IsNormalFilter G F) {r : A → A → Prop}
    (h : ∀ π ∈ G, ∀ a b, r (π a) (π b) ↔ r a b) : relObj r ∈ U G F := by
  refine mem_U_iff.2 ⟨isSymmetric_of_forall hF fun π hπ => smul_relObj (h π hπ), fun p hp => ?_⟩
  obtain ⟨⟨⟨a, b⟩, _⟩, rfl⟩ := mem_range.1 hp
  exact opair_mem_U hF (atom_mem_U hF a) (atom_mem_U hF b)

end Model

/-- 定理 17.2 至 17.4 所用：`E` 是有限集，`A` 是无穷集，则 `E` 以外有原子。 -/
theorem exists_not_mem_of_finite [Infinite A] {E : Set A} (hE : E.Finite) : ∃ a, a ∉ E :=
  hE.exists_notMem

/-- 定理 17.2、17.3 所用：交换 `E` 以外的两个原子的置换属于 `fix_G(E)`。 -/
theorem swap_mem_fix [DecidableEq A] {G : Subgroup (Equiv.Perm A)} {E : Set A} {a b : A}
    (ha : a ∉ E) (hb : b ∉ E) (hG : Equiv.swap a b ∈ G) : Equiv.swap a b ∈ fix G E :=
  mem_fix.2 ⟨hG, fun e he => Equiv.swap_apply_of_ne_of_ne (fun (h : e = a) => ha (h ▸ he))
    fun (h : e = b) => hb (h ▸ he)⟩

end AC.Ch17
