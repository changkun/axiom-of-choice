import AC.Ch17.Sets
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# 正规滤子与置换模型（定义 17.4、17.5，引理 17.2、17.3，定理 17.1 第 1、2 条）

`G` 是 `Equiv.Perm A` 的子群，`F` 是 `Equiv.Perm A` 的子群组成的集合；`IsNormalFilter G F` 照定义 17.4
的五条写出，另加一条：`F` 的成员都是 `G` 的子群。`π H π⁻¹` 写成 `H.map (MulAut.conj π)`。
`sym G x` 是 `G` 与 `x` 的稳定子群 `MulAction.stabilizer` 的交，`fix G E` 是 `G` 与 Mathlib 的
`fixingSubgroup` 的交。遗传对称的对象组成的类 `U G F` 是归纳定义的谓词 `HS G F`：
`x` 对称并且元素都满足它；属于关系是良基的，所以它就是正文逐层递归定义的类（`mem_U_iff`）。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里
Lean 没有检查选择公理的使用。
-/

namespace AC.Ch17

universe u

open MulAction Obj

variable {A : Type u}

/-- 定义 17.4：`sym_G(x) = {π ∈ G : π x = x}`。 -/
def sym (G : Subgroup (Equiv.Perm A)) (x : Obj A) : Subgroup (Equiv.Perm A) :=
  G ⊓ stabilizer (Equiv.Perm A) x

/-- 定义 17.4：`fix_G(E) = {π ∈ G : 对每个 a ∈ E，π a = a}`。 -/
def fix (G : Subgroup (Equiv.Perm A)) (E : Set A) : Subgroup (Equiv.Perm A) :=
  G ⊓ fixingSubgroup (Equiv.Perm A) E

/-- 定义 17.4：`π ∈ sym_G(x)` 当且仅当 `π ∈ G` 并且 `π x = x`。 -/
theorem mem_sym {G : Subgroup (Equiv.Perm A)} {x : Obj A} {π : Equiv.Perm A} :
    π ∈ sym G x ↔ π ∈ G ∧ π • x = x := Iff.rfl

/-- 定义 17.4：`π ∈ fix_G(E)` 当且仅当 `π ∈ G` 并且 `π` 不动 `E` 中的每个原子。 -/
theorem mem_fix {G : Subgroup (Equiv.Perm A)} {E : Set A} {π : Equiv.Perm A} :
    π ∈ fix G E ↔ π ∈ G ∧ ∀ a ∈ E, π a = a := by
  simp only [fix, Subgroup.mem_inf, mem_fixingSubgroup_iff, Equiv.Perm.smul_def]

/-- 定义 17.4：`G` 的子群组成的集合 `F` 是 `G` 上的正规滤子。 -/
structure IsNormalFilter (G : Subgroup (Equiv.Perm A)) (F : Set (Subgroup (Equiv.Perm A))) : Prop where
  /-- `F` 由 `G` 的子群组成。 -/
  le : ∀ H ∈ F, H ≤ G
  /-- 第 1 条：`G ∈ F`。 -/
  top_mem : G ∈ F
  /-- 第 2 条：包含 `F` 的成员的子群属于 `F`。 -/
  mono : ∀ H ∈ F, ∀ K : Subgroup (Equiv.Perm A), H ≤ K → K ≤ G → K ∈ F
  /-- 第 3 条：`F` 对交封闭。 -/
  inf_mem : ∀ H ∈ F, ∀ K ∈ F, H ⊓ K ∈ F
  /-- 第 4 条：`F` 对共轭 `π H π⁻¹`（`π ∈ G`）封闭。 -/
  conj_mem : ∀ π ∈ G, ∀ H ∈ F, H.map (MulAut.conj π).toMonoidHom ∈ F
  /-- 第 5 条：对每个原子 `a`，`fix_G({a}) ∈ F`。 -/
  fix_mem : ∀ a : A, fix G {a} ∈ F

/-- 定义 17.4：`x` 是对称的，即 `sym_G(x) ∈ F`。 -/
def IsSymmetric (G : Subgroup (Equiv.Perm A)) (F : Set (Subgroup (Equiv.Perm A))) (x : Obj A) : Prop :=
  sym G x ∈ F

/-- 定义 17.5：遗传对称的对象，即满足"对称并且元素都遗传对称"的最小的类。 -/
inductive HS (G : Subgroup (Equiv.Perm A)) (F : Set (Subgroup (Equiv.Perm A))) : Obj A → Prop
  | intro {x : Obj A} : sym G x ∈ F → (∀ y ∈ x, HS G F y) → HS G F x

/-- 定义 17.5：由 `G` 和 `F` 给出的置换模型 `U`。 -/
def U (G : Subgroup (Equiv.Perm A)) (F : Set (Subgroup (Equiv.Perm A))) : Set (Obj A) := {x | HS G F x}

/-- 定义 17.5：`x ∈ U` 当且仅当 `x` 对称并且 `x` 的每个元素都属于 `U`。 -/
theorem mem_U_iff {G : Subgroup (Equiv.Perm A)} {F : Set (Subgroup (Equiv.Perm A))} {x : Obj A} :
    x ∈ U G F ↔ IsSymmetric G F x ∧ ∀ y ∈ x, y ∈ U G F :=
  ⟨fun h => by cases h with | intro h₁ h₂ => exact ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ => HS.intro h₁ h₂⟩

/-! ### 引理 17.2：有限支撑给出正规滤子 -/

/-- 引理 17.2：`G` 的这样的子群 `H` 组成的集合：有有限集 `E ⊆ A` 使 `fix_G(E) ⊆ H`。 -/
def finSupp (G : Subgroup (Equiv.Perm A)) : Set (Subgroup (Equiv.Perm A)) :=
  {H | H ≤ G ∧ ∃ E : Set A, E.Finite ∧ fix G E ≤ H}

/-- 引理 17.2 的证明：`π fix_G(E) π⁻¹ ⊇ fix_G(π[E])`。 -/
theorem fix_image_le_map {G : Subgroup (Equiv.Perm A)} {π : Equiv.Perm A} (hπ : π ∈ G) (E : Set A) :
    fix G (π '' E) ≤ (fix G E).map (MulAut.conj π).toMonoidHom := by
  intro σ hσ
  rw [mem_fix] at hσ
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mem_fix]
  refine ⟨G.mul_mem (G.mul_mem (G.inv_mem hπ) hσ.1) hπ, fun a ha => ?_⟩
  have := hσ.2 (π a) ⟨a, ha, rfl⟩
  simp [Equiv.Perm.mul_apply, this]

/-- 引理 17.2：有限支撑给出 `G` 上的正规滤子。 -/
theorem isNormalFilter_finSupp (G : Subgroup (Equiv.Perm A)) : IsNormalFilter G (finSupp G) where
  le _ h := h.1
  top_mem := ⟨le_rfl, ∅, Set.finite_empty, inf_le_left⟩
  mono _ h K hHK hKG := ⟨hKG, h.2.imp fun _ ⟨hE, hle⟩ => ⟨hE, hle.trans hHK⟩⟩
  inf_mem H hH K hK := by
    obtain ⟨hHG, E₁, hE₁, h₁⟩ := hH
    obtain ⟨_, E₂, hE₂, h₂⟩ := hK
    refine ⟨inf_le_left.trans hHG, E₁ ∪ E₂, hE₁.union hE₂, le_inf ?_ ?_⟩
    · exact fun σ hσ => h₁ (mem_fix.2 ⟨(mem_fix.1 hσ).1, fun a ha => (mem_fix.1 hσ).2 a (Or.inl ha)⟩)
    · exact fun σ hσ => h₂ (mem_fix.2 ⟨(mem_fix.1 hσ).1, fun a ha => (mem_fix.1 hσ).2 a (Or.inr ha)⟩)
  conj_mem π hπ H hH := by
    obtain ⟨hHG, E, hE, hle⟩ := hH
    refine ⟨?_, π '' E, hE.image π, (fix_image_le_map hπ E).trans (Subgroup.map_mono hle)⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact G.mul_mem (G.mul_mem hπ (hHG hσ)) (G.inv_mem hπ)
  fix_mem a := ⟨inf_le_left, {a}, Set.finite_singleton a, le_rfl⟩

/-- 引理 17.2 之后：`E` 是 `x` 的支撑，即 `E` 是有限的原子集合，`fix_G(E) ⊆ sym_G(x)`。 -/
def IsSupport (G : Subgroup (Equiv.Perm A)) (E : Set A) (x : Obj A) : Prop :=
  E.Finite ∧ fix G E ≤ sym G x

/-- 引理 17.2 之后：对有限支撑给出的正规滤子，`x` 对称当且仅当 `x` 有支撑。 -/
theorem isSymmetric_finSupp_iff {G : Subgroup (Equiv.Perm A)} {x : Obj A} :
    IsSymmetric G (finSupp G) x ↔ ∃ E, IsSupport G E x :=
  ⟨fun h => h.2, fun h => ⟨inf_le_left, h⟩⟩

/-! ### 引理 17.3：支撑不动的对象 -/

/-- 引理 17.3 第一句：`E` 是 `y` 的支撑，`π ∈ fix_G(E)`，则 `π y = y`。 -/
theorem smul_eq_of_isSupport {G : Subgroup (Equiv.Perm A)} {E : Set A} {y : Obj A}
    (hE : IsSupport G E y) {π : Equiv.Perm A} (hπ : π ∈ fix G E) : π • y = y :=
  (hE.2 hπ).2

/-- 引理 17.3 第二句：`y` 是函数，`y(x) = v`，则 `y(π x) = π v`，即 `π(y(x)) = y(π x)`。 -/
theorem opair_smul_mem_of_isSupport {G : Subgroup (Equiv.Perm A)} {E : Set A} {y : Obj A}
    (hE : IsSupport G E y) {π : Equiv.Perm A} (hπ : π ∈ fix G E) {x v : Obj A}
    (h : opair x v ∈ y) : opair (π • x) (π • v) ∈ y := by
  rw [← smul_eq_of_isSupport hE hπ, opair_mem_smul_iff]; exact h

/-- 引理 17.3 第三句：`y` 是函数，`x` 是纯集合，`y(x) = v`，则 `π v = v`，即 `π(y(x)) = y(x)`。 -/
theorem smul_value_of_isSupport {G : Subgroup (Equiv.Perm A)} {E : Set A} {y : Obj A}
    (hE : IsSupport G E y) {π : Equiv.Perm A} (hπ : π ∈ fix G E) (hy : IsFunction y) {x v : Obj A}
    (hx : IsPure x) (h : opair x v ∈ y) : π • v = v := by
  have := opair_smul_mem_of_isSupport hE hπ h
  rw [smul_of_isPure π hx] at this
  exact hy.2.2 _ _ _ this h

/-! ### 定理 17.1 第 1、2 条 -/

section Model

variable {G : Subgroup (Equiv.Perm A)} {F : Set (Subgroup (Equiv.Perm A))}

/-- 定理 17.1 第 1 条：`U` 是传递的，`U` 中对象的元素属于 `U`。 -/
theorem U_trans {x y : Obj A} (hx : x ∈ U G F) (hy : y ∈ x) : y ∈ U G F :=
  (mem_U_iff.1 hx).2 y hy

/-- 定理 17.1 第 1 条的证明：原子 `a` 的 `sym_G` 就是 `fix_G({a})`。 -/
theorem sym_atom (a : A) : sym G (atom a) = fix G {a} := by
  ext π
  simp [mem_sym, mem_fix, smul_atom]

/-- 定理 17.1 第 1 条：每个原子属于 `U`。 -/
theorem atom_mem_U (hF : IsNormalFilter G F) (a : A) : atom a ∈ U G F :=
  mem_U_iff.2 ⟨by rw [IsSymmetric, sym_atom]; exact hF.fix_mem a, fun _ h => (not_mem_atom h).elim⟩

/-- 定理 17.1 的证明所用：`G` 中每个置换都不动的对象是对称的。 -/
theorem isSymmetric_of_forall (hF : IsNormalFilter G F) {x : Obj A} (h : ∀ π ∈ G, π • x = x) :
    IsSymmetric G F x :=
  hF.mono G hF.top_mem _ (fun π hπ => ⟨hπ, h π hπ⟩) inf_le_left

/-- 定理 17.1 第 1 条：`A ∈ U`。 -/
theorem atoms_mem_U (hF : IsNormalFilter G F) : (atoms : Obj A) ∈ U G F := by
  refine mem_U_iff.2 ⟨isSymmetric_of_forall hF fun π _ => smul_atoms π, fun y hy => ?_⟩
  obtain ⟨a, rfl⟩ := mem_atoms.1 hy
  exact atom_mem_U hF a

/-- 定理 17.1 第 1 条：每个纯集合属于 `U`。 -/
theorem mem_U_of_isPure (hF : IsNormalFilter G F) {x : Obj A} (hx : IsPure x) : x ∈ U G F := by
  induction hx with
  | intro _ _ ih =>
    exact mem_U_iff.2 ⟨isSymmetric_of_forall hF fun π _ => smul_of_isPure π (IsPure.intro ‹_› ‹_›), ih⟩

/-- 定理 17.1 第 2 条的证明：对 `π ∈ G`，`sym_G(π x) = π sym_G(x) π⁻¹`。 -/
theorem sym_smul {π : Equiv.Perm A} (hπ : π ∈ G) (x : Obj A) :
    sym G (π • x) = (sym G x).map (MulAut.conj π).toMonoidHom := by
  ext σ
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mem_sym, mem_sym]
  have hG : σ ∈ G ↔ π⁻¹ * σ * π ∈ G := by
    constructor
    · intro h; exact G.mul_mem (G.mul_mem (G.inv_mem hπ) h) hπ
    · intro h
      have := G.mul_mem (G.mul_mem hπ h) (G.inv_mem hπ)
      simpa [mul_assoc] using this
  rw [hG, mul_smul, mul_smul, inv_smul_eq_iff]

/-- 定理 17.1 第 2 条：对 `π ∈ G`，`x ∈ U` 推出 `π x ∈ U`。 -/
theorem smul_mem_U (hF : IsNormalFilter G F) {π : Equiv.Perm A} (hπ : π ∈ G) {x : Obj A}
    (hx : x ∈ U G F) : π • x ∈ U G F := by
  induction hx with
  | @intro x hsym _ ih =>
    refine mem_U_iff.2 ⟨?_, fun z hz => ?_⟩
    · rw [IsSymmetric, sym_smul hπ]; exact hF.conj_mem π hπ _ hsym
    · rw [mem_smul_iff] at hz
      have := ih _ hz
      rwa [smul_inv_smul] at this

/-- 定理 17.1 第 2 条：对 `π ∈ G` 和对象 `x`，`x ∈ U` 当且仅当 `π x ∈ U`。 -/
theorem smul_mem_U_iff (hF : IsNormalFilter G F) {π : Equiv.Perm A} (hπ : π ∈ G) {x : Obj A} :
    π • x ∈ U G F ↔ x ∈ U G F := by
  refine ⟨fun h => ?_, smul_mem_U hF hπ⟩
  have := smul_mem_U hF (G.inv_mem hπ) h
  rwa [inv_smul_smul] at this

/-- 定理 17.1 的证明所用：两个对称对象的 `sym` 的交属于 `F`。 -/
theorem sym_inf_mem (hF : IsNormalFilter G F) {x y : Obj A} (hx : IsSymmetric G F x)
    (hy : IsSymmetric G F y) : sym G x ⊓ sym G y ∈ F := hF.inf_mem _ hx _ hy

/-- 定理 17.1 的证明所用：`H ∈ F` 中的置换都不动 `x` 时，`x` 是对称的。 -/
theorem isSymmetric_of_le (hF : IsNormalFilter G F) {H : Subgroup (Equiv.Perm A)} (hH : H ∈ F)
    {x : Obj A} (h : ∀ π ∈ H, π • x = x) : IsSymmetric G F x :=
  hF.mono H hH _ (fun π hπ => ⟨hF.le H hH hπ, h π hπ⟩) inf_le_left

/-- 定理 17.1 第 3 条的证明（配对）：`x, y ∈ U` 推出 `{x, y} ∈ U`。 -/
theorem pair_mem_U (hF : IsNormalFilter G F) {x y : Obj A} (hx : x ∈ U G F) (hy : y ∈ U G F) :
    pair x y ∈ U G F := by
  refine mem_U_iff.2 ⟨isSymmetric_of_le hF (sym_inf_mem hF (mem_U_iff.1 hx).1 (mem_U_iff.1 hy).1)
    fun π hπ => ?_, fun z hz => ?_⟩
  · rw [smul_pair, (Subgroup.mem_inf.1 hπ).1.2, (Subgroup.mem_inf.1 hπ).2.2]
  · rcases mem_pair.1 hz with rfl | rfl <;> assumption

/-- 定理 17.1 第 3 条的证明（配对）：`x, y ∈ U` 推出 `(x, y) ∈ U`。 -/
theorem opair_mem_U (hF : IsNormalFilter G F) {x y : Obj A} (hx : x ∈ U G F) (hy : y ∈ U G F) :
    opair x y ∈ U G F :=
  pair_mem_U hF (pair_mem_U hF hx hx) (pair_mem_U hF hx hy)

end Model

end AC.Ch17
