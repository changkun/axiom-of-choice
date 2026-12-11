import AC.Ch17.Universe
import Mathlib.Algebra.Group.Action.Basic

/-!
# 带原子的宇宙中的集合运算（引理 17.1 第 1 至 4 条）

在 `Obj A` 中写出本章用到的集合：空集、无序对 `{x, y}`、有序对 `(x, y) = {{x}, {x, y}}`、
自然数（`nat n = {nat 0, …, nat (n - 1)}`）和 `ω`、原子组成的集合 `A`（`atoms`）、
并集、分离、幂集、像集。函数和关系按第 0.3 节写成有序对组成的集合：`IsFunction f` 说 `f` 是由
有序对组成的集合，每个 `x` 至多对应一个 `y`；`(x, y) ∈ f` 读作 `f(x) = y`。线序 `IsLinearOrderOn R X`
是 `X` 上自反、反对称、传递、任意两个元素可比较的关系（第 0.3 节）。这些性质都只谈论对象的元素、
元素的元素，是有界的性质，所以对传递类中的对象，它们在类中与在整个宇宙中意思相同。

纯集合 `IsPure` 是满足"是集合并且元素都是纯集合"的最小的类，即元素、元素的元素等等之中都
没有原子的集合；正文说明它就是属于某个 `𝒫^α(∅)` 的集合。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里
Lean 没有检查选择公理的使用。
-/

namespace AC.Ch17

universe u

namespace Obj

variable {A : Type u}

/-! ### 引理 17.1 第 1 条：置换的作用是群作用 -/

/-- 引理 17.1 第 1 条：`(π ∘ σ) x = π (σ x)`，恒等置换不动任何对象，所以 `x ↦ π x` 是全体对象之间的
双射，逆映射是 `x ↦ π⁻¹ x`。 -/
theorem smul_mul_one_inv (π σ : Equiv.Perm A) :
    (∀ x : Obj A, (π * σ) • x = π • σ • x) ∧ (∀ x : Obj A, (1 : Equiv.Perm A) • x = x) ∧
      (∀ x : Obj A, π⁻¹ • π • x = x ∧ π • π⁻¹ • x = x) :=
  ⟨fun x => mul_smul π σ x, fun x => one_smul _ x, fun x => ⟨inv_smul_smul π x, smul_inv_smul π x⟩⟩

/-! ### 引理 17.1 第 2 条：置换保持属于关系 -/

/-- 引理 17.1 第 2 条：`y ∈ x` 当且仅当 `π y ∈ π x`。 -/
theorem smul_mem_smul_iff (π : Equiv.Perm A) {x y : Obj A} : π • y ∈ π • x ↔ y ∈ x := by
  rcases atom_or_range x with ⟨a, rfl⟩ | ⟨ι, f, rfl⟩
  · simp
  · simp only [smul_range, mem_range, smul_left_cancel_iff]

/-- 引理 17.1 第 2 条：`z ∈ π x` 当且仅当 `π⁻¹ z ∈ x`。 -/
theorem mem_smul_iff (π : Equiv.Perm A) {x z : Obj A} : z ∈ π • x ↔ π⁻¹ • z ∈ x := by
  rw [← smul_mem_smul_iff π (x := x) (y := π⁻¹ • z), smul_inv_smul]

/-- 引理 17.1 的证明所用：原子的像是原子，集合的像是集合。 -/
@[simp] theorem isSet_smul_iff (π : Equiv.Perm A) {x : Obj A} : IsSet (π • x) ↔ IsSet x := by
  rcases atom_or_range x with ⟨a, rfl⟩ | ⟨ι, f, rfl⟩
  · simp
  · simp only [smul_range, isSet_range]

/-- 引理 17.1 的证明所用：`x`、`y` 是集合，`y` 的元素恰好是满足 `π⁻¹ z ∈ x` 的 `z`，则 `π x = y`。 -/
theorem smul_eq_of_mem_iff (π : Equiv.Perm A) {x y : Obj A} (hx : IsSet x) (hy : IsSet y)
    (h : ∀ z, z ∈ y ↔ π⁻¹ • z ∈ x) : π • x = y :=
  ext ((isSet_smul_iff π).2 hx) hy fun z => by rw [mem_smul_iff, h]

/-! ### 空集、无序对、有序对 -/

/-- 定义 17.1 第 2 条（空集公理）：没有元素的集合。 -/
noncomputable def empty : Obj A := range (PEmpty.elim : PEmpty.{u + 1} → Obj A)

/-- 定义 17.1 第 2 条：空集没有元素。 -/
@[simp] theorem not_mem_empty {y : Obj A} : y ∉ (empty : Obj A) := by simp [empty]

/-- 定义 17.1 第 2 条：空集是集合。 -/
theorem isSet_empty : IsSet (empty : Obj A) := isSet_range _

/-- 第 0.2 节的配对公理：无序对 `{x, y}`。 -/
noncomputable def pair (x y : Obj A) : Obj A := range fun b : ULift.{u} Bool => cond b.down x y

/-- 第 0.2 节：`z ∈ {x, y}` 当且仅当 `z = x` 或 `z = y`。 -/
@[simp] theorem mem_pair {x y z : Obj A} : z ∈ pair x y ↔ z = x ∨ z = y := by
  simp only [pair, mem_range]
  constructor
  · rintro ⟨⟨b⟩, rfl⟩; cases b <;> simp
  · rintro (rfl | rfl)
    · exact ⟨⟨true⟩, rfl⟩
    · exact ⟨⟨false⟩, rfl⟩

/-- 第 0.2 节：无序对是集合。 -/
theorem isSet_pair (x y : Obj A) : IsSet (pair x y) := isSet_range _

/-- 第 0.2 节：`{x, y} = {y, x}`。 -/
theorem pair_comm (x y : Obj A) : pair x y = pair y x :=
  ext (isSet_pair x y) (isSet_pair y x) fun z => by simp [or_comm]

/-- 第 0.3 节：有序对 `(x, y) = {{x}, {x, y}}`。 -/
noncomputable def opair (x y : Obj A) : Obj A := pair (pair x x) (pair x y)

/-- 定理 0.3.1 的证明所用：`{a, b} = {c, c}` 推出 `a = c` 并且 `b = c`。 -/
theorem pair_eq_single {a b c : Obj A} (h : pair a b = pair c c) : a = c ∧ b = c := by
  have ha : a ∈ pair c c := h ▸ mem_pair.2 (Or.inl rfl)
  have hb : b ∈ pair c c := h ▸ mem_pair.2 (Or.inr rfl)
  simp only [mem_pair, or_self] at ha hb
  exact ⟨ha, hb⟩

/-- 定理 0.3.1：`(x, y) = (x', y')` 当且仅当 `x = x'` 并且 `y = y'`。 -/
theorem opair_inj {x y x' y' : Obj A} : opair x y = opair x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have hx : x = x' := by
    have : pair x x ∈ opair x' y' := h ▸ mem_pair.2 (Or.inl rfl)
    rcases mem_pair.1 this with h' | h'
    · exact (pair_eq_single h').1
    · exact ((pair_eq_single h'.symm).1).symm
  subst hx
  refine ⟨rfl, ?_⟩
  have hxy : pair x y ∈ opair x y' := h ▸ mem_pair.2 (Or.inr rfl)
  rcases mem_pair.1 hxy with h' | h'
  · -- `{x, y} = {x}`，于是 `y = x`，再由 `{x, y'} ∈ {{x}}` 得 `y' = x`。
    have hy : y = x := (pair_eq_single h').2
    subst hy
    have : pair y y' ∈ opair y y := h ▸ mem_pair.2 (Or.inr rfl)
    simp only [opair, mem_pair, or_self] at this
    exact ((pair_eq_single this).2).symm
  · have : y ∈ pair x y' := h' ▸ mem_pair.2 (Or.inr rfl)
    rcases mem_pair.1 this with hy | hy
    · subst hy
      have : y' ∈ pair y y := h'.symm ▸ mem_pair.2 (Or.inr rfl)
      rcases mem_pair.1 this with h'' | h'' <;> exact h''.symm
    · exact hy

/-- 引理 17.1 第 4 条：`π {x, y} = {π x, π y}`。 -/
@[simp] theorem smul_pair (π : Equiv.Perm A) (x y : Obj A) : π • pair x y = pair (π • x) (π • y) := by
  simp only [pair, smul_range]
  congr 1; funext b; cases b.down <;> rfl

/-- 引理 17.1 第 4 条：`π (x, y) = (π x, π y)`。 -/
@[simp] theorem smul_opair (π : Equiv.Perm A) (x y : Obj A) :
    π • opair x y = opair (π • x) (π • y) := by
  simp [opair]

/-! ### 原子组成的集合 `A`、自然数和 `ω` -/

/-- 定义 17.1：原子组成的集合 `A`，即常元 `A` 在这个模型中的值。 -/
noncomputable def atoms : Obj A := range (atom : A → Obj A)

/-- 定义 17.1：属于 `A` 的对象恰好是原子。 -/
@[simp] theorem mem_atoms {y : Obj A} : y ∈ (atoms : Obj A) ↔ ∃ a, atom a = y := by
  simp [atoms]

/-- 定义 17.1 第 1 条：`A` 是集合。 -/
theorem isSet_atoms : IsSet (atoms : Obj A) := isSet_range _

/-- 引理 17.1 第 3 条：`π A = A`。 -/
@[simp] theorem smul_atoms (π : Equiv.Perm A) : π • (atoms : Obj A) = atoms := by
  simp only [atoms, smul_range, smul_atom]
  refine range_ext fun y => ?_
  simp only [mem_range]
  exact ⟨fun ⟨a, h⟩ => ⟨π a, h⟩, fun ⟨a, h⟩ => ⟨π⁻¹ a, by simpa using h⟩⟩

/-- 第 5 章：自然数 `n = {0, 1, …, n - 1}`。 -/
noncomputable def nat : ℕ → Obj A
  | n => range fun i : ULift.{u} (Fin n) => nat (i.down : ℕ)
decreasing_by exact i.down.isLt

/-- 第 5 章：`y ∈ n` 当且仅当 `y` 是某个小于 `n` 的自然数。 -/
theorem mem_nat {n : ℕ} {y : Obj A} : y ∈ (nat n : Obj A) ↔ ∃ k < n, nat k = y := by
  rw [nat, mem_range]
  exact ⟨fun ⟨i, h⟩ => ⟨i.down, i.down.isLt, h⟩, fun ⟨k, hk, h⟩ => ⟨⟨⟨k, hk⟩⟩, h⟩⟩

/-- 第 5 章：自然数是集合。 -/
theorem isSet_nat (n : ℕ) : IsSet (nat n : Obj A) := by rw [nat]; exact isSet_range _

/-- 第 5 章：不同的自然数是不同的集合。 -/
theorem nat_inj {m n : ℕ} : (nat m : Obj A) = nat n ↔ m = n := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  by_contra hmn
  rcases Nat.lt_or_gt_of_ne hmn with hlt | hlt
  · have : (nat m : Obj A) ∈ (nat n : Obj A) := mem_nat.2 ⟨m, hlt, rfl⟩
    rw [← h] at this; exact mem_irrefl _ this
  · have : (nat n : Obj A) ∈ (nat m : Obj A) := mem_nat.2 ⟨n, hlt, rfl⟩
    rw [h] at this; exact mem_irrefl _ this

/-- 第 5 章（无穷公理）：自然数组成的集合 `ω`。 -/
noncomputable def omega : Obj A := range fun n : ULift.{u} ℕ => nat n.down

/-- 第 5 章：`ω` 的元素恰好是自然数。 -/
@[simp] theorem mem_omega {y : Obj A} : y ∈ (omega : Obj A) ↔ ∃ n, nat n = y := by
  simp only [omega, mem_range]
  exact ⟨fun ⟨n, h⟩ => ⟨n.down, h⟩, fun ⟨n, h⟩ => ⟨⟨n⟩, h⟩⟩

/-! ### 由公式分出的集合 -/

/-- 第 0.2 节的分离模式所用：`x` 的元素组成的集合以 `Type u` 中的类型为标号。 -/
instance small_setOf_mem (x : Obj A) : Small.{u} {z : Obj A | z ∈ x} := small_mem x

/-- 第 0.2 节的分离模式所用：`{z ∈ x : P z}` 以 `Type u` 中的类型为标号。 -/
instance small_sep (x : Obj A) (P : Obj A → Prop) : Small.{u} {z : Obj A | z ∈ x ∧ P z} :=
  small_subset (s := {z : Obj A | z ∈ x}) fun _ h => h.1

/-- 第 0.2 节（分离模式）：`{z ∈ x : P z}`。 -/
noncomputable def sep (x : Obj A) (P : Obj A → Prop) : Obj A := ofSmall {z | z ∈ x ∧ P z}

/-- 第 0.2 节：`z ∈ {z ∈ x : P z}` 当且仅当 `z ∈ x` 并且 `P z`。 -/
@[simp] theorem mem_sep {x z : Obj A} {P : Obj A → Prop} : z ∈ sep x P ↔ z ∈ x ∧ P z :=
  mem_ofSmall

/-- 第 0.2 节：分出的是集合。 -/
theorem isSet_sep (x : Obj A) (P : Obj A → Prop) : IsSet (sep x P) := isSet_range _

/-- 第 0.2 节的并集公理所用：`x` 的元素的元素组成的集合以 `Type u` 中的类型为标号。 -/
instance small_sUnion (x : Obj A) : Small.{u} {z : Obj A | ∃ y ∈ x, z ∈ y} :=
  small_of_surjective
    (f := fun p : (Σ y : {y : Obj A // y ∈ x}, {z : Obj A // z ∈ y.1}) =>
      (⟨p.2.1, p.1.1, p.1.2, p.2.2⟩ : {z : Obj A | ∃ y ∈ x, z ∈ y}))
    fun ⟨z, y, hy, hz⟩ => ⟨⟨⟨y, hy⟩, ⟨z, hz⟩⟩, rfl⟩

/-- 第 0.2 节（并集公理）：`⋃ x`，即 `x` 的元素的元素组成的集合。 -/
noncomputable def sUnion (x : Obj A) : Obj A := ofSmall {z | ∃ y ∈ x, z ∈ y}

/-- 第 0.2 节：`z ∈ ⋃ x` 当且仅当 `z` 属于 `x` 的某个元素。 -/
@[simp] theorem mem_sUnion {x z : Obj A} : z ∈ sUnion x ↔ ∃ y ∈ x, z ∈ y := mem_ofSmall

/-- 第 0.2 节：并集是集合。 -/
theorem isSet_sUnion (x : Obj A) : IsSet (sUnion x) := isSet_range _

/-- 第 0.2 节的幂集公理所用：`x` 的子集组成的集合以 `Type u` 中的类型为标号，因为子集由它的
元素确定。 -/
instance small_powerset (x : Obj A) : Small.{u} {y : Obj A | IsSet y ∧ ∀ z ∈ y, z ∈ x} := by
  refine small_of_injective (β := Set {z : Obj A // z ∈ x}) (f := fun y => {z | z.1 ∈ y.1}) ?_
  intro y y' h
  have h' : {z : {z : Obj A // z ∈ x} | z.1 ∈ y.1} = {z | z.1 ∈ y'.1} := h
  refine Subtype.ext <| ext y.2.1 y'.2.1 fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · exact (Set.ext_iff.1 h' ⟨z, y.2.2 z hz⟩).1 hz
  · exact (Set.ext_iff.1 h' ⟨z, y'.2.2 z hz⟩).2 hz

/-- 第 0.2 节（幂集公理）：`x` 的子集组成的集合；子集要求是集合。 -/
noncomputable def powerset (x : Obj A) : Obj A := ofSmall {y | IsSet y ∧ ∀ z ∈ y, z ∈ x}

/-- 第 0.2 节：`y ∈ 𝒫(x)` 当且仅当 `y` 是集合并且 `y ⊆ x`。 -/
@[simp] theorem mem_powerset {x y : Obj A} : y ∈ powerset x ↔ IsSet y ∧ ∀ z ∈ y, z ∈ x :=
  mem_ofSmall

/-- 第 0.2 节：幂集是集合。 -/
theorem isSet_powerset (x : Obj A) : IsSet (powerset x) := isSet_range _

/-- 定理 17.2 第 3 条、引理 17.5 第 4 条：类 `C` 中看到的 `x` 的幂集 `𝒫(x) ∩ C`；`C` 是置换模型时
就是模型中的幂集。 -/
noncomputable def powersetIn (C : Set (Obj A)) (x : Obj A) : Obj A := sep (powerset x) (· ∈ C)

/-- 第 0.2 节（替换模式）：像集 `{F z : z ∈ x}`。 -/
noncomputable def image (x : Obj A) (F : Obj A → Obj A) : Obj A := ofSmall (F '' {z | z ∈ x})

/-- 第 0.2 节：`w ∈ {F z : z ∈ x}` 当且仅当有 `z ∈ x` 使 `F z = w`。 -/
@[simp] theorem mem_image {x w : Obj A} {F : Obj A → Obj A} : w ∈ image x F ↔ ∃ z ∈ x, F z = w := by
  simp [image]

/-- 第 0.2 节：`F` 与 `F'` 在 `x` 上相同时，两个像集相同。 -/
theorem image_congr {x : Obj A} {F F' : Obj A → Obj A} (h : ∀ z ∈ x, F z = F' z) :
    image x F = image x F' :=
  ext (isSet_range _) (isSet_range _) fun w => by
    simp only [mem_image]
    exact exists_congr fun z => ⟨fun ⟨hz, e⟩ => ⟨hz, (h z hz).symm.trans e⟩,
      fun ⟨hz, e⟩ => ⟨hz, (h z hz).trans e⟩⟩

/-- 第 0.2 节：像集是集合。 -/
theorem isSet_image (x : Obj A) (F : Obj A → Obj A) : IsSet (image x F) := isSet_range _

/-- 引理 17.1 的推论：`π {z ∈ x : P z} = {z ∈ π x : P (π⁻¹ z)}`。 -/
theorem smul_sep (π : Equiv.Perm A) (x : Obj A) (P : Obj A → Prop) :
    π • sep x P = sep (π • x) fun z => P (π⁻¹ • z) :=
  smul_eq_of_mem_iff π (isSet_sep x P) (isSet_sep _ _) fun z => by
    simp only [mem_sep, mem_smul_iff]

/-- 引理 17.1 的推论：`π 𝒫(x) = 𝒫(π x)`。 -/
theorem smul_powerset (π : Equiv.Perm A) (x : Obj A) : π • powerset x = powerset (π • x) :=
  smul_eq_of_mem_iff π (isSet_powerset x) (isSet_powerset _) fun z => by
    simp only [mem_powerset, isSet_smul_iff]
    refine and_congr_right fun _ => ⟨fun h w hw => ?_, fun h w hw => ?_⟩
    · rw [mem_smul_iff, inv_inv] at hw
      exact (smul_mem_smul_iff π).1 (h _ hw)
    · rw [mem_smul_iff]; exact h _ ((smul_mem_smul_iff π⁻¹).2 hw)

/-- 引理 17.1 的推论：`π {F z : z ∈ x} = {π F(π⁻¹ z) : z ∈ π x}`。 -/
theorem smul_image (π : Equiv.Perm A) (x : Obj A) (F : Obj A → Obj A) :
    π • image x F = image (π • x) fun z => π • F (π⁻¹ • z) :=
  smul_eq_of_mem_iff π (isSet_image x F) (isSet_image _ _) fun w => by
    simp only [mem_image, mem_smul_iff]
    constructor
    · rintro ⟨z, hz, h⟩
      exact ⟨π⁻¹ • z, hz, by rw [← h, inv_smul_smul]⟩
    · rintro ⟨z, hz, h⟩
      exact ⟨π • z, by rwa [inv_smul_smul], by rw [inv_smul_smul, h, smul_inv_smul]⟩

/-! ### 纯集合（定义 17.2） -/

/-- 定义 17.2：纯集合，即满足"是集合并且元素都是纯集合"的最小的类。 -/
inductive IsPure : Obj A → Prop
  | intro {x : Obj A} : IsSet x → (∀ y ∈ x, IsPure y) → IsPure x

/-- 定义 17.2：纯集合的元素是纯集合。 -/
theorem IsPure.mem {x y : Obj A} (hx : IsPure x) (hy : y ∈ x) : IsPure y := by
  cases hx with | intro _ h => exact h y hy

/-- 定义 17.2：纯集合是集合。 -/
theorem IsPure.isSet {x : Obj A} (hx : IsPure x) : IsSet x := by
  cases hx with | intro h _ => exact h

/-- 定义 17.2 之后的说明：自然数是纯集合。 -/
theorem isPure_nat (n : ℕ) : IsPure (nat n : Obj A) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine ⟨isSet_nat n, fun y hy => ?_⟩
    obtain ⟨k, hk, rfl⟩ := mem_nat.1 hy
    exact ih k hk

/-- 定义 17.2 之后的说明：`ω` 是纯集合。 -/
theorem isPure_omega : IsPure (omega : Obj A) := by
  refine ⟨isSet_range _, fun y hy => ?_⟩
  obtain ⟨n, rfl⟩ := mem_omega.1 hy
  exact isPure_nat n

/-- 引理 17.1 第 3 条：纯集合 `x` 满足 `π x = x`。 -/
theorem smul_of_isPure (π : Equiv.Perm A) {x : Obj A} (hx : IsPure x) : π • x = x := by
  induction hx with
  | intro hset _ ih =>
    refine ext ((isSet_smul_iff π).2 hset) hset fun z => ?_
    rw [mem_smul_iff]
    constructor
    · intro hz
      have h := ih _ hz
      rw [smul_inv_smul] at h
      rwa [← h] at hz
    · intro hz
      have h : π⁻¹ • z = z := by rw [inv_smul_eq_iff, ih z hz]
      rw [h]; exact hz

/-- 引理 17.1 第 3 条：`π` 不移动自然数。 -/
@[simp] theorem smul_nat (π : Equiv.Perm A) (n : ℕ) : π • (nat n : Obj A) = nat n :=
  smul_of_isPure π (isPure_nat n)

/-- 引理 17.1 第 3 条：`π` 不移动 `ω`。 -/
@[simp] theorem smul_omega (π : Equiv.Perm A) : π • (omega : Obj A) = omega :=
  smul_of_isPure π isPure_omega

/-! ### 函数与关系 -/

/-- 第 0.3 节：`x ⊆ y`。 -/
def Subset (x y : Obj A) : Prop := ∀ z ∈ x, z ∈ y

/-- 第 0.3 节：`f` 是函数，即由有序对组成的集合，每个 `x` 至多对应一个 `y`。 -/
def IsFunction (f : Obj A) : Prop :=
  IsSet f ∧ (∀ p ∈ f, ∃ x y, p = opair x y) ∧ ∀ x y y', opair x y ∈ f → opair x y' ∈ f → y = y'

/-- 第 0.3 节：`f` 是定义域为 `X` 的函数。 -/
def IsFunctionOn (f X : Obj A) : Prop :=
  IsFunction f ∧ ∀ x, x ∈ X ↔ ∃ y, opair x y ∈ f

/-- 第 0.3 节：`f` 是从 `X` 到 `Y` 的函数。 -/
def IsFunctionFromTo (f X Y : Obj A) : Prop :=
  IsFunctionOn f X ∧ ∀ x y, opair x y ∈ f → y ∈ Y

/-- 第 0.3 节：函数 `f` 是单射。 -/
def IsInjective (f : Obj A) : Prop := ∀ x x' y, opair x y ∈ f → opair x' y ∈ f → x = x'

/-- 第 0.3 节：`f` 是从 `X` 到 `Y` 的双射。 -/
def IsBijection (f X Y : Obj A) : Prop :=
  IsFunctionFromTo f X Y ∧ IsInjective f ∧ ∀ y ∈ Y, ∃ x, opair x y ∈ f

/-- 第 0.3 节、第 1 章：`g` 是集合族 `X` 的选择函数：定义域为 `X`，`g(x) ∈ x`。 -/
def IsChoiceFunction (g X : Obj A) : Prop :=
  IsFunctionOn g X ∧ ∀ x y, opair x y ∈ g → y ∈ x

/-- 第 0.3 节：`R` 是 `X` 上的线序：`R` 由 `X` 的元素的有序对组成，自反、反对称、传递，
任意两个元素可比较。 -/
def IsLinearOrderOn (R X : Obj A) : Prop :=
  IsSet R ∧ (∀ p ∈ R, ∃ x ∈ X, ∃ y ∈ X, p = opair x y) ∧ (∀ x ∈ X, opair x x ∈ R) ∧
    (∀ x y, opair x y ∈ R → opair y x ∈ R → x = y) ∧
    (∀ x y z, opair x y ∈ R → opair y z ∈ R → opair x z ∈ R) ∧
    ∀ x ∈ X, ∀ y ∈ X, opair x y ∈ R ∨ opair y x ∈ R

/-- 第 0.3 节：在类 `C` 中看，`R` 是 `X` 上的良序：`R` 是线序，`X` 的每个属于 `C` 的非空子集
有最小元。`C` 是全体对象时就是通常的良序；`C` 是置换模型时是模型中的良序。 -/
def IsWellOrderOnIn (C : Set (Obj A)) (R X : Obj A) : Prop :=
  IsLinearOrderOn R X ∧ ∀ S ∈ C, IsSet S → Subset S X → (∃ s, s ∈ S) →
    ∃ m ∈ S, ∀ s ∈ S, opair m s ∈ R

/-- 引理 17.1 第 4 条：`f` 是函数时，`π f` 也是函数。 -/
theorem isFunction_smul (π : Equiv.Perm A) {f : Obj A} (hf : IsFunction f) : IsFunction (π • f) := by
  refine ⟨(isSet_smul_iff π).2 hf.1, fun p hp => ?_, fun x y y' h₁ h₂ => ?_⟩
  · rw [mem_smul_iff] at hp
    obtain ⟨x, y, hxy⟩ := hf.2.1 _ hp
    exact ⟨π • x, π • y, by rw [← smul_opair, ← hxy, smul_inv_smul]⟩
  · rw [mem_smul_iff, smul_opair] at h₁ h₂
    have := hf.2.2 _ _ _ h₁ h₂
    simpa using congrArg (π • ·) this

/-- 引理 17.1 第 4 条：`(x, y) ∈ f` 当且仅当 `(π x, π y) ∈ π f`，即 `(π f)(π x) = π (f(x))`。 -/
theorem opair_mem_smul_iff (π : Equiv.Perm A) {f x y : Obj A} :
    opair (π • x) (π • y) ∈ π • f ↔ opair x y ∈ f := by
  rw [← smul_opair, smul_mem_smul_iff]

/-- 引理 17.1 第 4 条：如果 `f` 是函数，那么 `π f` 是定义域为 `π (dom f)` 的函数，并且
`(π f)(π x) = π (f(x))`。定义域写成满足 `IsFunctionOn f X` 的 `X`。 -/
theorem isFunctionOn_smul (π : Equiv.Perm A) {f X : Obj A} (hf : IsFunctionOn f X) :
    IsFunctionOn (π • f) (π • X) ∧ ∀ x y, opair x y ∈ f → opair (π • x) (π • y) ∈ π • f := by
  refine ⟨⟨isFunction_smul π hf.1, fun x => ?_⟩, fun x y h => (opair_mem_smul_iff π).2 h⟩
  rw [mem_smul_iff, hf.2]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨π • y, by rw [← smul_inv_smul π x, opair_mem_smul_iff]; exact hy⟩
  · rintro ⟨y, hy⟩
    refine ⟨π⁻¹ • y, ?_⟩
    rw [mem_smul_iff, smul_opair] at hy
    exact hy

/-- 定理 17.2 之后的说明：在整个宇宙中，由非空集合组成的每个集合 `X` 都有选择函数（Lean 中由选择公理
得到）。定理 17.2 第 4 条、定理 17.3 和引理 17.5 第 4 条说的是，这样的函数不在相应的置换模型中。 -/
theorem exists_choiceFunction (X : Obj A) (hX : ∀ x ∈ X, ∃ z, z ∈ x) :
    ∃ g, IsChoiceFunction g X := by
  classical
  let pick : Obj A → Obj A := fun x => if h : ∃ z, z ∈ x then h.choose else empty
  have hpick : ∀ x ∈ X, pick x ∈ x := fun x hx => by
    simp only [pick, hX x hx, ↓reduceDIte]
    exact (hX x hx).choose_spec
  refine ⟨image X fun x => opair x (pick x), ⟨⟨isSet_image _ _, fun p hp => ?_, fun x y y' h h' => ?_⟩,
    fun x => ⟨fun hx => ⟨_, mem_image.2 ⟨x, hx, rfl⟩⟩, fun ⟨y, hy⟩ => ?_⟩⟩, fun x y h => ?_⟩
  · obtain ⟨x, -, rfl⟩ := mem_image.1 hp
    exact ⟨_, _, rfl⟩
  · obtain ⟨x₁, -, h₁⟩ := mem_image.1 h
    obtain ⟨x₂, -, h₂⟩ := mem_image.1 h'
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h₁
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h₂
    rfl
  · obtain ⟨x', hx', h⟩ := mem_image.1 hy
    obtain ⟨rfl, -⟩ := opair_inj.1 h
    exact hx'
  · obtain ⟨x', hx', h⟩ := mem_image.1 h
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h
    exact hpick _ hx'

end Obj

end AC.Ch17
