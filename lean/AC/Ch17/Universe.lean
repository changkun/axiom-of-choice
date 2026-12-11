import Mathlib.Logic.Small.Set
import Mathlib.Logic.Small.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Action.Defs

/-!
# 带原子的宇宙（定义 17.1、定义 17.3）

这里在 Lean 中造出带原子的集合论的一个模型，造法与 Mathlib 的 `PSet`、`ZFSet` 相同。原子组成的
集合是一个类型 `A : Type u`。预对象 `PreObj A` 或者是原子 `atom a`，或者是由一个类型 `ι : Type u`
标号的一族预对象；两个预对象按外延等价（原子只与自己等价，原子与集合不等价），`Obj A` 是商。
`y ∈ x` 说 `y` 是 `x` 的某个成员；原子没有元素。`Obj A` 在 `Type (u + 1)` 中，它的集合的大小
以 `Type u` 中的类型为限，这与 `ZFSet.{u}` 一样：它是在 Lean 中造出的一个模型，本章的定理说的
是这个模型，不是 `ZFA` 中的可证性。

`A` 的置换 `π` 逐层作用在对象上（定义 17.3）：原子 `a` 变成 `π a`，集合的每个元素换成它的像。
这是 `Equiv.Perm A` 在 `Obj A` 上的群作用 `MulAction`。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里
Lean 没有检查选择公理的使用。
-/

namespace AC.Ch17

universe u

/-- 定义 17.1 的模型：预对象，或者是原子 `atom a`，或者是由类型 `ι` 标号的一族预对象。 -/
inductive PreObj (A : Type u) : Type (u + 1)
  | atom : A → PreObj A
  | set (ι : Type u) (f : ι → PreObj A) : PreObj A

namespace PreObj

variable {A : Type u}

/-- 定义 17.1 的模型：预对象的外延等价。原子只与同一个原子等价，集合与原子不等价，两个集合等价
当且仅当一个的每个成员与另一个的某个成员等价。 -/
def Equiv : PreObj A → PreObj A → Prop
  | atom a, atom b => a = b
  | set _ f, set _ g => (∀ i, ∃ j, Equiv (f i) (g j)) ∧ ∀ j, ∃ i, Equiv (f i) (g j)
  | atom _, set _ _ => False
  | set _ _, atom _ => False

/-- 定义 17.1 的模型：外延等价是自反的。 -/
protected theorem Equiv.refl : ∀ x : PreObj A, Equiv x x
  | atom _ => rfl
  | set _ f => ⟨fun i => ⟨i, Equiv.refl (f i)⟩, fun i => ⟨i, Equiv.refl (f i)⟩⟩

/-- 定义 17.1 的模型：外延等价的 Euclid 性质，由它得到对称和传递。 -/
protected theorem Equiv.euc : ∀ {x y z : PreObj A}, Equiv x y → Equiv z y → Equiv x z
  | atom _, atom _, atom _, h₁, h₂ => (h₁ : _ = _).trans (h₂ : _ = _).symm
  | set _ _, set _ _, set _ _, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩ =>
    ⟨fun i =>
        let ⟨j, hij⟩ := h₁ i
        let ⟨k, hkj⟩ := h₄ j
        ⟨k, Equiv.euc hij hkj⟩,
      fun k =>
        let ⟨j, hkj⟩ := h₃ k
        let ⟨i, hij⟩ := h₂ j
        ⟨i, Equiv.euc hij hkj⟩⟩
  | atom _, set _ _, _, h, _ => (h : False).elim
  | set _ _, atom _, _, h, _ => (h : False).elim
  | atom _, atom _, set _ _, _, h => (h : False).elim
  | set _ _, set _ _, atom _, _, h => (h : False).elim

/-- 定义 17.1 的模型：外延等价是对称的。 -/
protected theorem Equiv.symm {x y : PreObj A} (h : Equiv x y) : Equiv y x :=
  Equiv.euc (Equiv.refl y) h

/-- 定义 17.1 的模型：外延等价是传递的。 -/
protected theorem Equiv.trans {x y z : PreObj A} (h₁ : Equiv x y) (h₂ : Equiv y z) : Equiv x z :=
  Equiv.euc h₁ h₂.symm

/-- 定义 17.1 的模型：外延等价作为 `Setoid`。 -/
instance setoid (A : Type u) : Setoid (PreObj A) :=
  ⟨Equiv, Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- 定义 17.1 的模型：预对象之间的属于关系。原子没有成员。 -/
protected def Mem (y : PreObj A) : PreObj A → Prop
  | atom _ => False
  | set _ f => ∃ i, Equiv y (f i)

/-- 定义 17.1 的模型：属于关系与外延等价相容。 -/
theorem Mem.congr {y y' x x' : PreObj A} (hy : Equiv y y') (hx : Equiv x x') :
    PreObj.Mem y x → PreObj.Mem y' x' := by
  cases x with
  | atom _ => intro h; exact h.elim
  | set ι f =>
    cases x' with
    | atom _ => exact (hx : False).elim
    | set κ g =>
      rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := hx.1 i
      exact ⟨j, hy.symm.trans (hi.trans hj)⟩

/-- 定义 17.3 的模型：置换 `π` 逐层作用在预对象上。 -/
def smul (π : Equiv.Perm A) : PreObj A → PreObj A
  | atom a => atom (π a)
  | set ι f => set ι fun i => smul π (f i)

/-- 定义 17.3 的模型：置换的作用与外延等价相容。 -/
theorem Equiv.smul (π : Equiv.Perm A) : ∀ {x y : PreObj A}, Equiv x y → Equiv (smul π x) (smul π y)
  | atom _, atom _, h => congrArg π (h : _ = _)
  | set _ _, set _ _, ⟨h₁, h₂⟩ =>
    ⟨fun i => let ⟨j, h⟩ := h₁ i; ⟨j, Equiv.smul π h⟩,
      fun j => let ⟨i, h⟩ := h₂ j; ⟨i, Equiv.smul π h⟩⟩
  | atom _, set _ _, h => (h : False).elim
  | set _ _, atom _, h => (h : False).elim

/-- 定义 17.3 的模型：恒等置换不动预对象。 -/
theorem smul_one : ∀ x : PreObj A, smul 1 x = x
  | atom _ => rfl
  | set ι f => by simp only [smul]; exact congrArg (set ι) (funext fun i => smul_one (f i))

/-- 定义 17.3 的模型：`(π ∘ σ) x = π (σ x)`。 -/
theorem smul_mul (π σ : Equiv.Perm A) : ∀ x : PreObj A, smul (π * σ) x = smul π (smul σ x)
  | atom _ => rfl
  | set ι f => by simp only [smul]; exact congrArg (set ι) (funext fun i => smul_mul π σ (f i))

end PreObj

/-- 定义 17.1 的模型：带原子的宇宙 `Obj A`，即预对象按外延等价的商。 -/
abbrev Obj (A : Type u) : Type (u + 1) := Quotient (PreObj.setoid A)

namespace Obj

variable {A : Type u}

/-- 定义 17.1 的模型：`y ∈ x`。 -/
instance : Membership (Obj A) (Obj A) :=
  ⟨fun x y => Quotient.liftOn₂ y x PreObj.Mem fun _ _ _ _ hy hx =>
    propext ⟨PreObj.Mem.congr hy hx, PreObj.Mem.congr hy.symm hx.symm⟩⟩

/-- 定义 17.1 的模型：原子 `a` 作为对象。 -/
def atom (a : A) : Obj A := Quotient.mk _ (PreObj.atom a)

/-- 定义 17.1 的模型：由类型 `ι : Type u` 标号的一族对象 `f` 组成的集合 `{f i : i ∈ ι}`。 -/
noncomputable def range {ι : Type u} (f : ι → Obj A) : Obj A :=
  Quotient.mk _ (PreObj.set ι fun i => (f i).out)

/-- 定义 17.1 的模型：`y ∈ range f` 当且仅当 `y` 是某个 `f i`。 -/
@[simp] theorem mem_range {ι : Type u} {f : ι → Obj A} {y : Obj A} :
    y ∈ range f ↔ ∃ i, f i = y := by
  induction y using Quotient.inductionOn with
  | h y =>
    change (∃ i, PreObj.Equiv y (f i).out) ↔ _
    refine exists_congr fun i => ?_
    rw [eq_comm, ← Quotient.out_eq (f i), Quotient.eq, Quotient.out_eq]
    exact ⟨fun h => h, fun h => h⟩

/-- 定义 17.1 的模型：原子没有元素。 -/
@[simp] theorem not_mem_atom {a : A} {y : Obj A} : y ∉ atom a := by
  induction y using Quotient.inductionOn with
  | h y => exact fun h => (h : False)

/-- 定义 17.1 的模型：不同的原子是不同的对象。 -/
@[simp] theorem atom_inj {a b : A} : atom a = atom b ↔ a = b :=
  ⟨fun h => (Quotient.exact h : PreObj.Equiv _ _), fun h => h ▸ rfl⟩

/-- 定义 17.1 的模型：原子不是集合。 -/
theorem atom_ne_range {a : A} {ι : Type u} {f : ι → Obj A} : atom a ≠ range f :=
  fun h => (Quotient.exact h : PreObj.Equiv _ _)

/-- 定义 17.1 的模型：每个对象或者是原子，或者是一族对象组成的集合。 -/
theorem atom_or_range (x : Obj A) :
    (∃ a, x = atom a) ∨ ∃ (ι : Type u) (f : ι → Obj A), x = range f := by
  induction x using Quotient.inductionOn with
  | h x =>
    cases x with
    | atom a => exact Or.inl ⟨a, rfl⟩
    | set ι f =>
      refine Or.inr ⟨ι, fun i => Quotient.mk _ (f i), Quotient.sound ?_⟩
      refine ⟨fun i => ⟨i, ?_⟩, fun i => ⟨i, ?_⟩⟩ <;>
        exact (Quotient.exact (Quotient.out_eq (Quotient.mk (PreObj.setoid A) (f i)))).symm

/-- 定义 17.1 的模型：`x` 是原子。 -/
def IsAtom (x : Obj A) : Prop := ∃ a, x = atom a

/-- 定义 17.1：不是原子的对象称为集合。 -/
def IsSet (x : Obj A) : Prop := ¬ IsAtom x

/-- 定义 17.1 的模型：集合都是某一族对象组成的集合。 -/
theorem IsSet.exists_range {x : Obj A} (hx : IsSet x) :
    ∃ (ι : Type u) (f : ι → Obj A), x = range f :=
  (atom_or_range x).resolve_left hx

/-- 定义 17.1 的模型：`range f` 是集合。 -/
theorem isSet_range {ι : Type u} (f : ι → Obj A) : IsSet (range f) :=
  fun ⟨_, h⟩ => atom_ne_range h.symm

/-- 定义 17.1 的模型：原子不是集合。 -/
@[simp] theorem not_isSet_atom (a : A) : ¬ IsSet (atom a) := fun h => h ⟨a, rfl⟩

/-- 定义 17.1 的模型：两族对象给出的集合，元素相同就相等。 -/
theorem range_ext {ι κ : Type u} {f : ι → Obj A} {g : κ → Obj A}
    (h : ∀ y, y ∈ range f ↔ y ∈ range g) : range f = range g := by
  refine Quotient.sound ⟨fun i => ?_, fun j => ?_⟩
  · obtain ⟨j, hj⟩ := mem_range.1 ((h (f i)).1 (mem_range.2 ⟨i, rfl⟩))
    exact ⟨j, Quotient.exact (s := PreObj.setoid A)
      (show Quotient.mk _ (f i).out = Quotient.mk _ (g j).out by rw [Quotient.out_eq, Quotient.out_eq, hj])⟩
  · obtain ⟨i, hi⟩ := mem_range.1 ((h (g j)).2 (mem_range.2 ⟨j, rfl⟩))
    exact ⟨i, Quotient.exact (s := PreObj.setoid A)
      (show Quotient.mk _ (f i).out = Quotient.mk _ (g j).out by rw [Quotient.out_eq, Quotient.out_eq, hi])⟩

/-- 定义 17.1 第 3 条（外延公理只对集合成立）：两个集合的元素相同，它们就相等。 -/
theorem ext {x y : Obj A} (hx : IsSet x) (hy : IsSet y) (h : ∀ z, z ∈ x ↔ z ∈ y) : x = y := by
  obtain ⟨ι, f, rfl⟩ := hx.exists_range
  obtain ⟨κ, g, rfl⟩ := hy.exists_range
  exact range_ext h

/-- 定义 17.1 的模型：每个对象的元素组成的集合以 `Type u` 中的类型为标号。 -/
instance small_mem (x : Obj A) : Small.{u} {y : Obj A // y ∈ x} := by
  rcases atom_or_range x with ⟨a, rfl⟩ | ⟨ι, f, rfl⟩
  · exact small_of_injective (β := PEmpty.{u + 1}) (f := fun y => (not_mem_atom y.2).elim)
      fun y => (not_mem_atom y.2).elim
  · exact small_of_surjective (f := fun i : ι => (⟨f i, mem_range.2 ⟨i, rfl⟩⟩ : {y // y ∈ range f}))
      fun y => let ⟨i, h⟩ := mem_range.1 y.2; ⟨i, Subtype.ext h⟩

/-- 定义 17.1 的模型：由 `Type u` 标号的对象组成的集合 `s` 是一个对象。 -/
noncomputable def ofSmall (s : Set (Obj A)) [Small.{u} s] : Obj A :=
  range fun i : Shrink.{u} s => ((equivShrink s).symm i).1

/-- 定义 17.1 的模型：`ofSmall s` 的元素就是 `s` 的元素。 -/
@[simp] theorem mem_ofSmall {s : Set (Obj A)} [Small.{u} s] {y : Obj A} :
    y ∈ ofSmall s ↔ y ∈ s := by
  simp only [ofSmall, mem_range]
  exact ⟨fun ⟨i, h⟩ => h ▸ ((equivShrink s).symm i).2,
    fun h => ⟨equivShrink s ⟨y, h⟩, by simp⟩⟩

/-- 定义 17.1 的模型：`ofSmall s` 是集合。 -/
theorem isSet_ofSmall (s : Set (Obj A)) [Small.{u} s] : IsSet (ofSmall s) := isSet_range _

/-- 定义 17.1 的模型：属于关系是良基的，即对全体对象可以作 `∈` 归纳。 -/
theorem mem_wf : WellFounded (fun y x : Obj A => y ∈ x) := by
  refine ⟨fun x => ?_⟩
  induction x using Quotient.inductionOn with
  | h x =>
    induction x with
    | atom a => exact ⟨_, fun y hy => (not_mem_atom hy).elim⟩
    | set ι f ih =>
      refine ⟨_, fun y hy => ?_⟩
      induction y using Quotient.inductionOn with
      | h y =>
        obtain ⟨i, hi⟩ := (hy : ∃ i, PreObj.Equiv y (f i))
        have : (Quotient.mk _ y : Obj A) = Quotient.mk _ (f i) := Quotient.sound hi
        rw [this]; exact ih i

/-- 定义 17.1 的模型：对全体对象的 `∈` 归纳。 -/
theorem induction {P : Obj A → Prop} (h : ∀ x, (∀ y ∈ x, P y) → P x) (x : Obj A) : P x :=
  mem_wf.induction x h

/-- 定义 17.1 的模型：没有对象属于它自己。 -/
theorem mem_irrefl (x : Obj A) : x ∉ x :=
  induction (P := fun x => x ∉ x) (fun x ih hx => ih x hx hx) x

/-! ### 置换的作用（定义 17.3） -/

/-- 定义 17.3：置换 `π` 作用在对象上。 -/
instance : SMul (Equiv.Perm A) (Obj A) :=
  ⟨fun π => Quotient.map (PreObj.smul π) fun _ _ h => PreObj.Equiv.smul π h⟩

/-- 定义 17.3：原子 `a` 的像是原子 `π a`。 -/
@[simp] theorem smul_atom (π : Equiv.Perm A) (a : A) : π • atom a = atom (π a) := rfl

/-- 定义 17.3：集合 `{f i}` 的像是 `{π (f i)}`。 -/
@[simp] theorem smul_range (π : Equiv.Perm A) {ι : Type u} (f : ι → Obj A) :
    π • range f = range fun i => π • f i := by
  refine Quotient.sound ⟨fun i => ⟨i, ?_⟩, fun i => ⟨i, ?_⟩⟩ <;>
  · refine Quotient.exact (s := PreObj.setoid A) ?_
    change _ = Quotient.mk _ (Quotient.out (π • f i))
    rw [Quotient.out_eq]
    conv_rhs => rw [← Quotient.out_eq (f i)]
    rfl

/-- 定义 17.3、引理 17.1 第 1 条：置换的作用是群作用，`(π ∘ σ) x = π (σ x)`，恒等置换不动任何对象。 -/
instance : MulAction (Equiv.Perm A) (Obj A) where
  one_smul x := by
    induction x using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (PreObj.smul_one x)
  mul_smul π σ x := by
    induction x using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (PreObj.smul_mul π σ x)

end Obj

end AC.Ch17
