import AC.Ch17.Sets
import Mathlib.SetTheory.Ordinal.Family
import Foundation.FirstOrder.SetTheory.Universe

/-!
# 层与纯集合（定义 17.2，命题 17.2）

`stage A o` 是定义 17.2 的 `𝒫^o(A)`，按序数递归写成 `A ∪ ⋃_{β<o} 𝒫(𝒫^β(A))`；
`mem_stage_zero`、`mem_stage_succ`、`mem_stage_limit` 证明它满足定义 17.2 的三个等式（每一层都是集合，
等式按元素写出）。命题 17.2 第 1 条是 `exists_mem_stage`。

命题 17.2 第 2 条说纯集合组成的类满足 ZF 的每条公理。这里的类是 `pureSets A`，它以属于关系的限制
作为集合论语言 `ℒₛₑₜ` 的结构（Foundation 的 `submodel`），`𝗭𝗙` 是 Foundation 的 ZF。证明不逐条验证：
Foundation 在 Lean 中造出了一个满足 `𝗭𝗙` 的结构 `Universe`（`Universe.models_zf`），这里造出从
`Universe` 到纯集合的保持属于关系的双射 `toPure`，再由 Foundation 的 `ElementaryEquiv.of_equiv`
得到两个结构满足同样的句子。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch17

universe u

open Obj FFL FFL.FirstOrder

variable {A : Type u}

/-! ### 层（定义 17.2，命题 17.2 第 1 条） -/

/-- 定义 17.2 所用：`A ∪ ⋃_{β<o} 𝒫(f β)` 以 `Type u` 中的类型为标号。 -/
instance small_stageSet (o : Ordinal.{u}) (f : Set.Iio o → Obj A) :
    Small.{u} {z : Obj A | z ∈ (atoms : Obj A) ∨ ∃ β, z ∈ powerset (f β)} :=
  small_of_surjective
    (f := fun p : {z : Obj A // z ∈ (atoms : Obj A)} ⊕ (Σ β : Set.Iio o, {z : Obj A // z ∈ powerset (f β)}) =>
      match p with
      | .inl z => (⟨z.1, Or.inl z.2⟩ : {z : Obj A | z ∈ (atoms : Obj A) ∨ ∃ β, z ∈ powerset (f β)})
      | .inr ⟨β, z⟩ => ⟨z.1, Or.inr ⟨β, z.2⟩⟩)
    fun ⟨z, hz⟩ => by
      rcases hz with hz | ⟨β, hz⟩
      · exact ⟨.inl ⟨z, hz⟩, rfl⟩
      · exact ⟨.inr ⟨β, ⟨z, hz⟩⟩, rfl⟩

/-- 定义 17.2：层 `𝒫^o(A) = A ∪ ⋃_{β<o} 𝒫(𝒫^β(A))`。 -/
noncomputable def stage (A : Type u) (o : Ordinal.{u}) : Obj A :=
  ofSmall {z : Obj A | z ∈ (atoms : Obj A) ∨ ∃ β : Set.Iio o, z ∈ powerset (stage A β.1)}
termination_by o
decreasing_by all_goals exact Set.mem_Iio.1 (Subtype.prop _)

/-- 定义 17.2：`z ∈ 𝒫^o(A)` 当且仅当 `z` 是原子或有 `β < o` 使 `z ⊆ 𝒫^β(A)`。 -/
theorem mem_stage {o : Ordinal.{u}} {z : Obj A} :
    z ∈ stage A o ↔ z ∈ (atoms : Obj A) ∨ ∃ β < o, z ∈ powerset (stage A β) := by
  rw [stage, mem_ofSmall]
  simp only [Set.mem_ofPred_eq]
  exact or_congr_right ⟨fun ⟨β, h⟩ => ⟨β.1, β.2, h⟩, fun ⟨β, hβ, h⟩ => ⟨⟨β, hβ⟩, h⟩⟩

/-- 定义 17.2：`β ≤ γ` 推出 `𝒫^β(A) ⊆ 𝒫^γ(A)`。 -/
theorem stage_mono {β γ : Ordinal.{u}} (h : β ≤ γ) {z : Obj A} (hz : z ∈ stage A β) :
    z ∈ stage A γ := by
  rw [mem_stage] at hz ⊢
  exact hz.imp_right fun ⟨δ, hδ, hz⟩ => ⟨δ, lt_of_lt_of_le hδ h, hz⟩

/-- 定义 17.2：`𝒫^0(A) = A`。 -/
theorem mem_stage_zero {z : Obj A} : z ∈ stage A 0 ↔ z ∈ (atoms : Obj A) := by
  rw [mem_stage]
  simp

/-- 定义 17.2：`𝒫^{α+1}(A) = 𝒫^α(A) ∪ 𝒫(𝒫^α(A))`。 -/
theorem mem_stage_succ {α : Ordinal.{u}} {z : Obj A} :
    z ∈ stage A (α + 1) ↔ z ∈ stage A α ∨ z ∈ powerset (stage A α) := by
  constructor
  · intro hz
    rcases mem_stage.1 hz with hz' | ⟨β, hβ, hz'⟩
    · exact Or.inl (mem_stage.2 (Or.inl hz'))
    · rcases (Order.lt_add_one_iff.1 hβ).lt_or_eq with hβ' | hβ'
      · exact Or.inl (mem_stage.2 (Or.inr ⟨β, hβ', hz'⟩))
      · exact Or.inr (hβ' ▸ hz')
  · rintro (hz | hz)
    · exact stage_mono (Order.lt_add_one_iff.2 le_rfl).le hz
    · exact mem_stage.2 (Or.inr ⟨α, Order.lt_add_one_iff.2 le_rfl, hz⟩)

/-- 定义 17.2：极限序数 `λ` 处 `𝒫^λ(A) = ⋃_{β<λ} 𝒫^β(A)`。 -/
theorem mem_stage_limit {l : Ordinal.{u}} (hl : Order.IsSuccLimit l) {z : Obj A} :
    z ∈ stage A l ↔ ∃ β < l, z ∈ stage A β := by
  constructor
  · intro hz
    rcases mem_stage.1 hz with hz | ⟨β, hβ, hz⟩
    · exact ⟨0, hl.bot_lt, mem_stage_zero.2 hz⟩
    · exact ⟨β + 1, hl.add_one_lt hβ, mem_stage_succ.2 (Or.inr hz)⟩
  · rintro ⟨β, hβ, hz⟩
    exact stage_mono hβ.le hz

/-- 命题 17.2 第 1 条：每个对象都属于某个 `𝒫^α(A)`。 -/
theorem exists_mem_stage (x : Obj A) : ∃ α : Ordinal.{u}, x ∈ stage A α := by
  induction x using Obj.induction with
  | _ x ih =>
    by_cases hx : IsSet x
    · choose o ho using ih
      -- 取各元素所在层的上确界 `O`，则 `x ⊆ 𝒫^O(A)`，`x ∈ 𝒫^{O+1}(A)`。
      let f : {y : Obj A // y ∈ x} → Ordinal.{u} := fun i => o i.1 i.2
      have hbdd : BddAbove (Set.range f) := Ordinal.bddAbove_of_small
      refine ⟨(⨆ i, f i) + 1, mem_stage_succ.2 (Or.inr (mem_powerset.2 ⟨hx, fun y hy => ?_⟩))⟩
      refine stage_mono ?_ (ho y hy)
      exact le_ciSup hbdd (⟨y, hy⟩ : {y : Obj A // y ∈ x})
    · obtain ⟨a, rfl⟩ := not_not.1 hx
      exact ⟨0, mem_stage_zero.2 (mem_atoms.2 ⟨a, rfl⟩)⟩

/-! ### 纯集合满足 ZF（命题 17.2 第 2 条） -/

/-- 命题 17.2 第 2 条：纯集合组成的类。 -/
def pureSets (A : Type u) : Set (Obj A) := {x | IsPure x}

/-- 命题 17.2 第 2 条的证明：Foundation 的 `Universe` 到 `Obj A` 的映射，`{y, …}` 送到 `{F y, …}`。 -/
noncomputable def ofUniverse : SetTheory.Universe.{u} → Obj A :=
  SetTheory.Universe.rec fun s _ => ofSmall s

/-- 命题 17.2 第 2 条的证明：`z ∈ F(x)` 当且仅当 `z = F(y)`，`y ∈ x`。 -/
theorem mem_ofUniverse {x : SetTheory.Universe.{u}} {z : Obj A} :
    z ∈ ofUniverse x ↔ ∃ y ∈ x, ofUniverse y = z := by
  conv_lhs => rw [← SetTheory.Universe.mk_coe x, ofUniverse, SetTheory.Universe.rec_mk]
  rw [mem_ofSmall]
  rfl

/-- 命题 17.2 第 2 条的证明：`F(x)` 是纯集合。 -/
theorem isPure_ofUniverse (x : SetTheory.Universe.{u}) : IsPure (ofUniverse x : Obj A) := by
  induction x using SetTheory.Universe.ind with
  | ind x ih =>
    refine ⟨?_, fun z hz => ?_⟩
    · conv => arg 1; rw [← SetTheory.Universe.mk_coe x, ofUniverse, SetTheory.Universe.rec_mk]
      exact isSet_ofSmall _
    · obtain ⟨y, hy, rfl⟩ := mem_ofUniverse.1 hz
      exact ih y hy

/-- 命题 17.2 第 2 条的证明：`F` 是单射。 -/
theorem ofUniverse_injective : Function.Injective (ofUniverse : SetTheory.Universe.{u} → Obj A) := by
  intro x
  induction x using SetTheory.Universe.ind with
  | ind x ih =>
    intro y hxy
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hwz⟩ := mem_ofUniverse.1 (hxy ▸ mem_ofUniverse.2 ⟨z, hz, rfl⟩ : ofUniverse z ∈ ofUniverse y)
      rw [ih z hz hwz.symm]; exact hw
    · intro hz
      obtain ⟨w, hw, hwz⟩ := mem_ofUniverse.1 (hxy.symm ▸ mem_ofUniverse.2 ⟨z, hz, rfl⟩ : ofUniverse z ∈ ofUniverse x)
      rw [← ih w hw hwz]; exact hw

/-- 命题 17.2 第 2 条的证明：每个纯集合都是某个 `F(x)`。 -/
theorem exists_ofUniverse_eq {x : Obj A} (hx : IsPure x) : ∃ u : SetTheory.Universe.{u}, ofUniverse u = x := by
  induction hx with
  | @intro x hset _ ih =>
    choose g hg using ih
    let s : Set SetTheory.Universe.{u} := {u | ofUniverse u ∈ x}
    have : Small.{u} s := small_of_injective (β := {y : Obj A // y ∈ x})
      (f := fun u => ⟨ofUniverse u.1, u.2⟩) fun u v h => Subtype.ext (ofUniverse_injective (congrArg Subtype.val h))
    refine ⟨SetTheory.Universe.mk s, ?_⟩
    have hm : ∀ z, z ∈ (ofUniverse (SetTheory.Universe.mk s) : Obj A) ↔ z ∈ x := fun z => by
      rw [mem_ofUniverse]
      simp only [SetTheory.Universe.mem_mk]
      exact ⟨fun ⟨u, hu, h⟩ => h ▸ hu, fun hz => ⟨g z hz, by rw [Set.mem_ofPred_eq, hg]; exact hz, hg z hz⟩⟩
    exact ext (isPure_ofUniverse _).isSet hset hm

/-- 命题 17.2 第 2 条的证明：`Universe` 与纯集合之间保持属于关系的双射。 -/
noncomputable def toPure (A : Type u) : SetTheory.Universe.{u} ≃ pureSets A :=
  Equiv.ofBijective (fun x => ⟨ofUniverse x, isPure_ofUniverse x⟩)
    ⟨fun _ _ h => ofUniverse_injective (congrArg Subtype.val h),
      fun ⟨_, hx⟩ => let ⟨u, hu⟩ := exists_ofUniverse_eq hx; ⟨u, Subtype.ext hu⟩⟩

/-- 命题 17.2 第 2 条的证明：纯集合组成的类非空，空集是纯集合。 -/
instance : Nonempty (pureSets A) := ⟨⟨empty, ⟨isSet_empty, fun _ h => (not_mem_empty h).elim⟩⟩⟩

/-- 命题 17.2 第 2 条：在 `Obj A` 中，ZF 的每条公理在纯集合组成的类中成立。 -/
theorem pure_models_zf : (pureSets A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  have : SetTheory.Universe.{u} ≡ₑ[ℒₛₑₜ] pureSets A := by
    refine Tarski.Structure.ElementaryEquiv.of_equiv (toPure A) (fun R v₁ v₂ hv => ?_) fun f => Empty.elim f
    cases R with
    | eq =>
      change v₁ 0 = v₁ 1 ↔ v₂ 0 = v₂ 1
      rw [← hv 0, ← hv 1]
      exact (toPure A).injective.eq_iff.symm
    | mem =>
      change v₁ 0 ∈ v₁ 1 ↔ (v₂ 0).1 ∈ (v₂ 1).1
      rw [← hv 0, ← hv 1]
      change _ ↔ ofUniverse (v₁ 0) ∈ (ofUniverse (v₁ 1) : Obj A)
      rw [mem_ofUniverse]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨y, hy, h⟩ => ofUniverse_injective h ▸ hy⟩
  exact Tarski.Structure.ElementaryEquiv.modelsTheory.1 SetTheory.Universe.models_zf

end AC.Ch17
