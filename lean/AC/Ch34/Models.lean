import AC.Ch34.OperationT
import Mathlib.SetTheory.ZFC.Basic

/-!
# 假设能否同时成立

以概括实例为假设的定理，假设不能同时成立时就是空的。这里给出两个结构，并说明推论 34.1 的假设
没有有限的结构。

* 只有一个元素、它属于自己的结构 `onePoint` 满足定理 34.1 第 1、4 条和定理 34.2 第 2 条的论证的
  全部假设（外延公理、全集、幂集），也满足配对公理。
* Mathlib 的 `ZFSet`（ZFC 的一个模型）满足定理 34.3 的论证的全部假设：外延公理、配对公理、
  对角线集合、恒等函数、`𝒫₁(A)` 和 `𝒫(A)`；也满足引理 34.1 的论证的全部假设。在那里这些实例都由
  ZF 的公理得到：`{a, b}`、`𝒫(a)`、`⋃ a` 由配对、幂集、并集公理给出，其余的由分离模式从这样得到的
  集合中分出。
* `no_finite_cantor_univ`：配对公理、全集和对角线集合的实例在任何有限结构中不能同时成立。
  推论 34.1 的论证用到这几条，所以它的假设没有有限的结构。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch34

open AC.Ch30 (Extensionality IsPair Pairing IsOrdPair Value)
open scoped ZFSet

universe u

/-- 定理 34.1、34.2 所用：只有一个元素、它属于自己的结构。 -/
def onePoint : Unit → Unit → Prop := fun _ _ => True

/-- 定理 34.1 第 1、4 条和定理 34.2 第 2 条的论证的假设，在 `onePoint` 中同时成立。 -/
theorem onePoint_instances :
    Extensionality onePoint ∧ UnivInstance onePoint ∧ PowerInstance onePoint ∧
      Pairing onePoint := by
  refine ⟨fun _ _ _ => rfl, ⟨(), fun _ => ?_⟩, fun _ => ⟨(), fun _ => ?_⟩,
    fun _ _ => ⟨(), fun _ => ?_⟩⟩ <;> simp [onePoint]

/-- 定理 34.3 的论证的假设，在 Mathlib 的 `ZFSet` 中同时成立。 -/
theorem zfset_cantor_instances :
    Extensionality (fun x y : ZFSet.{u} => x ∈ y) ∧ Pairing (fun x y : ZFSet.{u} => x ∈ y) ∧
      DiagonalInstance (fun x y : ZFSet.{u} => x ∈ y) ∧
      IdentityInstance (fun x y : ZFSet.{u} => x ∈ y) ∧
      SingletonsInstance (fun x y : ZFSet.{u} => x ∈ y) ∧
      PowerInstance (fun x y : ZFSet.{u} => x ∈ y) := by
  refine ⟨fun a b h => ZFSet.ext h, fun a b => ⟨{a, b}, fun x => ZFSet.mem_pair⟩,
    fun A g => ⟨ZFSet.sep _ A, fun a => ZFSet.mem_sep⟩, fun c => ?_, fun A => ?_,
    fun a => ⟨ZFSet.powerset a, fun x => by simp [ZFSet.mem_powerset, ZFSet.subset_def]⟩⟩
  · -- 恒等函数从 `𝒫(𝒫(c))` 中分出：`(u, u) = {{u}, {u, u}}`，`{u} ⊆ c`。
    refine ⟨ZFSet.sep (fun z => ∃ u, u ∈ c ∧ IsOrdPair (· ∈ ·) u u z) (ZFSet.powerset
      (ZFSet.powerset c)), fun z => ⟨fun h => (ZFSet.mem_sep.1 h).2, fun h => ?_⟩⟩
    refine ZFSet.mem_sep.2 ⟨?_, h⟩
    obtain ⟨u, hu, s, t, hs, ht, hz⟩ := h
    simp only [ZFSet.mem_powerset, ZFSet.subset_def]
    intro w hw x hx
    rcases (hz w).1 hw with rfl | rfl
    · exact ((hs x).1 hx).elim (· ▸ hu) (· ▸ hu)
    · exact ((ht x).1 hx).elim (· ▸ hu) (· ▸ hu)
  · -- `𝒫₁(A)` 从 `𝒫(A)` 中分出。
    refine ⟨ZFSet.sep (fun y => ∃ a, a ∈ A ∧ IsPair (· ∈ ·) a a y) (ZFSet.powerset A),
      fun y => ⟨fun h => (ZFSet.mem_sep.1 h).2, fun h => ZFSet.mem_sep.2 ⟨?_, h⟩⟩⟩
    obtain ⟨a, ha, hy⟩ := h
    simp only [ZFSet.mem_powerset, ZFSet.subset_def]
    intro x hx
    exact ((hy x).1 hx).elim (· ▸ ha) (· ▸ ha)

/-- 引理 34.1 所用：在 `ZFSet` 中，元素都属于 `B` 的条件给出一个集合（分离模式）。 -/
private lemma zf_exists_of_bound {P : ZFSet.{u} → Prop} (B : ZFSet.{u}) (hB : ∀ z, P z → z ∈ B) :
    ∃ c : ZFSet.{u}, ∀ z, z ∈ c ↔ P z :=
  ⟨ZFSet.sep P B, fun z => ⟨fun h => (ZFSet.mem_sep.1 h).2, fun h => ZFSet.mem_sep.2 ⟨hB z h, h⟩⟩⟩

/-- 引理 34.1 所用：在 `ZFSet` 中，`a ∈ X` 时 `{a} ∈ 𝒫(X)`。 -/
private lemma zf_singleton_mem {a s X : ZFSet.{u}} (hs : IsPair (· ∈ ·) a a s) (ha : a ∈ X) :
    s ∈ ZFSet.powerset X := by
  simp only [ZFSet.mem_powerset, ZFSet.subset_def]
  intro x hx
  exact ((hs x).1 hx).elim (· ▸ ha) (· ▸ ha)

/-- 引理 34.1 所用：在 `ZFSet` 中，`a, b ∈ X` 时 `(a, b) ∈ 𝒫(𝒫(X))`。 -/
private lemma zf_ordPair_mem {a b z X : ZFSet.{u}} (hz : IsOrdPair (· ∈ ·) a b z) (ha : a ∈ X)
    (hb : b ∈ X) : z ∈ ZFSet.powerset (ZFSet.powerset X) := by
  obtain ⟨s, t, hs, ht, hz⟩ := hz
  simp only [ZFSet.mem_powerset, ZFSet.subset_def]
  intro w hw x hx
  rcases (hz w).1 hw with rfl | rfl
  · exact ((hs x).1 hx).elim (· ▸ ha) (· ▸ ha)
  · exact ((ht x).1 hx).elim (· ▸ ha) (· ▸ hb)

/-- 引理 34.1 所用：在 `ZFSet` 中，`(a, b) ∈ f` 时 `a` 和 `b` 属于 `⋃⋃f`。 -/
private lemma zf_value_mem {f a b : ZFSet.{u}} (h : Value (· ∈ ·) f a b) :
    a ∈ ⋃₀ ⋃₀ f ∧ b ∈ ⋃₀ ⋃₀ f := by
  obtain ⟨q, ⟨s, t, -, ht, hq⟩, hqf⟩ := h
  have htU : t ∈ ⋃₀ f := ZFSet.mem_sUnion_of_mem ((hq t).2 (Or.inr rfl)) hqf
  exact ⟨ZFSet.mem_sUnion_of_mem ((ht a).2 (Or.inl rfl)) htU,
    ZFSet.mem_sUnion_of_mem ((ht b).2 (Or.inr rfl)) htU⟩

/-- 引理 34.1 的论证的假设，在 Mathlib 的 `ZFSet` 中同时成立。 -/
theorem zfset_operationT_instances :
    Extensionality (fun x y : ZFSet.{u} => x ∈ y) ∧ Pairing (fun x y : ZFSet.{u} => x ∈ y) ∧
      SingletonMapInstance (fun x y : ZFSet.{u} => x ∈ y) ∧
      SingletonUnmapInstance (fun x y : ZFSet.{u} => x ∈ y) ∧
      ImageInstance (fun x y : ZFSet.{u} => x ∈ y) ∧
      ImageMapInstance (fun x y : ZFSet.{u} => x ∈ y) ∧
      PreimageInstance (fun x y : ZFSet.{u} => x ∈ y) ∧
      UnionInstance (fun x y : ZFSet.{u} => x ∈ y) ∧
      SingletonsInstance (fun x y : ZFSet.{u} => x ∈ y) ∧
      UnionSingletonMapInstance (fun x y : ZFSet.{u} => x ∈ y) ∧
      PowerInstance (fun x y : ZFSet.{u} => x ∈ y) := by
  obtain ⟨hext, hpair, -, -, hS, hP⟩ := zfset_cantor_instances.{u}
  refine ⟨hext, hpair, fun f => ?_, fun g => ?_, fun f X => ?_, fun f A => ?_,
    fun f A Y => ⟨ZFSet.sep _ A, fun x => ZFSet.mem_sep⟩,
    fun X => ⟨⋃₀ X, fun x => ZFSet.mem_sUnion.trans (by simp [and_comm])⟩, hS, fun C => ?_, hP⟩
  · -- `({a}, {b})`，`a, b ∈ ⋃⋃f`。
    refine zf_exists_of_bound (ZFSet.powerset (ZFSet.powerset (ZFSet.powerset (⋃₀ ⋃₀ f))))
      fun z ⟨a, b, hab, sa, sb, ha, hb, hz⟩ => zf_ordPair_mem hz
        (zf_singleton_mem ha (zf_value_mem hab).1) (zf_singleton_mem hb (zf_value_mem hab).2)
  · -- `(a, b)`，`{a}, {b} ∈ ⋃⋃g`，所以 `a, b ∈ ⋃⋃⋃g`。
    refine zf_exists_of_bound (ZFSet.powerset (ZFSet.powerset (⋃₀ ⋃₀ ⋃₀ g)))
      fun z ⟨a, b, ⟨sa, sb, ha, hb, hab⟩, hz⟩ => zf_ordPair_mem hz
        (ZFSet.mem_sUnion_of_mem ((ha a).2 (Or.inl rfl)) (zf_value_mem hab).1)
        (ZFSet.mem_sUnion_of_mem ((hb b).2 (Or.inl rfl)) (zf_value_mem hab).2)
  · exact zf_exists_of_bound (⋃₀ ⋃₀ f) fun y ⟨x, _, hxy⟩ => (zf_value_mem hxy).2
  · -- `(X, f[X])`，`X ⊆ A`，`f[X] ⊆ ⋃⋃f`。
    refine zf_exists_of_bound
      (ZFSet.powerset (ZFSet.powerset (ZFSet.powerset A ∪ ZFSet.powerset (⋃₀ ⋃₀ f))))
      fun z ⟨X, Y, hX, hY, hz⟩ => zf_ordPair_mem hz ?_ ?_
    · exact ZFSet.mem_union.2 (Or.inl (ZFSet.mem_powerset.2 fun w hw => hX w hw))
    · refine ZFSet.mem_union.2 (Or.inr (ZFSet.mem_powerset.2 fun y hy => ?_))
      obtain ⟨x, -, hxy⟩ := (hY y).1 hy
      exact (zf_value_mem hxy).2
  · -- `(X, {⋃X})`，`X ⊆ C`，`⋃X ⊆ ⋃C`。
    refine zf_exists_of_bound (ZFSet.powerset (ZFSet.powerset
      (ZFSet.powerset C ∪ ZFSet.powerset (ZFSet.powerset (⋃₀ C)))))
      fun z ⟨X, s, hX, ⟨U, hU, hs⟩, hz⟩ => zf_ordPair_mem hz ?_ ?_
    · exact ZFSet.mem_union.2 (Or.inl (ZFSet.mem_powerset.2 fun w hw => hX w hw))
    · refine ZFSet.mem_union.2 (Or.inr (zf_singleton_mem hs (ZFSet.mem_powerset.2 fun x hx => ?_)))
      obtain ⟨y, hxy, hyX⟩ := (hU x).1 hx
      exact ZFSet.mem_sUnion_of_mem hxy (hX y hyX)

/-- 推论 34.1 的假设：配对公理、全集和对角线集合的实例在任何有限结构中不能同时成立。
`a ↦ {a}` 是单射，在有限集上它是满射，所以全集是某个 `{b}`，结构只有一个元素 `b`，`b ∈ b`；
这时对角线集合的条件含 `b ∉ b`，它是空集，而结构中没有空集。 -/
theorem no_finite_cantor_univ {V : Type u} [Finite V] {mem : V → V → Prop}
    (hpair : Pairing mem) (hU : UnivInstance mem)
    (hdiag : DiagonalInstance mem) : False := by
  choose s hs using fun a => hpair a a
  have hinj : Function.Injective s := fun a b h => eq_of_singleton_eq (hs a) (h ▸ hs b)
  obtain ⟨v, hv⟩ := hU
  obtain ⟨b, hb⟩ := Finite.surjective_of_injective hinj v
  -- 每个元素都属于 `V = {b}`，所以等于 `b`。
  have hall : ∀ x, x = b := fun x => ((hs b x).1 (hb ▸ (hv x).2 rfl)).elim id id
  have hbb : mem b b := hall v ▸ (hv b).2 rfl
  obtain ⟨D, hD⟩ := hdiag b b
  obtain ⟨-, u, Y, -, -, hnot⟩ := (hD b).1 (hall D ▸ hbb)
  exact hnot (hall Y ▸ hbb)

end AC.Ch34
