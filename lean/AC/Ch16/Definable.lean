import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.Cardinal.Arithmetic
import Foundation.FirstOrder.SetTheory.ZF.ZF

/-!
# 可定义集（定义 16.1）

陈述建立在 Mathlib 的 `ZFSet` 上，与第 5、15、23、37 章一样，说的是 Lean 中造出的这一个集合论模型。
集合 `A` 连同属于关系组成的结构 `(A, ∈)` 写成 `(A : Set ZFSet)`：`A` 的元素组成的类型，属于关系是
`ZFSet` 的属于关系的限制（Foundation 的 `submodel`）。公式是 Foundation 的 `SetTheorySemisentence (n + 1)`：
`n + 1` 个变元，`#0` 是正文的 `v`，`#1, …, #n` 是参数变元 `w₁, …, wₙ`，不含别的自由变元。
`A ⊧/(b :> a) φ` 说 `φ` 在 `(A, ∈)` 中对 `v = b`、`wᵢ = aᵢ` 成立，`b :> a` 是 `b` 后面接上参数组 `a`。

* `IsDefinable A X`：有公式 `φ(v, w₁, …, wₙ)` 和 `A` 的元素 `a₁, …, aₙ`，使 `A` 的元素 `b` 属于 `X`，
  当且仅当 `(A, ∈) ⊨ φ[b, a₁, …, aₙ]`。
* `Def A`：由分离模式从 `𝒫(A)` 中分出满足 `IsDefinable A` 的子集。`Def_empty` 说正文对空集的约定
  `Def(∅) = {∅}` 由这个定义得到。
* 检验：`exactlyOne_two`（例 16.1 的公式 φ₂ 在 `({0, 2}, ∈)` 中对 `2` 成立，在全体集合中不成立：量词只取遍
  `A` 的元素）、`self_mem_Def`（`A ∈ Def(A)`）、`empty_mem_Def`、`mem_Def_of_finite`（`A` 的有限子集，例 16.1
  最后一段的公式）、`mem_Def_of_mem`（传递集 `A` 的元素 `x` 由公式 `v ∈ w` 取参数 `x` 定义，
  定理 16.1 证明的第一步）、`card_Def_le`（16.1 节：公式只有可数多个，每个只带有限多个参数）。
  传递集中的序数组成的集合属于 `Def(A)` 是 `AC.Ch16.Hierarchy` 中的 `sep_isOrdinal_mem_Def`。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

open FFL FFL.FirstOrder Cardinal

namespace AC.Ch16

universe u

/-- 定义 16.1：`X` 是 `A` 上的可定义集：有公式 `φ(v, w₁, …, wₙ)`（`n` 可以是 `0`）和 `A` 的元素
`a₁, …, aₙ`，使 `A` 的元素 `b` 属于 `X` 当且仅当 `(A, ∈) ⊨ φ[b, a₁, …, aₙ]`。 -/
def IsDefinable (A X : ZFSet.{u}) : Prop :=
  ∃ (n : ℕ) (φ : SetTheorySemisentence (n + 1)) (a : Fin n → (A : Set ZFSet.{u})),
    ∀ b : (A : Set ZFSet.{u}), (b : ZFSet.{u}) ∈ X ↔ (A : Set ZFSet.{u}) ⊧/(b :> a) φ

/-- 定义 16.1：`Def(A)`，`A` 上全体可定义集组成的集合，由分离模式从 `𝒫(A)` 中分出。 -/
def Def (A : ZFSet.{u}) : ZFSet.{u} := (ZFSet.powerset A).sep (IsDefinable A)

/-- 定义 16.1：`X ∈ Def(A)` 当且仅当 `X ⊆ A` 并且 `X` 是 `A` 上的可定义集。 -/
theorem mem_Def {A X : ZFSet.{u}} : X ∈ Def A ↔ X ⊆ A ∧ IsDefinable A X := by
  simp [Def, ZFSet.mem_sep, ZFSet.mem_powerset]

/-- 定义 16.1：`Def(A) ⊆ 𝒫(A)`。 -/
theorem Def_subset_powerset (A : ZFSet.{u}) : Def A ⊆ ZFSet.powerset A := fun _ hX =>
  ZFSet.mem_powerset.2 (mem_Def.1 hX).1

/-- 定义 16.1：正文对空集的约定 `Def(∅) = {∅}` 由定义得到：`∅` 的子集只有 `∅`，它由任何公式定义。 -/
theorem Def_empty : Def (∅ : ZFSet.{u}) = {∅} := by
  ext X
  simp only [mem_Def, ZFSet.mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    exact ZFSet.ext fun z => ⟨fun hz => h hz, fun hz => absurd hz (ZFSet.notMem_empty _)⟩
  · rintro rfl
    refine ⟨fun _ h => h, 0, ⊥, ![], fun b => ?_⟩
    exact absurd b.2 (ZFSet.notMem_empty _)

/-- 例 16.1 的公式 φ₂(v)："`v` 恰有一个元素"。 -/
def exactlyOne : SetTheorySemisentence 1 :=
  “v. (∃ u, u ∈ v) ∧ ∀ u, ∀ w, u ∈ v → w ∈ v → u = w”

/-- 例 16.1 所用：φ₂ 在结构 `(S, ∈)` 中对 `b` 成立，当且仅当 `S` 中恰有一个元素属于 `b`。 -/
theorem eval_exactlyOne (S : Set ZFSet.{u}) (b : S) :
    S ⊧/![b] exactlyOne ↔
      (∃ x : S, (x : ZFSet.{u}) ∈ (b : ZFSet.{u})) ∧
        ∀ x y : S, (x : ZFSet.{u}) ∈ (b : ZFSet.{u}) → (y : ZFSet.{u}) ∈ (b : ZFSet.{u}) → x = y := by
  simp [exactlyOne, SetTheory.submodel_mem_iff]

/-- 定义 16.1 的检验（例 16.1）：取 `2 = {0, 1}`。φ₂ 在 `({0, 2}, ∈)` 中对 `2` 成立，因为 `1` 不在这个结构中，
量词取不到它；在全体集合组成的结构中，φ₂ 对 `2` 不成立。 -/
theorem exactlyOne_two :
    let two : ZFSet.{u} := {∅, {∅}}
    (({∅, two} : ZFSet.{u}) : Set ZFSet.{u}) ⊧/![⟨two, by simp⟩] exactlyOne ∧
      ¬ (Set.univ : Set ZFSet.{u}) ⊧/![⟨two, trivial⟩] exactlyOne := by
  intro two
  refine ⟨(eval_exactlyOne _ _).2 ⟨⟨⟨∅, by simp⟩, by simp [two]⟩, ?_⟩, fun h => ?_⟩
  · -- `{0, 2}` 中属于 `2` 的只有 `0`：`2 ∉ 2`。
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hx2 hy2
    simp only [SetLike.mem_coe, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hx hy
    have hne : ∀ z : ZFSet.{u}, z = two → z ∉ two := fun z hz h => by
      rw [hz] at h; exact ZFSet.mem_irrefl _ h
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl
      · rfl
      · exact absurd hy2 (hne _ rfl)
    · exact absurd hx2 (hne _ rfl)
  · -- 在全体集合中，`0` 和 `1` 是 `2` 的两个不同的元素。
    obtain ⟨-, h⟩ := (eval_exactlyOne _ _).1 h
    have := h ⟨∅, trivial⟩ ⟨{∅}, trivial⟩ (by simp [two]) (by simp [two])
    have h' : (∅ : ZFSet.{u}) = {∅} := congrArg Subtype.val this
    have : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.2 rfl
    rw [← h'] at this
    exact ZFSet.notMem_empty _ this

/-- 定义 16.1 的检验：`A ∈ Def(A)`，由公式 `v = v` 定义。 -/
theorem self_mem_Def (A : ZFSet.{u}) : A ∈ Def A := by
  refine mem_Def.2 ⟨fun _ h => h, 0, “v. v = v”, ![], fun b => ?_⟩
  simp

/-- 定义 16.1 的检验：`∅ ∈ Def(A)`，由公式 `v ≠ v` 定义。 -/
theorem empty_mem_Def (A : ZFSet.{u}) : ∅ ∈ Def A := by
  refine mem_Def.2 ⟨fun z hz => absurd hz (ZFSet.notMem_empty _), 0, “v. v ≠ v”, ![], fun b => ?_⟩
  simp

/-- 定义 16.1 的检验（例 16.1 最后一段）：`A` 的每个有限子集 `X = {a₁, …, aₖ}` 属于 `Def(A)`，
由公式 `v = w₁ ∨ ⋯ ∨ v = wₖ` 取参数 `a₁, …, aₖ` 定义（`k = 0` 时是空的析取 `⊥`）。 -/
theorem mem_Def_of_finite {A X : ZFSet.{u}} (hXA : X ⊆ A) (hX : (X : Set ZFSet.{u}).Finite) :
    X ∈ Def A := by
  have : Finite (X : Set ZFSet.{u}) := hX
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (X : Set ZFSet.{u})
  let a : Fin k → (A : Set ZFSet.{u}) := fun i => ⟨e.symm i, hXA (e.symm i).2⟩
  let φ : SetTheorySemisentence (k + 1) :=
    Matrix.disj fun i : Fin k => Semiformula.rel Language.Eq.eq ![#0, #i.succ]
  refine mem_Def.2 ⟨hXA, k, φ, a, fun b => ?_⟩
  simp only [φ, Matrix.disj_hom_prop, Semiformula.eval_rel]
  constructor
  · intro hb
    refine ⟨e ⟨b, hb⟩, ?_⟩
    show (b :> a) 0 = (b :> a) (e ⟨b, hb⟩).succ
    simp [a]
  · rintro ⟨i, hi⟩
    have hi' : b = a i := hi
    rw [hi']
    exact (e.symm i).2

/-- 定义 16.1 的检验（定理 16.1 证明的第一步）：`A` 是传递集，`x ∈ A`。则 `x ⊆ A`，并且
`x = {s ∈ A : (A, ∈) ⊨ (v ∈ w)[s, x]}`，即 `x` 由公式 `v ∈ w` 取参数 `x` 定义，所以 `x ∈ Def(A)`。 -/
theorem mem_Def_of_mem {A x : ZFSet.{u}} (hA : A.IsTransitive) (hx : x ∈ A) : x ∈ Def A := by
  refine mem_Def.2 ⟨hA.subset_of_mem hx, 1, “v w. v ∈ w”, ![⟨x, hx⟩], fun b => ?_⟩
  simp
  exact Iff.rfl

/-- 定义 16.1 所用：公式 `φ` 取参数 `a` 在 `(A, ∈)` 上定义的子集 `{b ∈ A : (A, ∈) ⊨ φ[b, a]}`。 -/
def definedBy (A : ZFSet.{u}) {n : ℕ} (φ : SetTheorySemisentence (n + 1))
    (a : Fin n → (A : Set ZFSet.{u})) : ZFSet.{u} :=
  A.sep fun b => ∃ hb : b ∈ A, (A : Set ZFSet.{u}) ⊧/((⟨b, hb⟩ : (A : Set ZFSet.{u})) :> a) φ

/-- 定义 16.1：`Def(A)` 的元素恰好是形如 `{b ∈ A : (A, ∈) ⊨ φ[b, a]}` 的集合。 -/
theorem mem_Def_iff_definedBy {A X : ZFSet.{u}} :
    X ∈ Def A ↔ ∃ (n : ℕ) (φ : SetTheorySemisentence (n + 1)) (a : Fin n → (A : Set ZFSet.{u})),
      X = definedBy A φ a := by
  rw [mem_Def]
  constructor
  · rintro ⟨hXA, n, φ, a, h⟩
    refine ⟨n, φ, a, ZFSet.ext fun z => ?_⟩
    simp only [definedBy, ZFSet.mem_sep]
    constructor
    · intro hz
      exact ⟨hXA hz, hXA hz, (h ⟨z, hXA hz⟩).1 hz⟩
    · rintro ⟨-, hz, h'⟩
      exact (h ⟨z, hz⟩).2 h'
  · rintro ⟨n, φ, a, rfl⟩
    refine ⟨fun z hz => (ZFSet.mem_sep.1 hz).1, n, φ, a, fun b => ?_⟩
    simp only [definedBy, ZFSet.mem_sep]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨b.2, b.2, h⟩⟩

/-- 16.1 节所用：集合 `A` 的元素组成的类型是 `Type u` 中的大小（Mathlib 的 `ZFSet.small_coe`）。 -/
instance small_coe_set (A : ZFSet.{u}) : Small.{u} (A : Set ZFSet.{u}) := ZFSet.small_coe A

/-- 16.1 节：`|Def(A)| ≤ max(ℵ₀, |A|)`。公式只有可数多个，每个只带有限多个参数，所以把公式和参数的
有限序列送到它们定义的集合，得到从一个大小不超过 `max(ℵ₀, |A|)` 的集合到 `Def(A)` 的满射。
`ZFSet.card` 是集合的基数。 -/
theorem card_Def_le (A : ZFSet.{u}) : (Def A).card ≤ max ℵ₀ A.card := by
  classical
  let C := (Σ n : ℕ, SetTheorySemisentence (n + 1)) × List (A : Set ZFSet.{u})
  -- 公式和参数的有限序列；序列的长度与公式的参数个数不同时送到 `∅`。
  let f : C → ZFSet.{u} := fun c =>
    if h : c.2.length = c.1.1 then definedBy A c.1.2 (fun i => c.2.get (Fin.cast h.symm i)) else ∅
  have hsub : Def A ⊆ ZFSet.range f := by
    intro X hX
    obtain ⟨n, φ, a, rfl⟩ := mem_Def_iff_definedBy.1 hX
    refine ZFSet.mem_range.2 ⟨(⟨n, φ⟩, List.ofFn a), ?_⟩
    simp only [f, List.length_ofFn, dite_eq_left]
    congr 1
    funext i
    simp
  have h1 := ZFSet.card_mono hsub
  have h2 : lift.{u + 1} (ZFSet.range f).card ≤ lift.{u} #C := ZFSet.lift_card_range_le
  have h3 : #C ≤ max ℵ₀ (lift.{u + 1} A.card) := by
    have hl : #(List (A : Set ZFSet.{u})) ≤ max ℵ₀ (lift.{u + 1} A.card) := by
      rw [← ZFSet.cardinalMk_coe_sort]
      exact mk_list_le_max _
    rw [mk_prod, lift_id'.{0, u + 1}]
    calc lift.{u + 1} #(Σ n : ℕ, SetTheorySemisentence (n + 1)) * #(List (A : Set ZFSet.{u}))
        ≤ ℵ₀ * max ℵ₀ (lift.{u + 1} A.card) := by
          gcongr
          simp
      _ ≤ max ℵ₀ (lift.{u + 1} A.card) := by
          rw [mul_eq_max_of_aleph0_le_left le_rfl (by simp [aleph0_ne_zero])]
          simp
  have h4 : lift.{u + 1} (Def A).card ≤ lift.{u + 1} (max ℵ₀ A.card) := by
    calc lift.{u + 1} (Def A).card ≤ lift.{u + 1} (ZFSet.range f).card := lift_le.2 h1
      _ ≤ lift.{u} #C := h2
      _ = #C := lift_id'.{u, u + 1} _
      _ ≤ max ℵ₀ (lift.{u + 1} A.card) := h3
      _ = lift.{u + 1} (max ℵ₀ A.card) := by simp
  exact lift_le.1 h4

end AC.Ch16
