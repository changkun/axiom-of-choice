import Mathlib.Order.OrderIsoNat
import Mathlib.SetTheory.Ordinal.Arithmetic
import AC.Sec05

/-!
# 共尾子集、共尾度、正则基数与奇异基数（定义 19.1、19.2，引理 19.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

Mathlib 的共尾度 `Ordinal.cof` 是共尾子集的最小基数，它的理论建立在选择公理上；在 Lean 中 `ω₁` 是正则基数
（`Cardinal.isRegular_aleph_one`）。所以这里不用它，按定义 19.1、19.2 不用选择公理的说法另写：

* 序数 `α` 作为集合是 `Set.Iio α`，它的子集是 `Set (Set.Iio α)`；共尾子集是 Mathlib 的 `IsCofinal`：
  对每个 `γ < α` 有 `ξ ∈ X` 使 `γ ≤ ξ`。"`X` 的序型是 `β`"写成有从 `Set.Iio β` 到 `X` 的序同构。
* `HasCofinalOfType α β`：`α` 有序型为 `β` 的共尾子集。`IsCof α β`：`cf(α) = β`，即 `β` 是这些序型中最小的
  一个（Mathlib 的 `IsLeast`）。`IsRegular κ` 是 `cf(κ) = κ`，`IsSingular κ` 是 `cf(κ) < κ`。正文对阿列夫
  定义后两者，这里的定义对每个序数写出，用到时 `κ` 是阿列夫。
* 引理 19.1：照正文的证明。`y_n = max{e(0), …, e(n)}` 是 `runMax e n`；`Y` 的序型是 `ω`，用
  `y ↦ 最小的 n 使 y_n = y` 把 `Y` 严格递增地映进 `ℕ`，值域是 `ℕ` 的无穷子集，它与 `ℕ` 序同构
  （Mathlib 的 `Nat.Subtype.orderIsoOfNat`），这是正文"每个元素前面只有有限多个元素"一句的写法。
  极限序数是 Mathlib 的 `Order.IsSuccLimit`，与第 5 章一样：不等于 `0`、也不是后继序数。
-/

namespace AC.Ch19

universe u

open Ordinal Order Set

/-! ## 定义 19.1、19.2 -/

/-- 定义 19.1：`α` 有序型为 `β` 的共尾子集：有 `X ⊆ α`，它是共尾子集（Mathlib 的 `IsCofinal`：对每个
`γ < α` 都有 `ξ ∈ X` 使 `γ ≤ ξ`），并且有从 `β` 到 `X` 的序同构。 -/
def HasCofinalOfType (α β : Ordinal.{u}) : Prop :=
  ∃ X : Set (Set.Iio α), IsCofinal X ∧ Nonempty (Set.Iio β ≃o X)

/-- 定义 19.1：`cf(α) = β`，即 `β` 是 `α` 的共尾子集的序型中最小的一个。 -/
def IsCof (α β : Ordinal.{u}) : Prop := IsLeast {β | HasCofinalOfType α β} β

/-- 定义 19.2：`κ` 是正则基数，即 `cf(κ) = κ`。 -/
def IsRegular (κ : Ordinal.{u}) : Prop := IsCof κ κ

/-- 定义 19.2：`κ` 是奇异基数，即 `cf(κ) < κ`。 -/
def IsSingular (κ : Ordinal.{u}) : Prop := ∃ β < κ, IsCof κ β

/-- 定义 19.1 之后：`α` 本身是 `α` 的共尾子集，序型是 `α`。 -/
theorem hasCofinalOfType_self (α : Ordinal.{u}) : HasCofinalOfType α α :=
  ⟨univ, fun γ => ⟨γ, trivial, le_rfl⟩, ⟨(OrderIso.Set.univ (α := Set.Iio α)).symm⟩⟩

/-- 定义 19.1：`cf(α)` 存在：序型组成的非空集合有最小元，这是序数的良序。 -/
theorem exists_isCof (α : Ordinal.{u}) : ∃ β, IsCof α β := by
  obtain ⟨β, hβ, hmin⟩ := wellFounded_lt.has_min {β | HasCofinalOfType α β}
    ⟨α, hasCofinalOfType_self α⟩
  exact ⟨β, hβ, fun γ hγ => not_lt.1 (hmin γ hγ)⟩

/-- 定义 19.2：`cf(κ) < κ`，当且仅当 `κ` 有序型小于 `κ` 的共尾子集。 -/
theorem isSingular_iff (κ : Ordinal.{u}) : IsSingular κ ↔ ∃ β < κ, HasCofinalOfType κ β := by
  constructor
  · rintro ⟨β, hβ, hc⟩
    exact ⟨β, hβ, hc.1⟩
  · rintro ⟨β, hβ, hc⟩
    obtain ⟨γ, hγ⟩ := exists_isCof κ
    exact ⟨γ, (hγ.2 hc).trans_lt hβ, hγ⟩

/-- 定义 19.2：`κ` 是正则基数，当且仅当它不是奇异基数。 -/
theorem isRegular_iff_not_isSingular (κ : Ordinal.{u}) : IsRegular κ ↔ ¬ IsSingular κ := by
  rw [isSingular_iff]
  constructor
  · rintro hr ⟨β, hβ, hc⟩
    exact absurd (hr.2 hc) (not_le.2 hβ)
  · intro h
    refine ⟨hasCofinalOfType_self κ, fun β hβ => not_lt.1 fun hlt => h ⟨β, hlt, hβ⟩⟩

/-- 定义 19.2：正则基数不是奇异基数。 -/
theorem not_isSingular_of_isRegular {κ : Ordinal.{u}} (h : IsRegular κ) : ¬ IsSingular κ :=
  (isRegular_iff_not_isSingular κ).1 h

/-! ## `ω` 与 `ℕ` -/

/-- 引理 19.1 的证明所用：`n ↦ n` 是从 `ℕ` 到 `ω` 的序同构。 -/
noncomputable def natIsoOmega : ℕ ≃o Set.Iio (ω : Ordinal.{u}) :=
  StrictMono.orderIsoOfSurjective (fun n : ℕ => (⟨n, natCast_lt_omega0 n⟩ : Set.Iio (ω : Ordinal.{u})))
    (fun _ _ h => Subtype.mk_lt_mk.2 (Nat.cast_lt.2 h))
    (fun ⟨_, ho⟩ => by
      obtain ⟨n, rfl⟩ := lt_omega0.1 ho
      exact ⟨n, rfl⟩)

/-- 引理 19.1 的证明所用：自然数 `n` 作为集合是有限集。 -/
theorem finite_Iio_natCast (n : ℕ) : Finite (Set.Iio (n : Ordinal.{u})) := by
  refine Finite.of_surjective (fun k : Fin n => (⟨(k : ℕ), Set.mem_Iio.2 (Nat.cast_lt.2 k.2)⟩ : Set.Iio (n : Ordinal.{u})))
    fun ⟨o, ho⟩ => ?_
  obtain ⟨m, rfl⟩ := lt_omega0.1 (ho.trans (natCast_lt_omega0 n))
  exact ⟨⟨m, Nat.cast_lt.1 (Set.mem_Iio.1 ho)⟩, rfl⟩

/-! ## 引理 19.1 -/

/-- 定义 19.1 之后：极限序数的共尾子集都是无穷集。空集不是共尾子集，因为 `0 < α`；非空有限子集有最大元 `m`，
而 `m + 1 < α` 不被其中任何元素超过。 -/
theorem not_finite_of_isCofinal {α : Ordinal.{u}} (hα : IsSuccLimit α) {Y : Set (Set.Iio α)}
    (hY : IsCofinal Y) : ¬ Y.Finite := by
  intro hfin
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨ξ, hξ, -⟩ := hY ⟨0, hα.bot_lt⟩
    exact hξ
  · obtain ⟨m, hm, hmax⟩ := Set.exists_max_image Y id hfin hne
    obtain ⟨ξ, hξ, hle⟩ := hY ⟨m.1 + 1, hα.add_one_lt m.2⟩
    have h1 : m.1 + 1 ≤ ξ.1 := hle
    have h2 : ξ.1 ≤ m.1 := hmax ξ hξ
    exact absurd (h1.trans h2) (not_le.2 (lt_add_one m.1))

/-- 引理 19.1 的证明：`y_n = max{e(0), …, e(n)}`。 -/
noncomputable def runMax {α : Ordinal.{u}} (e : ℕ → Set.Iio α) : ℕ → Set.Iio α
  | 0 => e 0
  | n + 1 => max (runMax e n) (e (n + 1))

/-- 引理 19.1 的证明：`y_n` 随 `n` 不减。 -/
theorem runMax_mono {α : Ordinal.{u}} (e : ℕ → Set.Iio α) : Monotone (runMax e) :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

/-- 引理 19.1 的证明：`e(n) ≤ y_n`。 -/
theorem le_runMax {α : Ordinal.{u}} (e : ℕ → Set.Iio α) (n : ℕ) : e n ≤ runMax e n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

/-- 引理 19.1：设 `α` 是极限序数，`X` 是 `α` 的可数的共尾子集。则 `cf(α) = ω`。 -/
theorem isCof_omega0_of_countable {α : Ordinal.{u}} (hα : IsSuccLimit α) {X : Set (Set.Iio α)}
    (hX : IsCofinal X) (hc : Sec05.IsCountable X) : IsCof α ω := by
  classical
  refine ⟨?_, fun β ⟨Y, hY, ⟨e⟩⟩ => not_lt.1 fun hβ => ?_⟩
  · -- `X` 非空；取从 `ω` 映满 `X` 的函数 `s`（存在量词消去）。
    obtain ⟨x₀, hx₀, -⟩ := hX ⟨0, hα.bot_lt⟩
    obtain ⟨s, hs⟩ : ∃ s : ℕ → X, Function.Surjective s := by
      rcases (Sec05.embedding_iff_surjective X).1 ((Sec05.isCountable_iff_embedding X).1 hc) with
        hE | h
      · exact (hE.false ⟨x₀, hx₀⟩).elim
      · exact h
    let y := runMax fun n => (s n).1
    -- `Y = {y_n}` 是共尾子集：`γ ≤ e(k) ≤ y_k`。
    have hYc : IsCofinal (range y) := by
      intro γ
      obtain ⟨ξ, hξ, hle⟩ := hX γ
      obtain ⟨k, hk⟩ := hs ⟨ξ, hξ⟩
      refine ⟨y k, ⟨k, rfl⟩, hle.trans ?_⟩
      have := le_runMax (fun n => (s n).1) k
      rwa [hk] at this
    -- 把 `Y` 的元素送到使 `y_n` 等于它的最小的 `n`；`y_n` 不减，所以这是严格递增的。
    let g : range y → ℕ := fun z => Nat.find z.2
    have hg : StrictMono g := by
      intro z z' hzz'
      by_contra h
      have hle := runMax_mono (fun n => (s n).1) (not_lt.1 h)
      have hz : y (g z) = z := Nat.find_spec z.2
      have hz' : y (g z') = z' := Nat.find_spec z'.2
      have : (z' : Set.Iio α) ≤ z := by
        calc (z' : Set.Iio α) = y (g z') := hz'.symm
          _ ≤ y (g z) := hle
          _ = z := hz
      exact absurd hzz' (not_lt.2 this)
    -- `Y` 是无穷集，所以 `g` 的值域是 `ℕ` 的无穷子集，它与 `ℕ` 序同构。
    have hYinf : Infinite (range y) :=
      Set.infinite_coe_iff.2 (not_finite_of_isCofinal hα hYc)
    have : Infinite (range g) := (Set.infinite_range_of_injective hg.injective).to_subtype
    exact ⟨range y, hYc, ⟨natIsoOmega.symm.trans
      ((Nat.Subtype.orderIsoOfNat (range g)).trans (hg.orderIso g).symm)⟩⟩
  · -- `cf(α) ≥ ω`：序型为自然数 `n` 的共尾子集是有限集。
    obtain ⟨n, rfl⟩ := lt_omega0.1 hβ
    have : Finite (Set.Iio (n : Ordinal.{u})) := finite_Iio_natCast n
    have : Finite Y := Finite.of_equiv _ e.toEquiv
    exact not_finite_of_isCofinal hα hY (Set.toFinite Y)

/-- 引理 19.1（特别地）：每个可数的极限序数的共尾度都是 `ω`。 -/
theorem isCof_omega0_of_countable_limit {α : Ordinal.{u}} (hα : IsSuccLimit α)
    (hc : Sec05.IsCountable (Set.Iio α)) : IsCof α ω :=
  isCof_omega0_of_countable hα (X := univ) (fun γ => ⟨γ, trivial, le_rfl⟩)
    (Sec05.isCountable_of_embedding ⟨Function.Embedding.subtype _⟩ hc)

end AC.Ch19
