import AC.Ch16.Definable
import AC.Ch15.Ordinals
import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# 可构造宇宙的各层（定义 16.2、16.3，定理 16.1，例 16.2，引理 16.3）

与 `AC.Ch16.Definable` 一样建立在 Mathlib 的 `ZFSet` 上。序数是 Mathlib 的 `Ordinal.{u}`。

* 定义 16.2：`L α` 是 `L_α`，按推论 5.1 的三种情形用 Mathlib 的超限递归 `Ordinal.limitRecOn` 定义：
  `L_0 = ∅`，`L_{α+1} = Def(L_α)`，极限序数处取前面各层的并（`ZFSet.iUnion`）。`L_eqs` 写出这三个等式。
  可构造宇宙 `𝐋` 是 `Constructible`，`ZFSet` 的子集，即类。
* 定义 16.3：`VEqL`，每个集合都可构造。它是关于 `ZFSet` 这一个模型的命题，不是集合论语言的句子。
* 定义 16.1 的检验 `sep_isOrdinal_mem_Def`：传递集中的序数组成的集合由 `AC.Ch15.ordinalB` 定义。
* 定理 16.1：四条都照正文证明。第 3 条中"`x` 是序数"用命题 15.1 第 2 条的有界公式 `AC.Ch15.ordinalB`，
  它在传递集中的真假与在 `ZFSet` 中相同，由定理 15.2 的 `AC.Ch15.bounded_absolute_set` 得到。
* 例 16.2 的后一半：`L_{ω+1}` 可数，所以不等于 `V_{ω+1}`（`L_omega_add_one`）。
* 引理 16.3：`card_L`，`L_α` 与 `α` 等势写成两者的基数相等（`ZFSet.card` 和 `Ordinal.card`）。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

open FFL FFL.FirstOrder Order Cardinal

namespace AC.Ch16

universe u

/-- 定义 16.2：可构造宇宙的第 `α` 层 `L_α`：`L_0 = ∅`，`L_{α+1} = Def(L_α)`，极限序数 `λ` 处
`L_λ = ⋃_{β<λ} L_β`。 -/
noncomputable def L (α : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn (motive := fun _ => ZFSet.{u}) α ∅ (fun _ x => Def x)
    (fun o _ f => ZFSet.iUnion fun β : Set.Iio o => f β.1 β.2)

/-- 定义 16.2：`L_0 = ∅`。 -/
theorem L_zero : L 0 = (∅ : ZFSet.{u}) := by
  rw [L, Ordinal.limitRecOn_zero]

/-- 定义 16.2：`L_{α+1} = Def(L_α)`。 -/
theorem L_add_one (α : Ordinal.{u}) : L (α + 1) = Def (L α) := by
  rw [L, Ordinal.limitRecOn_add_one]
  rfl

/-- 定义 16.2：极限序数 `λ` 处 `L_λ = ⋃_{β<λ} L_β`。 -/
theorem L_limit {l : Ordinal.{u}} (hl : IsSuccLimit l) :
    L l = ZFSet.iUnion fun β : Set.Iio l => L β.1 := by
  rw [L, Ordinal.limitRecOn_limit _ _ _ _ hl]
  rfl

/-- 定义 16.2：`L_α` 满足正文的三个等式。 -/
theorem L_eqs : L 0 = (∅ : ZFSet.{u}) ∧ (∀ α : Ordinal.{u}, L (α + 1) = Def (L α)) ∧
    ∀ l : Ordinal.{u}, IsSuccLimit l → L l = ZFSet.iUnion fun β : Set.Iio l => L β.1 :=
  ⟨L_zero, L_add_one, fun _ hl => L_limit hl⟩

/-- 定义 16.2：极限序数 `λ` 处，`x ∈ L_λ` 当且仅当有 `β < λ` 使 `x ∈ L_β`。 -/
theorem mem_L_limit {l : Ordinal.{u}} (hl : IsSuccLimit l) {x : ZFSet.{u}} :
    x ∈ L l ↔ ∃ β < l, x ∈ L β := by
  rw [L_limit hl, ZFSet.mem_iUnion]
  exact ⟨fun ⟨β, h⟩ => ⟨β.1, β.2, h⟩, fun ⟨β, hβ, h⟩ => ⟨⟨β, hβ⟩, h⟩⟩

/-- 定义 16.2：可构造宇宙 `𝐋`，全体可构造集组成的类：`x` 可构造，当且仅当有序数 `α` 使 `x ∈ L_α`。 -/
def Constructible : Set ZFSet.{u} := {x | ∃ α : Ordinal.{u}, x ∈ L α}

/-- 定义 16.3：可构造性公理 `𝐕 = 𝐋`，每个集合都可构造。这是关于 `ZFSet` 的命题。 -/
def VEqL : Prop := ∀ x : ZFSet.{u}, x ∈ Constructible

/-- 定义 16.2 所用：`∅ ∈ L_1`，所以可构造宇宙非空，这是 Foundation 谈论结构 `(𝐋, ∈)` 的前提。 -/
theorem empty_mem_L_one : (∅ : ZFSet.{u}) ∈ L 1 := by
  rw [← zero_add (1 : Ordinal.{u}), L_add_one]
  exact empty_mem_Def _

/-- 定义 16.2 所用：可构造宇宙非空。 -/
instance nonempty_constructible : Nonempty (Constructible.{u}) := ⟨⟨∅, 1, empty_mem_L_one⟩⟩

/-! ### 定理 16.1 -/

/-- 定理 16.1 第 1 条的归纳：`L_β` 是传递集，`α < β` 时 `L_α ⊆ L_β`。 -/
private theorem L_trans_mono_aux (β : Ordinal.{u}) :
    (L β).IsTransitive ∧ ∀ α < β, L α ⊆ L β := by
  induction β using Ordinal.limitRecOn with
  | zero =>
    rw [L_zero]
    exact ⟨ZFSet.isTransitive_empty, fun α h => absurd h (not_lt_of_ge (zero_le (a := α)))⟩
  | add_one β ih =>
    obtain ⟨htr, hmono⟩ := ih
    -- `L_β` 的元素 `x` 由公式 `v ∈ w` 取参数 `x` 定义，所以 `L_β ⊆ Def(L_β) = L_{β+1}`。
    have hsub : L β ⊆ L (β + 1) := fun x hx => by
      rw [L_add_one]
      exact mem_Def_of_mem htr hx
    refine ⟨fun x hx => ?_, fun α hα => ?_⟩
    · -- `x ∈ Def(L_β)` 推出 `x ⊆ L_β ⊆ L_{β+1}`。
      rw [L_add_one] at hx
      exact fun y hy => hsub ((mem_Def.1 hx).1 hy)
    · rcases (Order.lt_add_one_iff.1 hα).lt_or_eq with h | rfl
      · exact (hmono α h).trans hsub
      · exact hsub
  | limit l hl ih =>
    refine ⟨fun x hx y hy => ?_, fun α hα x hx => (mem_L_limit hl).2 ⟨α, hα, hx⟩⟩
    obtain ⟨β, hβ, hxβ⟩ := (mem_L_limit hl).1 hx
    exact (mem_L_limit hl).2 ⟨β, hβ, (ih β hβ).1 x hxβ hy⟩

/-- 定理 16.1 第 1 条：每个 `L_α` 是传递集；`α ≤ β` 推出 `L_α ⊆ L_β`。 -/
theorem L_transitive_mono :
    (∀ α : Ordinal.{u}, (L α).IsTransitive) ∧ ∀ α β : Ordinal.{u}, α ≤ β → L α ⊆ L β := by
  refine ⟨fun α => (L_trans_mono_aux α).1, fun α β h => ?_⟩
  rcases h.lt_or_eq with h | rfl
  · exact (L_trans_mono_aux β).2 α h
  · exact fun _ hx => hx

/-- 定理 16.1 第 2 条：`L_α ⊆ V_α`。`V_α` 是 Mathlib 的累积层级 `ZFSet.vonNeumann α`（第 5 章）。 -/
theorem L_subset_vonNeumann (α : Ordinal.{u}) : L α ⊆ ZFSet.vonNeumann α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [L_zero]; exact fun _ h => absurd h (ZFSet.notMem_empty _)
  | add_one β ih =>
    -- `Def(L_β) ⊆ 𝒫(L_β) ⊆ 𝒫(V_β) = V_{β+1}`。
    intro x hx
    rw [L_add_one] at hx
    rw [ZFSet.vonNeumann_add_one, ZFSet.mem_powerset]
    exact fun y hy => ih ((mem_Def.1 hx).1 hy)
  | limit l hl ih =>
    intro x hx
    obtain ⟨β, hβ, hxβ⟩ := (mem_L_limit hl).1 hx
    exact ZFSet.vonNeumann_subset_of_le hβ.le (ih β hβ hxβ)

/-- 定理 16.1 第 3 条所用：在 `ZFSet` 中，命题 15.1 第 2 条的有界公式 `ordinalB`（传递集，任意两个元素
可比较）说的就是 Mathlib 的 `ZFSet.IsOrdinal`。 -/
theorem eval_ordinalB (x : ZFSet.{u}) :
    Semiformula.Evalb (M := ZFSet.{u}) ![x] AC.Ch15.ordinalB ↔ x.IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_trichotomous]
  simp only [AC.Ch15.ordinalB]
  simp
  refine and_congr ?_ ⟨fun h => ⟨fun a b hab hba => ?_⟩, fun h u hu v hv => ?_⟩
  · rw [ZFSet.isTransitive_iff_mem_trans]
    exact ⟨fun h a b hab hb => h b hb a hab, fun h y hy z hz => h hz hy⟩
  · rcases h a.1 a.2 b.1 b.2 with h' | h' | h'
    · exact absurd h' hab
    · exact Subtype.ext h'
    · exact absurd h' hba
  · have := trichotomous_of (Subrel (fun x1 x2 : ZFSet.{u} => x1 ∈ x2) fun z => z ∈ x) ⟨u, hu⟩ ⟨v, hv⟩
    simpa [Subtype.ext_iff] using this

/-- 定理 16.1 第 3 条所用：`A` 是传递集，`b ∈ A`。则 `ordinalB` 在 `(A, ∈)` 中对 `b` 成立，当且仅当
`b` 是序数（定理 15.2 的 `AC.Ch15.bounded_absolute_set`）。 -/
theorem eval_ordinalB_of_transitive {A : ZFSet.{u}} (hA : A.IsTransitive) (b : (A : Set ZFSet.{u})) :
    (A : Set ZFSet.{u}) ⊧/![b] AC.Ch15.ordinalB ↔ (b : ZFSet.{u}).IsOrdinal := by
  have h := AC.Ch15.bounded_absolute_set (V := ZFSet.{u}) A (fun c hc a ha => hA c hc ha)
    AC.Ch15.bounded_ordinal_nat_omega.1 ![b] Empty.elim
  rw [← eval_ordinalB]
  refine h.trans ?_
  have he : (Subtype.val ∘ (Empty.elim : Empty → {x : ZFSet.{u} | x ∈ A})) = Empty.elim :=
    funext fun e => e.elim
  rw [he]
  simp [Semiformula.Evalb]

/-- 定义 16.1 的检验：传递集 `A` 中的序数组成的集合属于 `Def(A)`，由命题 15.1 第 2 条的有界公式
`ordinalB` 定义，不带参数。 -/
theorem sep_isOrdinal_mem_Def {A : ZFSet.{u}} (hA : A.IsTransitive) :
    A.sep ZFSet.IsOrdinal ∈ Def A := by
  refine mem_Def.2 ⟨fun x hx => (ZFSet.mem_sep.1 hx).1, 0, AC.Ch15.ordinalB, ![], fun b => ?_⟩
  rw [eval_ordinalB_of_transitive hA, ZFSet.mem_sep]
  exact ⟨fun h => h.2, fun h => ⟨b.2, h⟩⟩

/-- 定理 16.1 第 3 条的归纳：`L_α` 中的序数恰好是 `α` 的元素，即小于 `α` 的序数。 -/
private theorem L_ord_aux (α : Ordinal.{u}) :
    ∀ x : ZFSet.{u}, x ∈ L α ∧ x.IsOrdinal ↔ x ∈ α.toZFSet := by
  induction α using Ordinal.limitRecOn with
  | zero => simp [L_zero, Ordinal.toZFSet_zero]
  | add_one α ih =>
    have htr : (L α).IsTransitive := L_transitive_mono.1 α
    -- `α = {x ∈ L_α : (L_α, ∈) ⊨ ordinalB[x]}`，所以 `α ∈ Def(L_α) = L_{α+1}`。
    have hα : α.toZFSet ∈ L (α + 1) := by
      rw [L_add_one]
      refine mem_Def.2 ⟨fun x hx => ((ih x).2 hx).1, 0, AC.Ch15.ordinalB, ![], fun b => ?_⟩
      rw [eval_ordinalB_of_transitive htr, ← ih]
      exact ⟨fun h => h.2, fun h => ⟨b.2, h⟩⟩
    intro x
    rw [Ordinal.toZFSet_add_one, ZFSet.mem_insert_iff]
    constructor
    · rintro ⟨hx, hxo⟩
      -- `x ⊆ L_α` 的元素都是序数，由归纳假设 `x ⊆ α`；两个序数之间 `x ⊆ α` 推出 `x = α` 或 `x ∈ α`。
      rw [L_add_one] at hx
      have hsub : x ⊆ α.toZFSet := fun y hy =>
        (ih y).1 ⟨(mem_Def.1 hx).1 hy, hxo.mem hy⟩
      exact (ZFSet.IsOrdinal.subset_iff_eq_or_mem hxo (ZFSet.isOrdinal_toZFSet α)).1 hsub
    · rintro (rfl | hx)
      · exact ⟨hα, ZFSet.isOrdinal_toZFSet α⟩
      · obtain ⟨h1, h2⟩ := (ih x).2 hx
        exact ⟨(L_transitive_mono.2 α (α + 1) (le_self_add)) h1, h2⟩
  | limit l hl ih =>
    intro x
    rw [mem_L_limit hl]
    constructor
    · rintro ⟨⟨β, hβ, hx⟩, hxo⟩
      exact Ordinal.toZFSet_subset_toZFSet_iff.2 hβ.le ((ih β hβ x).1 ⟨hx, hxo⟩)
    · intro hx
      obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
      -- `γ < λ` 推出 `γ + 1 < λ`，而 `γ ∈ γ + 1`。
      have hγ1 : γ + 1 < l := hl.add_one_lt hγ
      obtain ⟨h1, h2⟩ := (ih (γ + 1) hγ1 γ.toZFSet).2
        (Ordinal.toZFSet_mem_toZFSet_iff.2 (Order.lt_add_one_iff.2 le_rfl))
      exact ⟨⟨γ + 1, hγ1, h1⟩, h2⟩

/-- 定理 16.1 第 3 条：`L_α` 中的序数恰好是小于 `α` 的序数，即 `L_α ∩ Ord = α`；特别地，`α ∈ L_{α+1}`。
序数 `α` 作为集合是 Mathlib 的 `α.toZFSet`。 -/
theorem L_inter_ord (α : Ordinal.{u}) :
    (L α).sep ZFSet.IsOrdinal = α.toZFSet ∧ α.toZFSet ∈ L (α + 1) := by
  refine ⟨ZFSet.ext fun x => ?_, ?_⟩
  · rw [ZFSet.mem_sep]
    exact L_ord_aux α x
  · exact ((L_ord_aux (α + 1) α.toZFSet).2
      (Ordinal.toZFSet_mem_toZFSet_iff.2 (Order.lt_add_one_iff.2 le_rfl))).1

/-- 定理 16.1 第 4 条：可构造集的元素都是可构造集，每个序数都是可构造集。 -/
theorem constructible_transitive_ordinals :
    (∀ x ∈ Constructible.{u}, ∀ y ∈ x, y ∈ Constructible.{u}) ∧
      ∀ o : Ordinal.{u}, o.toZFSet ∈ Constructible.{u} :=
  ⟨fun _ ⟨α, hx⟩ _ hy => ⟨α, L_transitive_mono.1 α _ hx hy⟩,
    fun o => ⟨o + 1, (L_inter_ord o).2⟩⟩

/-! ### 例 16.2 -/

/-- 例 16.2：`L_{ω+1}` 可数，`V_{ω+1}` 不可数，所以 `L_{ω+1} ≠ V_{ω+1}`。由 `|Def(A)| ≤ max(ℵ₀, |A|)`
（`card_Def_le`）、定理 16.1 第 2 条和 `|V_ω| = ℵ₀` 得到。 -/
theorem L_omega_add_one :
    (L (Ordinal.omega0.{u} + 1)).card ≤ ℵ₀ ∧ L (Ordinal.omega0.{u} + 1) ≠ ZFSet.vonNeumann (Ordinal.omega0 + 1) := by
  have hω : (L Ordinal.omega0.{u}).card ≤ ℵ₀ := by
    calc (L Ordinal.omega0.{u}).card ≤ (ZFSet.vonNeumann Ordinal.omega0.{u}).card :=
          ZFSet.card_mono (L_subset_vonNeumann _)
      _ = ℵ₀ := by rw [ZFSet.card_vonNeumann, preBeth_omega]
  have h1 : (L (Ordinal.omega0.{u} + 1)).card ≤ ℵ₀ := by
    rw [L_add_one]
    exact (card_Def_le _).trans (max_le le_rfl hω)
  refine ⟨h1, fun h => ?_⟩
  have h2 : (ZFSet.vonNeumann (Ordinal.omega0.{u} + 1)).card = 2 ^ ℵ₀ := by
    rw [ZFSet.card_vonNeumann, preBeth_add_one, preBeth_omega]
  rw [h, h2] at h1
  exact absurd h1 (not_le.2 (cantor ℵ₀))

/-! ### 引理 16.3 -/

/-- 引理 16.3 所用：集合 `x` 的元素组成的类型的基数是 `ZFSet.card x`（提升到上一层）。 -/
theorem mk_coe_set (x : ZFSet.{u}) : #(x : Set ZFSet.{u}) = lift.{u + 1} x.card :=
  ZFSet.cardinalMk_coe_sort

/-- 引理 16.3 的归纳：`|L_α| ≤ max(ℵ₀, |α|)`。后继一步用 `|Def(A)| ≤ max(ℵ₀, |A|)`，极限一步数并集。 -/
private theorem card_L_le_aux (α : Ordinal.{u}) : (L α).card ≤ max ℵ₀ α.card := by
  induction α using Ordinal.limitRecOn with
  | zero => simp [L_zero]
  | add_one α ih =>
    rw [L_add_one]
    refine (card_Def_le _).trans ((max_le (le_max_left _ _) ih).trans (max_le_max le_rfl ?_))
    exact Ordinal.card_le_card (le_self_add)
  | limit l hl ih =>
    have hcoe : (L l : Set ZFSet.{u}) = ⋃ β : Set.Iio l, (L β.1 : Set ZFSet.{u}) := by
      rw [L_limit hl, ZFSet.coe_iUnion]
    have h1 : #(L l : Set ZFSet.{u}) ≤
        #(Set.Iio l) * ⨆ β : Set.Iio l, #(L β.1 : Set ZFSet.{u}) := by
      rw [hcoe]; exact mk_iUnion_le _
    have h2 : (⨆ β : Set.Iio l, #(L β.1 : Set ZFSet.{u})) ≤ lift.{u + 1} (max ℵ₀ l.card) := by
      refine ciSup_le' fun β => ?_
      rw [mk_coe_set, lift_le]
      exact (ih β.1 β.2).trans (max_le_max le_rfl (Ordinal.card_le_card β.2.le))
    have h3 : #(Set.Iio l) = lift.{u + 1} l.card := Cardinal.mk_Iio_ordinal l
    rw [← lift_le.{u + 1}, ← mk_coe_set]
    refine h1.trans ?_
    rw [h3]
    calc lift.{u + 1} l.card * ⨆ β : Set.Iio l, #(L β.1 : Set ZFSet.{u})
        ≤ lift.{u + 1} (max ℵ₀ l.card) * lift.{u + 1} (max ℵ₀ l.card) := by
          gcongr
          exact lift_le.2 (le_max_right _ _)
      _ = lift.{u + 1} (max ℵ₀ l.card) := by
          rw [← lift_mul, mul_eq_self (le_max_left _ _)]

/-- 引理 16.3：对每个无穷序数 `α`，`L_α ≈ α`，写成基数相等：`ZFSet.card (L_α) = |α|`。 -/
theorem card_L {α : Ordinal.{u}} (hα : Ordinal.omega0 ≤ α) : (L α).card = α.card := by
  have hω : ℵ₀ ≤ α.card := by
    simpa using Ordinal.card_le_card hα
  refine le_antisymm ((card_L_le_aux α).trans (max_le hω le_rfl)) ?_
  -- 由定理 16.1 第 3 条，`α ⊆ L_α`。
  rw [← Ordinal.card_toZFSet]
  apply ZFSet.card_mono
  rw [← (L_inter_ord α).1]
  exact fun x hx => (ZFSet.mem_sep.1 hx).1

end AC.Ch16
