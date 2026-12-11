import Mathlib.SetTheory.ZFC.VonNeumann
import Foundation.FirstOrder.SetTheory.Recursion
import AC.Defs
import AC.Ch23.Measurable
import AC.Ch24.LargeCardinals
import AC.Ch37.Generic
import AC.Ch37.LR

/-!
# 第 37 章 集合论多宇宙观与实在论

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 定理 37.1：`supertransitive_stage`（第 1 条）和 `choice_of_supertransitive`（第 2 条）。与第 5 章、
  第 23 章一样，陈述建立在 Mathlib 的 `ZFSet` 上，说的是 Lean 中造出的这一个集合论模型：`M` 是
  `ZFSet` 的元素，`(M, ∈)` 是 `M` 的元素组成的 `(M : Set ZFSet)`，满足 ZF 用 Foundation 写成
  `⊧* 𝗭𝗙`。第 1 条的证明照正文，在 `M` 内部用 Foundation 的超限递归 `transfiniteRec` 定义累积层级
  `innerStage`，证明它与 `ZFSet` 的累积层级一致，再由 `M` 中的替换公理说明 `M` 的每个元素的秩
  属于 `M`。
* `AC.Ch37.Generic`：定义 37.1（`InGenericMultiverse`），命题 37.1 和定理 37.3 的陈述（只有陈述），
  建立在第 18 章的力迫法上；由定理 18.3 推出命题 37.1（证明）。
* `AC.Ch37.LR`：`M` 中的 Woodin 基数 `IsWoodinIn`，`M` 的 `L(ℝ)`（`LROf`），定理 37.2 的陈述
  `LRForcingInvariance`（只有陈述）。本文件的 `nonempty_LROf` 说明其中方括号的条件总成立。
* 定理 37.2 之后的说明：`omegaWoodinsBelowMeasurable_of_unbounded`，以第 23 章只有陈述的
  定理 23.8 第 1 条为假设。
* 定理 37.3 证明思路中的一步：`exists_mem_of_iUnion_eq_univ`。
* `Exercises`：习题 37.8 的解答。
-/

namespace AC.Ch37

universe u

open FFL FFL.FirstOrder

/-! ### ZF 的模型中的几个构造 -/

section General

open FFL.FirstOrder.SetTheory FFL.FirstOrder.SetTheory.Replacement

/-- 定理 37.1 第 2 条的证明所用：Foundation 的选择公理 `𝗔𝗖` 在结构 `V` 中成立，就是说 `V` 中
元素是两两不相交的非空集合的每个集合 `𝓧` 都有截面 `C`。 -/
private lemma models_ac_of {V : Type*} [SetStructure V] [Nonempty V]
    (h : ∀ 𝓧 : V, (∀ X ∈ 𝓧, IsNonempty X) →
      (∀ X ∈ 𝓧, ∀ Y ∈ 𝓧, (∃ x ∈ X, x ∈ Y) → X = Y) → ∃ C : V, ∀ X ∈ 𝓧, ∃! x, x ∈ C ∧ x ∈ X) :
    V↓[ℒₛₑₜ] ⊧* 𝗔𝗖 := ⟨by
  intro φ hφ
  rcases hφ
  simpa [models_iff, Axiom.choice] using h⟩

/-- 定理 37.1 第 1 条的证明所用：在 ZF 的模型中，由替换公理得到的集合 `{(β, F β) : β ∈ α}` 的值域
恰由 `F β`（`β ∈ α`）组成。 -/
private lemma mem_range_repl {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {F : V → V} (hdef : ℒₛₑₜ-function₁ (fun β => ⟨β, F β⟩ₖ)) (α Y : V) :
    Y ∈ range (repl (fun β => ⟨β, F β⟩ₖ) hdef α) ↔ ∃ β ∈ α, Y = F β := by
  simp only [mem_range_iff, repl_spec, kpair_iff]
  constructor
  · rintro ⟨x, β, hβ, rfl, rfl⟩
    exact ⟨x, hβ, rfl⟩
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨β, β, hβ, rfl, rfl⟩

/-- 定理 37.1 第 1 条的证明所用：递归的一步 `g ↦ 𝒫(⋃ ran g)`。 -/
private noncomputable def stageStep {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (g : V) : V :=
  ℘ (⋃ˢ (range g))

/-- 定理 37.1 第 1 条的证明所用：`stageStep` 在 ZF 的模型中可以定义。 -/
private lemma stageStep_definable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    ℒₛₑₜ-function₁[V] stageStep := by
  show ℒₛₑₜ-function₁[V] (fun g => ℘ (⋃ˢ (range g)))
  definability

/-- 定理 37.1 第 1 条的证明所用：关系"`z` 是使 `y ∈ F z` 的最小序数"在 ZF 的模型中可以定义。 -/
private lemma leastStage_definable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {F : V → V} (hF : ℒₛₑₜ-function₁[V] F) :
    ℒₛₑₜ-relation[V] (fun y z => IsOrdinal z ∧ y ∈ F z ∧ ∀ z' ∈ z, y ∉ F z') := by
  definability

end General

/-! ### 传递集 `M` 与 `ZFSet` -/

section Transitive

open FFL.FirstOrder.SetTheory

variable {M : ZFSet.{u}}

/-- 定理 37.1 第 1 条的证明所用：传递集 `M` 的元素的元素属于 `M`。 -/
private lemma mem_of_mem_val (hM : M.IsTransitive) (v : (M : Set ZFSet.{u})) {z : ZFSet.{u}}
    (hz : z ∈ (v : ZFSet.{u})) : z ∈ M :=
  hM.mem_trans hz v.2

/-- 定理 37.1 第 1 条的证明所用：对传递集 `M`，`M` 认为传递的集合就是传递集。 -/
private lemma isTransitive_val_iff (hM : M.IsTransitive) (w : (M : Set ZFSet.{u})) :
    IsTransitive w ↔ (w : ZFSet.{u}).IsTransitive := by
  rw [isTransitive_def, ZFSet.isTransitive_iff_mem_trans]
  constructor
  · intro h a b hab hbw
    have hbM : b ∈ M := hM.mem_trans hbw w.2
    have haM : a ∈ M := hM.mem_trans hab hbM
    exact h ⟨b, hbM⟩ hbw ⟨a, haM⟩ hab
  · intro h y hy z hz
    exact h hz hy

/-- 定理 37.1 第 2 条的证明：`𝓧 ∈ M` 的元素是两两不相交的非空集合。由选择公理从每个元素中取一个
元素，取出的元素组成的集合 `C` 的元素属于 `𝓧` 的元素，所以 `C` 的秩不超过 `𝓧` 的秩，小于 `κ`；
由 `M = V_κ`（第 1 条），`C ∈ M`。`C` 是 `𝓧` 的截面。 -/
private lemma transversal_mem (hM : M.IsTransitive) {κ : _root_.Ordinal.{u}}
    (hMκ : ∀ z : ZFSet.{u}, z ∈ M ↔ ZFSet.rank z < κ) (hAC : AxiomOfChoice.{u + 1})
    (𝓧 : (M : Set ZFSet.{u})) (hne : ∀ X ∈ 𝓧, IsNonempty X)
    (hdisj : ∀ X ∈ 𝓧, ∀ Y ∈ 𝓧, (∃ x ∈ X, x ∈ Y) → X = Y) :
    ∃ C : (M : Set ZFSet.{u}), ∀ X ∈ 𝓧, ∃! x, x ∈ C ∧ x ∈ X := by
  -- 由选择公理，从 `𝓧` 的每个元素 `X` 中取一个元素 `f X`。
  obtain ⟨f, hf⟩ := hAC (I := {X : ZFSet.{u} // X ∈ (𝓧 : ZFSet.{u})}) (α := ZFSet.{u})
    (fun X => {x | x ∈ X.1}) (fun X => by
      have hXM : X.1 ∈ M := hM.mem_trans X.2 𝓧.2
      obtain ⟨⟨x, _⟩, hx⟩ := (hne ⟨X.1, hXM⟩ X.2).nonempty
      exact ⟨x, hx⟩)
  -- 取出的元素组成的集合 `C₀` 的秩不超过 `𝓧` 的秩，所以 `C₀ ∈ V_κ = M`。
  let C₀ : ZFSet.{u} := ZFSet.range f
  have hC₀ : C₀ ∈ M := by
    refine (hMκ _).2 (lt_of_le_of_lt (ZFSet.rank_le_iff.2 fun c hc => ?_) ((hMκ _).1 𝓧.2))
    obtain ⟨X, rfl⟩ := ZFSet.mem_range.1 hc
    exact (ZFSet.rank_lt_of_mem (hf X)).trans (ZFSet.rank_lt_of_mem X.2)
  refine ⟨⟨C₀, hC₀⟩, fun X hX => ?_⟩
  have hXM : X.1 ∈ M := X.2
  refine ⟨⟨f ⟨X.1, hX⟩, hM.mem_trans (hf ⟨X.1, hX⟩) hXM⟩,
    ⟨ZFSet.mem_range.2 ⟨_, rfl⟩, hf ⟨X.1, hX⟩⟩, ?_⟩
  rintro ⟨y, hyM⟩ ⟨hyC, hyX⟩
  obtain ⟨Y, hY⟩ := ZFSet.mem_range.1 hyC
  -- `f Y` 既属于 `Y` 又属于 `X`，由两两不相交，`Y = X`。
  have hYM : Y.1 ∈ M := hM.mem_trans Y.2 𝓧.2
  have hYX : (⟨Y.1, hYM⟩ : (M : Set ZFSet.{u})) = X :=
    hdisj ⟨Y.1, hYM⟩ Y.2 X hX
      ⟨⟨y, hyM⟩, (show y ∈ Y.1 by have h := hf Y; rw [hY] at h; exact h),
        (show y ∈ X.1 from hyX)⟩
  have h1 : Y.1 = X.1 := congrArg Subtype.val hYX
  have hY' : Y = ⟨X.1, hX⟩ := Subtype.ext h1
  subst hY'
  exact Subtype.ext hY.symm

end Transitive

/-! ### 定理 37.1 第 1 条的证明：`M` 内部的运算和累积层级 -/

section Hierarchy

open FFL.FirstOrder.SetTheory FFL.FirstOrder.SetTheory.Replacement

variable {M : ZFSet.{u}} [Nonempty (M : Set ZFSet.{u})] [(M : Set ZFSet.{u})↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- 定理 37.1 第 1 条的证明所用：`M` 是传递集时，`M` 中的并集 `⋃ˢ 𝓧` 就是 `ZFSet` 中的并集。 -/
private lemma val_sUnion (hM : M.IsTransitive) (𝓧 : (M : Set ZFSet.{u})) :
    ((⋃ˢ 𝓧 : (M : Set ZFSet.{u})) : ZFSet.{u}) = ZFSet.sUnion (𝓧 : ZFSet.{u}) := by
  ext z
  rw [ZFSet.mem_sUnion]
  constructor
  · intro hz
    have hzM : z ∈ M := hM.mem_trans hz (⋃ˢ 𝓧).2
    obtain ⟨Y, hY, hzY⟩ := mem_sUnion_iff.1 (show (⟨z, hzM⟩ : (M : Set ZFSet.{u})) ∈ ⋃ˢ 𝓧 from hz)
    exact ⟨Y.1, hY, hzY⟩
  · rintro ⟨Y, hY, hzY⟩
    have hYM : Y ∈ M := hM.mem_trans hY 𝓧.2
    have hzM : z ∈ M := hM.mem_trans hzY hYM
    exact mem_sUnion_iff.2 ⟨(⟨Y, hYM⟩ : (M : Set ZFSet.{u})), hY,
      (show (⟨z, hzM⟩ : (M : Set ZFSet.{u})) ∈ (⟨Y, hYM⟩ : (M : Set ZFSet.{u})) from hzY)⟩

/-- 定理 37.1 第 1 条的证明所用：`M` 中的空集就是空集，所以 `∅ ∈ M`。 -/
private lemma empty_mem_of_zf (hM : M.IsTransitive) : (∅ : ZFSet.{u}) ∈ M := by
  have h : ((∅ : (M : Set ZFSet.{u})) : ZFSet.{u}) = ∅ := by
    ext z
    simp only [ZFSet.notMem_empty, iff_false]
    intro hz
    have hzM : z ∈ M := hM.mem_trans hz (∅ : (M : Set ZFSet.{u})).2
    exact not_mem_empty (show (⟨z, hzM⟩ : (M : Set ZFSet.{u})) ∈ (∅ : (M : Set ZFSet.{u})) from hz)
  rw [← h]
  exact (∅ : (M : Set ZFSet.{u})).2

/-- 定理 37.1 第 1 条的证明所用：`M` 的每个元素的每个子集都属于 `M` 时，`M` 中的幂集就是真正的幂集。 -/
private lemma val_power (hM : M.IsTransitive)
    (hsub : ∀ x ∈ M, ∀ y : ZFSet.{u}, (∀ z ∈ y, z ∈ x) → y ∈ M) (x : (M : Set ZFSet.{u})) :
    ((℘ x : (M : Set ZFSet.{u})) : ZFSet.{u}) = ZFSet.powerset (x : ZFSet.{u}) := by
  ext z
  rw [ZFSet.mem_powerset, ZFSet.subset_def]
  constructor
  · intro hz t ht
    have hzM : z ∈ M := hM.mem_trans hz (℘ x).2
    have htM : t ∈ M := hM.mem_trans ht hzM
    have h := mem_power_iff.1 (show (⟨z, hzM⟩ : (M : Set ZFSet.{u})) ∈ ℘ x from hz)
    exact h ⟨t, htM⟩ ht
  · intro hz
    have hzM : z ∈ M := hsub _ x.2 z fun t ht => hz ht
    exact mem_power_iff.2 (show (⟨z, hzM⟩ : (M : Set ZFSet.{u})) ⊆ x from fun w hw => hz hw)

/-- 定理 37.1 第 1 条的证明所用：`M` 认为是序数的集合就是 von Neumann 序数。 -/
private lemma isOrdinal_val_iff (hM : M.IsTransitive) (v : (M : Set ZFSet.{u})) :
    IsOrdinal v ↔ (v : ZFSet.{u}).IsOrdinal := by
  constructor
  · intro hv
    refine ZFSet.isOrdinal_iff_forall_mem_isTransitive.2
      ⟨(isTransitive_val_iff hM v).1 hv.toIsTransitive, fun y hy => ?_⟩
    have hyM : y ∈ M := hM.mem_trans hy v.2
    have : IsOrdinal (⟨y, hyM⟩ : (M : Set ZFSet.{u})) := IsOrdinal.of_mem (α := v) hy
    exact (isTransitive_val_iff hM ⟨y, hyM⟩).1 this.toIsTransitive
  · intro hv
    rw [isOrdinal_iff, isTransitive_val_iff hM]
    refine ⟨hv.isTransitive, fun y hy z hz => ?_⟩
    rcases ZFSet.IsOrdinal.mem_trichotomous (hv.mem hy) (hv.mem hz) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr h)

/-- 定理 37.1 第 1 条的证明所用：`M` 中序数 `o` 的后继 `o + 1 ⊆ 𝒫(o)`，`𝒫(o) ∈ M`，所以 `o + 1 ∈ M`。 -/
private lemma succ_toZFSet_mem (hM : M.IsTransitive)
    (hsub : ∀ x ∈ M, ∀ y : ZFSet.{u}, (∀ z ∈ y, z ∈ x) → y ∈ M) (o : _root_.Ordinal.{u})
    (ho : o.toZFSet ∈ M) : (o + 1).toZFSet ∈ M := by
  have hp := (℘ (⟨o.toZFSet, ho⟩ : (M : Set ZFSet.{u}))).2
  rw [val_power hM hsub] at hp
  refine hsub _ hp _ fun z hz => ?_
  rw [_root_.Ordinal.toZFSet_add_one, ZFSet.mem_insert_iff] at hz
  rw [ZFSet.mem_powerset, ZFSet.subset_def]
  rcases hz with rfl | hz
  · exact fun _ h => h
  · exact fun _ h => (ZFSet.isOrdinal_toZFSet o).mem_trans h hz

/-- 定理 37.1 第 1 条的证明所用：`M` 内部沿序数递归定义的累积层级，`innerStage α = 𝒫(⋃_{β<α} innerStage β)`，
即正文的 `W_{α+1}`。 -/
private noncomputable def innerStage : ↥(M : Set ZFSet.{u}) → ↥(M : Set ZFSet.{u}) :=
  transfiniteRec stageStep stageStep_definable

/-- 定理 37.1 第 1 条的证明：按递归的定义，`z ∈ innerStage α` 当且仅当 `z` 的每个元素都属于某个
`innerStage β`（`β ∈ α`）。这里用到 `M` 中的幂集和并集就是真正的幂集和并集。 -/
private lemma mem_val_innerStage (hM : M.IsTransitive)
    (hsub : ∀ x ∈ M, ∀ y : ZFSet.{u}, (∀ z ∈ y, z ∈ x) → y ∈ M) (α : (M : Set ZFSet.{u}))
    (hα : IsOrdinal α) (z : ZFSet.{u}) :
    z ∈ (innerStage α : ZFSet.{u}) ↔
      ∀ t ∈ z, ∃ β : (M : Set ZFSet.{u}), β ∈ α ∧ t ∈ (innerStage β : ZFSet.{u}) := by
  have key := transfiniteRec_spec stageStep stageStep_definable (IsOrdinal.toOrdinal α)
  simp only [IsOrdinal.toOrdinal_val] at key
  unfold innerStage
  rw [key, stageStep, val_power hM hsub, ZFSet.mem_powerset, ZFSet.subset_def, val_sUnion hM]
  refine forall₂_congr fun t _ => ?_
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨Y, hY, htY⟩
    obtain ⟨β, hβ, hβY⟩ := (mem_range_repl _ _ _).1
      (show (⟨Y, mem_of_mem_val hM _ hY⟩ : (M : Set ZFSet.{u})) ∈ _ from hY)
    refine ⟨β, hβ, ?_⟩
    rw [← hβY]
    exact htY
  · rintro ⟨β, hβ, htβ⟩
    exact ⟨_, (mem_range_repl _ _ _).2 ⟨β, hβ, rfl⟩, htβ⟩

/-- 定理 37.1 第 1 条的证明：对 `M` 中的每个序数 `o`，`M` 内部的 `innerStage o` 就是 `V_{o+1}`，
对 `o` 归纳。 -/
private lemma innerStage_toZFSet (hM : M.IsTransitive)
    (hsub : ∀ x ∈ M, ∀ y : ZFSet.{u}, (∀ z ∈ y, z ∈ x) → y ∈ M) (o : _root_.Ordinal.{u}) :
    ∀ h : o.toZFSet ∈ M, (innerStage (⟨o.toZFSet, h⟩ : (M : Set ZFSet.{u})) : ZFSet.{u}) =
      ZFSet.vonNeumann (o + 1) := by
  induction o using WellFoundedLT.induction with
  | _ o ih =>
  intro h
  have hα : IsOrdinal (⟨o.toZFSet, h⟩ : (M : Set ZFSet.{u})) :=
    (isOrdinal_val_iff hM _).2 (ZFSet.isOrdinal_toZFSet o)
  ext z
  rw [mem_val_innerStage hM hsub _ hα, ZFSet.mem_vonNeumann, Order.lt_add_one_iff, ZFSet.rank_le_iff]
  constructor
  · intro hz t ht
    obtain ⟨β, hβ, htβ⟩ := hz t ht
    obtain ⟨a, ha, haβ⟩ := _root_.Ordinal.mem_toZFSet_iff.1 (show β.1 ∈ o.toZFSet from hβ)
    have hβ' : β = ⟨a.toZFSet, haβ ▸ β.2⟩ := Subtype.ext haβ.symm
    rw [hβ', ih a ha, ZFSet.mem_vonNeumann, Order.lt_add_one_iff] at htβ
    exact lt_of_le_of_lt htβ ha
  · intro hz t ht
    have hrt := hz ht
    have haM : (ZFSet.rank t).toZFSet ∈ M :=
      hM.mem_trans (_root_.Ordinal.toZFSet_mem_toZFSet_iff.2 hrt) h
    refine ⟨⟨(ZFSet.rank t).toZFSet, haM⟩, _root_.Ordinal.toZFSet_mem_toZFSet_iff.2 hrt, ?_⟩
    rw [ih _ hrt haM, ZFSet.mem_vonNeumann]
    exact Order.lt_add_one_iff.2 le_rfl

/-- 定理 37.1 第 1 条的证明：对 `M` 中的 `y` 和 `z`，`z` 是使 `y ∈ innerStage z` 的最小序数，当且仅当
`z` 是 `y` 的秩对应的 von Neumann 序数。 -/
private lemma leastStage_iff (hM : M.IsTransitive)
    (hsub : ∀ x ∈ M, ∀ y : ZFSet.{u}, (∀ z ∈ y, z ∈ x) → y ∈ M) (y z : (M : Set ZFSet.{u})) :
    (IsOrdinal z ∧ y ∈ innerStage z ∧ ∀ z' ∈ z, y ∉ innerStage z') ↔
      (z : ZFSet.{u}) = (ZFSet.rank (y : ZFSet.{u})).toZFSet := by
  -- 对 `M` 中的序数 `w`，`innerStage w` 就是 `V_{rank w + 1}`。
  have hstage : ∀ w : (M : Set ZFSet.{u}), (w : ZFSet.{u}).IsOrdinal →
      (innerStage w : ZFSet.{u}) = ZFSet.vonNeumann (ZFSet.rank (w : ZFSet.{u}) + 1) := by
    intro w hw
    have e := hw.toZFSet_rank_eq
    have hwM : (ZFSet.rank (w : ZFSet.{u})).toZFSet ∈ M := by rw [e]; exact w.2
    have hw' : w = ⟨(ZFSet.rank (w : ZFSet.{u})).toZFSet, hwM⟩ := Subtype.ext e.symm
    rw [← innerStage_toZFSet hM hsub _ hwM, ← hw']
  constructor
  · rintro ⟨hz, hyz, hmin⟩
    have hzo := (isOrdinal_val_iff hM z).1 hz
    have h1 : (y : ZFSet.{u}) ∈ (innerStage z : ZFSet.{u}) := hyz
    rw [hstage z hzo, ZFSet.mem_vonNeumann, Order.lt_add_one_iff] at h1
    have hr : ZFSet.rank (z : ZFSet.{u}) = ZFSet.rank (y : ZFSet.{u}) := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) h1
      -- 否则 `rank y` 对应的序数属于 `z`，而 `y` 属于它的 `innerStage`。
      have hmem : (ZFSet.rank (y : ZFSet.{u})).toZFSet ∈ (z : ZFSet.{u}) := by
        rw [← hzo.toZFSet_rank_eq]
        exact _root_.Ordinal.toZFSet_mem_toZFSet_iff.2 hlt
      have hM' : (ZFSet.rank (y : ZFSet.{u})).toZFSet ∈ M := hM.mem_trans hmem z.2
      refine hmin ⟨_, hM'⟩ hmem ?_
      show (y : ZFSet.{u}) ∈ (innerStage (⟨_, hM'⟩ : (M : Set ZFSet.{u})) : ZFSet.{u})
      rw [innerStage_toZFSet hM hsub _ hM', ZFSet.mem_vonNeumann]
      exact Order.lt_add_one_iff.2 le_rfl
    calc (z : ZFSet.{u}) = (ZFSet.rank (z : ZFSet.{u})).toZFSet := hzo.toZFSet_rank_eq.symm
      _ = _ := by rw [hr]
  · intro hz
    have hzo : (z : ZFSet.{u}).IsOrdinal := by
      rw [hz]
      exact ZFSet.isOrdinal_toZFSet _
    have hr : ZFSet.rank (z : ZFSet.{u}) = ZFSet.rank (y : ZFSet.{u}) := by
      rw [hz, _root_.Ordinal.rank_toZFSet]
    refine ⟨(isOrdinal_val_iff hM z).2 hzo, ?_, fun z' hz' hyz' => ?_⟩
    · show (y : ZFSet.{u}) ∈ (innerStage z : ZFSet.{u})
      rw [hstage z hzo, hr, ZFSet.mem_vonNeumann]
      exact Order.lt_add_one_iff.2 le_rfl
    · have hz'1 : (z' : ZFSet.{u}) ∈ (z : ZFSet.{u}) := hz'
      rw [hz] at hz'1
      obtain ⟨a, ha, haz⟩ := _root_.Ordinal.mem_toZFSet_iff.1 hz'1
      have hz'o : (z' : ZFSet.{u}).IsOrdinal := by
        rw [← haz]
        exact ZFSet.isOrdinal_toZFSet a
      have h2 : (y : ZFSet.{u}) ∈ (innerStage z' : ZFSet.{u}) := hyz'
      rw [hstage z' hz'o, ← haz, _root_.Ordinal.rank_toZFSet, ZFSet.mem_vonNeumann,
        Order.lt_add_one_iff] at h2
      exact absurd ha (not_lt.2 h2)

/-- 定理 37.1 第 1 条的证明：`M` 的每个元素的秩对应的序数属于 `M`。对属于关系归纳，用 `M` 中的
替换公理把 `x` 的元素换成它们的秩，再取并集 `U`；`x` 的秩不超过 `U + 1`。 -/
private lemma rank_toZFSet_mem (hM : M.IsTransitive)
    (hsub : ∀ x ∈ M, ∀ y : ZFSet.{u}, (∀ z ∈ y, z ∈ x) → y ∈ M) (x : ZFSet.{u}) :
    x ∈ M → (ZFSet.rank x).toZFSet ∈ M := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
  intro hx
  have hdef : ℒₛₑₜ-relation[(M : Set ZFSet.{u})] (fun y z => IsOrdinal z ∧ y ∈ innerStage z ∧
      ∀ z' ∈ z, y ∉ innerStage z') :=
    leastStage_definable (transfiniteRec_definable stageStep_definable)
  have hex : ∀ y ∈ (⟨x, hx⟩ : (M : Set ZFSet.{u})), ∃! z, IsOrdinal z ∧ y ∈ innerStage z ∧
      ∀ z' ∈ z, y ∉ innerStage z' := by
    intro y hy
    have hyx : (y : ZFSet.{u}) ∈ x := hy
    have hr := ih _ hyx y.2
    exact ⟨⟨_, hr⟩, (leastStage_iff hM hsub y _).2 rfl,
      fun z hz => Subtype.ext ((leastStage_iff hM hsub y z).1 hz)⟩
  -- 由替换公理，`Y` 由 `x` 的元素的秩对应的序数组成。
  obtain ⟨Y, hY⟩ := replacement_rel_exists_of_mem_existsUnique _ _ hex hdef
  have hYord : ∀ α ∈ Y, IsOrdinal α := fun α hα => by
    obtain ⟨y, -, h⟩ := (hY α).1 hα
    exact h.1
  have hUo : ((⋃ˢ Y : (M : Set ZFSet.{u})) : ZFSet.{u}).IsOrdinal :=
    (isOrdinal_val_iff hM _).1 (IsOrdinal.sUnion hYord)
  -- 每个 `y ∈ x` 的秩不超过 `U = ⋃ Y` 的秩。
  have hle : ∀ y ∈ x, ZFSet.rank y ≤ ZFSet.rank ((⋃ˢ Y : (M : Set ZFSet.{u})) : ZFSet.{u}) := by
    intro y hy
    have hyM : y ∈ M := hM.mem_trans hy hx
    have hz : (⟨(ZFSet.rank y).toZFSet, ih y hy hyM⟩ : (M : Set ZFSet.{u})) ∈ Y :=
      (hY _).2 ⟨⟨y, hyM⟩, hy, (leastStage_iff hM hsub _ _).2 rfl⟩
    refine _root_.Ordinal.toZFSet_subset_toZFSet_iff.1 (ZFSet.subset_def.2 fun t ht => ?_)
    rw [hUo.toZFSet_rank_eq, val_sUnion hM, ZFSet.mem_sUnion]
    exact ⟨_, hz, ht⟩
  -- `rank x ≤ rank U + 1`，而 `rank U + 1` 对应的序数属于 `M`。
  have hUM : (ZFSet.rank ((⋃ˢ Y : (M : Set ZFSet.{u})) : ZFSet.{u})).toZFSet ∈ M := by
    rw [hUo.toZFSet_rank_eq]
    exact (⋃ˢ Y).2
  refine hsub _ (succ_toZFSet_mem hM hsub _ hUM) _ fun t ht => ?_
  obtain ⟨a, ha, rfl⟩ := _root_.Ordinal.mem_toZFSet_iff.1 ht
  refine _root_.Ordinal.toZFSet_mem_toZFSet_iff.2 (lt_of_lt_of_le ha ?_)
  rw [ZFSet.rank_le_iff]
  intro y hy
  exact Order.lt_add_one_iff.2 (hle y hy)

end Hierarchy

open FFL.FirstOrder.SetTheory in
/-- 定理 37.2 所用：`M` 是 ZFC 的可数传递模型时，`M` 和 `M[G]` 的 `L(ℝ)` 都含空集，所以
`LRForcingInvariance` 中方括号的条件总成立。 -/
theorem nonempty_LROf {M : ZFSet.{0}} (hM : Ch15.IsCountableTransitiveModel 𝗭𝗙𝗖 M)
    (ℙ : Ch18.ForcingPoset.{0}) (G : ZFSet.{0}) :
    Nonempty (LROf M : Set ZFSet.{0}) ∧ Nonempty (LROf (ℙ.ext M G) : Set ZFSet.{0}) := by
  obtain ⟨x, hx⟩ := hM.1.2.1
  have : Nonempty (M : Set ZFSet.{0}) := ⟨⟨x, hx⟩⟩
  have : (M : Set ZFSet.{0})↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := models_of_subtheory (U := 𝗭𝗙𝗖) hM.1.2.2
  have h0 : (∅ : ZFSet.{0}) ∈ M := empty_mem_of_zf hM.1.1
  exact ⟨⟨⟨∅, empty_mem_LROf h0⟩⟩, ⟨⟨∅, empty_mem_LROf (empty_mem_ext ℙ h0)⟩⟩⟩

/-! ### 定理 37.1 -/

/-- 定理 37.1 第 1 条：设 `M` 是传递集，`(M, ∈)` 满足 ZF（Foundation 的 `𝗭𝗙`），`M` 的每个元素的
每个子集都属于 `M`。则有序数 `κ`，`M` 中的序数恰好是小于 `κ` 的序数，`κ` 是极限序数，并且
`M = V_κ`。 -/
theorem supertransitive_stage {M : ZFSet.{u}} (hM : M.IsTransitive)
    [Nonempty (M : Set ZFSet.{u})] (hZF : (M : Set ZFSet.{u})↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (hsub : ∀ x ∈ M, ∀ y : ZFSet.{u}, y ⊆ x → y ∈ M) :
    ∃ κ : Ordinal.{u}, (∀ o : Ordinal.{u}, o.toZFSet ∈ M ↔ o < κ) ∧ Order.IsSuccLimit κ ∧
      M = ZFSet.vonNeumann κ := by
  have := hZF
  have hsub' : ∀ x ∈ M, ∀ y : ZFSet.{u}, (∀ z ∈ y, z ∈ x) → y ∈ M :=
    fun x hx y hy => hsub x hx y fun z hz => hy z hz
  -- `M` 中的序数组成的集合 `K` 是由序数组成的传递集，所以是序数；`κ` 是它对应的 Mathlib 的序数。
  let K : ZFSet.{u} := ZFSet.sep ZFSet.IsOrdinal M
  have hK : K.IsOrdinal := by
    refine ZFSet.isOrdinal_iff_forall_mem_isOrdinal.2
      ⟨ZFSet.isTransitive_iff_mem_trans.2 fun hab hbK => ?_, fun y hy => (ZFSet.mem_sep.1 hy).2⟩
    obtain ⟨hbM, hb⟩ := ZFSet.mem_sep.1 hbK
    exact ZFSet.mem_sep.2 ⟨hM.mem_trans hab hbM, hb.mem hab⟩
  have hκ : ∀ o : Ordinal.{u}, o.toZFSet ∈ M ↔ o < ZFSet.rank K := by
    intro o
    rw [← Ordinal.toZFSet_mem_toZFSet_iff, hK.toZFSet_rank_eq, ZFSet.mem_sep]
    exact (and_iff_left (ZFSet.isOrdinal_toZFSet o)).symm
  refine ⟨ZFSet.rank K, hκ, ?_, ?_⟩
  · -- `∅ ∈ M`，`M` 中的序数的后继也属于 `M`，所以 `κ` 是非零的极限序数。
    rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
    refine ⟨((hκ 0).1 (by rw [Ordinal.toZFSet_zero]; exact empty_mem_of_zf hM)).ne', fun a ha => ?_⟩
    rw [Order.succ_eq_add_one, ← hκ]
    exact succ_toZFSet_mem hM hsub' a ((hκ a).2 ha)
  · -- `x ∈ M` 推出 `x` 的秩属于 `M`；反过来，秩 `α < κ` 时 `x ∈ V_{α+1} = innerStage α ∈ M`。
    ext x
    rw [ZFSet.mem_vonNeumann, ← hκ]
    refine ⟨rank_toZFSet_mem hM hsub' x, fun hx => ?_⟩
    have hmem : x ∈ (innerStage (⟨_, hx⟩ : (M : Set ZFSet.{u})) : ZFSet.{u}) := by
      rw [innerStage_toZFSet hM hsub' _ hx, ZFSet.mem_vonNeumann]
      exact Order.lt_add_one_iff.2 le_rfl
    exact hM.mem_trans hmem (innerStage _).2

/-- 定理 37.1 第 2 条：设 `M` 是传递集，`(M, ∈)` 满足 ZF（Foundation 的 `𝗭𝗙`），`M` 的每个元素的
每个子集都属于 `M`。如果选择公理成立，那么 `(M, ∈)` 满足选择公理（Foundation 的 `𝗔𝗖`）。 -/
theorem choice_of_supertransitive {M : ZFSet.{u}} (hM : M.IsTransitive)
    [Nonempty (M : Set ZFSet.{u})] (hZF : (M : Set ZFSet.{u})↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (hsub : ∀ x ∈ M, ∀ y : ZFSet.{u}, y ⊆ x → y ∈ M) :
    AxiomOfChoice.{u + 1} → (M : Set ZFSet.{u})↓[ℒₛₑₜ] ⊧* 𝗔𝗖 := by
  intro hAC
  -- 由第 1 条，`M = V_κ`。
  obtain ⟨κ, -, -, hMκ⟩ := supertransitive_stage hM hZF hsub
  have hiff : ∀ z : ZFSet.{u}, z ∈ M ↔ ZFSet.rank z < κ := fun z => by
    rw [hMκ, ZFSet.mem_vonNeumann]
  exact models_ac_of fun 𝓧 hne hdisj => transversal_mem hM hiff hAC 𝓧 hne hdisj

/-! ### 定理 37.2 之后的说明 -/

/-- 定理 37.2 之后的说明：设对每个序数 `α` 都有比它大的 Woodin 基数，并且定理 23.8 第 1 条成立
（`WoodinMeasurablesBelow`，第 23 章只有陈述，这里是假设）。则定理 24.9 的假设成立：有 `ω` 个
Woodin 基数，并且有一个可测基数大于它们全体。 -/
theorem omegaWoodinsBelowMeasurable_of_unbounded (h238 : AC.Ch23.WoodinMeasurablesBelow.{0})
    (hW : ∀ α : Ordinal.{0}, ∃ δ : Cardinal.{0}, AC.Ch23.IsWoodin δ ∧ α < δ.ord) :
    AC.Ch24.OmegaWoodinsBelowMeasurable := by
  choose W hW1 hW2 using hW
  -- 依次取 Woodin 基数 `δ 0 < δ 1 < ⋯`：`δ (n + 1)` 是大于 `δ n` 的那一个。
  let δ : ℕ → Cardinal.{0} := fun n => Nat.rec (W 0) (fun _ d => W d.ord) n
  have hδW : ∀ n, AC.Ch23.IsWoodin (δ n) := by
    intro n
    cases n <;> exact hW1 _
  have hmono : StrictMono δ := strictMono_nat_of_lt_succ fun n =>
    Cardinal.ord_lt_ord.1 (hW2 (δ n).ord)
  -- 在它们的上确界 `s` 之上再取一个 Woodin 基数，由定理 23.8，两者之间有可测基数 `κ`。
  let s : Ordinal.{0} := ⨆ n, (δ n).ord
  obtain ⟨κ, hκ, hsκ, -⟩ := h238 (W s) (hW1 s) s (hW2 s)
  refine ⟨δ, hmono, hδW, κ, hκ, fun n => ?_⟩
  exact Cardinal.ord_lt_ord.1 (lt_of_le_of_lt (Ordinal.le_iSup (fun n => (δ n).ord) n) hsκ)

/-! ### 定理 37.3 证明思路中的普通数学 -/

/-- 定理 37.3 证明思路中的一步：设 `𝓤` 是 `X` 上 κ 完备的超滤子，`A i`（`i ∈ ι`）是少于 `κ` 个
集合，它们的并是 `X`。则有一个 `A i` 属于 `𝓤`。 -/
theorem exists_mem_of_iUnion_eq_univ {X : Type u} {κ : Cardinal.{u}} {𝓤 : Ultrafilter X}
    (hc : AC.Ch23.IsComplete κ 𝓤) {ι : Type u} (hι : Cardinal.mk ι < κ) (A : ι → Set X)
    (hA : ⋃ i, A i = Set.univ) : ∃ i, A i ∈ 𝓤 := by
  by_contra h
  push Not at h
  -- 否则每个 `A i` 的补集属于 `𝓤`，少于 `κ` 个补集的交也属于 `𝓤`，而这个交是空集。
  have := AC.Ch23.isComplete_iff_cardinalInterFilter.1 hc
  have hcompl : (⋂ i, (A i)ᶜ) ∈ 𝓤 :=
    (Filter.cardinal_iInter_mem hι).2 fun i => Ultrafilter.compl_mem_iff_notMem.2 (h i)
  rw [← Set.compl_iUnion, hA, Set.compl_univ] at hcompl
  exact Ultrafilter.empty_notMem hcompl

namespace Exercises

/-- 习题 37.8 第 1 问：设 `𝓤` 是 `X` 上 κ 完备的超滤子，`Y` 少于 `κ` 个元素。则每个函数 `f : X → Y`
在 `𝓤` 的某个成员上取常值：有 `y` 使 `f⁻¹[{y}]` 属于 `𝓤`。 -/
theorem exists_preimage_singleton_mem {X Y : Type u} {κ : Cardinal.{u}} {𝓤 : Ultrafilter X}
    (hc : AC.Ch23.IsComplete κ 𝓤) (hY : Cardinal.mk Y < κ) (f : X → Y) :
    ∃ y, f ⁻¹' {y} ∈ 𝓤 :=
  exists_mem_of_iUnion_eq_univ hc hY (fun y => f ⁻¹' {y}) (by
    ext x
    simp)

/-- 习题 37.8 第 2 问：非主超滤子 `𝓤` 不含单元素集，所以恒等函数不在 `𝓤` 的任何成员上取常值。 -/
theorem not_exists_preimage_singleton_mem_id {X : Type u} {𝓤 : Ultrafilter X}
    (hnp : ¬ AC.Ch12.IsPrincipal 𝓤) : ¬ ∃ x : X, (id : X → X) ⁻¹' {x} ∈ 𝓤 := by
  rintro ⟨x, hx⟩
  exact hnp ((AC.Ch23.isPrincipal_iff_singleton_mem 𝓤).2 ⟨x, by simpa using hx⟩)

end Exercises

end AC.Ch37
