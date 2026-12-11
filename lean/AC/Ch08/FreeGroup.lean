import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.Tactic.Group
import Mathlib.Order.RelIso.Basic
import AC.Sec05
import AC.Sec06.Algebra
import AC.Ch07.Principles

/-!
# 自由群的子群（定理 8.8、命题 8.9、命题 8.10）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

集合 `X` 上的自由群 `F_X` 是第 0.6 节的约化字的群 `AC.Sec06.ReducedWord X`。群 `G` 是自由群
（`IsFree G`），是说它同构于某个 `ReducedWord X`；`X` 与 `G` 在同一层，这不损失什么，因为基
单射进 `G`。

* 定理 8.8 引用 Mathlib 的 `subgroupIsFreeOfIsFree`，它的证明用到选择公理，与正文所说的一样。
* 命题 8.9 也由它得到，没有用到 `X` 的良序；按良序逐层取生成树的证明没有形式化。
  "特别地"一句按正文由可数推出可良序化。
* 命题 8.10 按正文的证明（Kleppmann 2015）。结论是第 7 章的 n 元集的选择公理 `AC.Ch07.ChoiceN`
  在 `n = 2` 时的情形。二元集的族是 `S : I → Set α`，每个 `S i` 与 `Fin 2` 等势；
  `F_X` 的字母是 `Σ i, S i` 的元素，即 `S i` 的元素带上它的指标，代替正文的 `y × {y}`。
  `c(y)` 先对有序对 `(a, b)` 算出（`pairPick`），再证明它与次序无关（`pairPick_swap`），
  最后由"对 `S i` 中任意两个不同元素算出的都是 `x`"这一性质确定。
-/

namespace AC.Ch08

universe u

open Sec06 FreeGroup

/-- 第 0.6 节的约化字的群 `ReducedWord X` 与 Mathlib 的自由群 `FreeGroup X` 同构（定理 8.8 的证明所用）。 -/
noncomputable def reducedWordMulEquiv (X : Type u) : ReducedWord X ≃* FreeGroup X :=
  { reducedWordEquiv X with
    map_mul' := fun _ _ => (reducedWordEquiv X).apply_symm_apply _ }

/-- 8.3 节：群 `G` 是自由群，即 `G` 同构于某个集合 `X` 上的约化字的群 `F_X`。 -/
def IsFree (G : Type u) [Group G] : Prop := ∃ X : Type u, Nonempty (G ≃* ReducedWord X)

/-- 定理 8.8 的命题（Nielsen–Schreier 定理）：自由群的每个子群都是自由群。 -/
def NielsenSchreier : Prop :=
  ∀ (G : Type u) [Group G], IsFree G → ∀ H : Subgroup G, IsFree H

/-- 定理 8.8：Nielsen–Schreier 定理成立。 -/
theorem nielsenSchreier : NielsenSchreier.{u} := by
  intro G _ ⟨X, ⟨e⟩⟩ H
  -- `G` 同构于 Mathlib 的 `FreeGroup X`，所以是 Mathlib 意义下的自由群。
  have : IsFreeGroup G := IsFreeGroup.ofMulEquiv (e.trans (reducedWordMulEquiv X)).symm
  -- Mathlib 的 `subgroupIsFreeOfIsFree`：自由群的子群是自由群。
  have : IsFreeGroup H := subgroupIsFreeOfIsFree H
  exact ⟨IsFreeGroup.Generators H,
    ⟨(IsFreeGroup.toFreeGroup H).trans (reducedWordMulEquiv _).symm⟩⟩

/-- 命题 8.9：`X` 上有良序 `r`，则 `F_X` 的每个子群都是自由群。 -/
theorem subgroup_isFree_of_wellOrder {X : Type u} (r : X → X → Prop) [IsWellOrder X r]
    (H : Subgroup (ReducedWord X)) : IsFree H :=
  nielsenSchreier _ ⟨X, ⟨MulEquiv.refl _⟩⟩ H

/-- 命题 8.9（特别地）：`X` 是有限集或可数集，则 `F_X` 的每个子群都是自由群。 -/
theorem subgroup_isFree_of_isCountable {X : Type u} (hX : Sec05.IsCountable X)
    (H : Subgroup (ReducedWord X)) : IsFree H := by
  -- 从 `X` 到 `ℕ` 的单射把 `ℕ` 的顺序搬到 `X` 上，得到 `X` 的良序。
  obtain ⟨e⟩ := (Sec05.isCountable_iff_embedding X).1 hX
  have : IsWellOrder X (e ⁻¹'o (· < ·)) := (RelEmbedding.preimage e (· < ·)).isWellOrder
  exact subgroup_isFree_of_wellOrder (e ⁻¹'o (· < ·)) H

section PairChoice

open Classical

variable {I α : Type u} (S : I → Set α)

/-- 命题 8.10 的证明中的子群 `K`：由全体 `w x⁻¹`（`w`、`x` 属于同一个 `S i`）生成。
`F_X` 的字母是 `Σ i, S i` 的元素，即 `S i` 的元素带上它的指标，这就是正文的 `y × {y}`。 -/
def pairSubgroup : Subgroup (FreeGroup (Σ i, S i)) :=
  Subgroup.closure {g | ∃ (i : I) (a b : S i), g = of ⟨i, a⟩ * (of ⟨i, b⟩)⁻¹}

/-- 命题 8.10 的证明中的 `σ_i`：字中属于 `S i` 的字母出现的次数减去它们的逆出现的次数，
写成乘法群 `Multiplicative ℤ` 中的元素。 -/
noncomputable def letterCount (i : I) : FreeGroup (Σ i, S i) →* Multiplicative ℤ :=
  FreeGroup.lift fun x => if x.1 = i then Multiplicative.ofAdd 1 else 1

/-- 命题 8.10 的证明：`σ_i` 在 `K` 上恒为零。 -/
theorem pairSubgroup_le_ker (i : I) : pairSubgroup S ≤ (letterCount S i).ker := by
  rw [pairSubgroup, Subgroup.closure_le]
  rintro _ ⟨j, a, b, rfl⟩
  simp [letterCount]

variable {S}

/-- 命题 8.10 的证明：`a b⁻¹ ∈ K` 在基上的约化字。 -/
noncomputable def basisWord {Y : Type u} (φ : pairSubgroup S ≃* FreeGroup Y) (i : I) (a b : S i) :
    List (Y × Bool) :=
  (φ ⟨of ⟨i, a⟩ * (of ⟨i, b⟩)⁻¹, Subgroup.subset_closure ⟨i, a, b, rfl⟩⟩).toWord

/-- 命题 8.10 的证明：`b a⁻¹` 是 `a b⁻¹` 的逆，它在基上的约化字是 `invRev`。 -/
theorem basisWord_swap {Y : Type u} (φ : pairSubgroup S ≃* FreeGroup Y) (i : I) (a b : S i) :
    basisWord φ i b a = invRev (basisWord φ i a b) := by
  have h : (⟨of ⟨i, b⟩ * (of ⟨i, a⟩)⁻¹, Subgroup.subset_closure ⟨i, b, a, rfl⟩⟩ : pairSubgroup S) =
      (⟨of ⟨i, a⟩ * (of ⟨i, b⟩)⁻¹, Subgroup.subset_closure ⟨i, a, b, rfl⟩⟩ : pairSubgroup S)⁻¹ := by
    apply Subtype.ext
    simp [mul_inv_rev]
  change (φ ⟨of ⟨i, b⟩ * (of ⟨i, a⟩)⁻¹, Subgroup.subset_closure ⟨i, b, a, rfl⟩⟩).toWord =
    invRev (φ ⟨of ⟨i, a⟩ * (of ⟨i, b⟩)⁻¹, Subgroup.subset_closure ⟨i, a, b, rfl⟩⟩).toWord
  rw [h, _root_.map_inv, toWord_inv]

/-- 命题 8.10 的证明，偶数的情形：`α = φ₀⁻¹ a`，`φ₀` 是 `a b⁻¹` 在基上的约化字的前一半。 -/
noncomputable def halfElem {Y : Type u} (φ : pairSubgroup S ≃* FreeGroup Y) (i : I) (a b : S i) :
    FreeGroup (Σ i, S i) :=
  ((φ.symm (mk ((basisWord φ i a b).take ((basisWord φ i a b).length / 2))) : pairSubgroup S) :
    FreeGroup (Σ i, S i))⁻¹ * of ⟨i, a⟩

/-- 命题 8.10 的证明：长度为偶数时，`φ₀⁻¹ a = φ₁⁻¹ b`。 -/
theorem halfElem_swap {Y : Type u} (φ : pairSubgroup S ≃* FreeGroup Y) (i : I) (a b : S i)
    (heven : (basisWord φ i a b).length % 2 = 0) : halfElem φ i b a = halfElem φ i a b := by
  set L := basisWord φ i a b with hL
  set m := L.length / 2 with hm
  have hlen : L.length - m = m := by omega
  -- `invRev L` 的前一半是 `L` 的后一半的 `invRev`。
  have htake : (invRev L).take m = invRev (L.drop m) := by
    rw [invRev, List.take_reverse, List.length_map, hlen, ← List.map_drop, invRev]
  -- `φ₀ φ₁⁻¹ = a b⁻¹`。
  have hkey : mk (L.take m) * (mk ((invRev L).take m))⁻¹ =
      φ ⟨of ⟨i, a⟩ * (of ⟨i, b⟩)⁻¹, Subgroup.subset_closure ⟨i, a, b, rfl⟩⟩ := by
    rw [htake, inv_mk, invRev_invRev, mul_mk, List.take_append_drop, hL, basisWord, mk_toWord]
  -- 记 `p = φ₀`、`q = φ₁`（看作 `F` 的元素），则 `p q⁻¹ = a b⁻¹`。
  set p : FreeGroup (Σ i, S i) := (φ.symm (mk (L.take m)) : FreeGroup (Σ i, S i)) with hp
  set q : FreeGroup (Σ i, S i) :=
    (φ.symm (mk ((invRev L).take m)) : FreeGroup (Σ i, S i)) with hq
  have h2 : p * q⁻¹ = of ⟨i, a⟩ * (of ⟨i, b⟩)⁻¹ := by
    rw [hp, hq, ← Subgroup.coe_inv, ← Subgroup.coe_mul, ← _root_.map_inv, ← _root_.map_mul, hkey,
      MulEquiv.symm_apply_apply]
  unfold halfElem
  rw [basisWord_swap, ← hL, invRev_length, ← hm, ← hp, ← hq]
  have h3 : of ⟨i, a⟩ = p * q⁻¹ * of ⟨i, b⟩ := by
    rw [h2]
    group
  rw [h3]
  group

/-- 命题 8.10 的证明：`σ_i(α) = 1`，所以 `α` 的约化字中有属于 `S i` 的字母。 -/
theorem exists_letter_halfElem {Y : Type u} (φ : pairSubgroup S ≃* FreeGroup Y) (i : I)
    (a b : S i) : ∃ x ∈ (halfElem φ i a b).toWord, x.1.1 = i := by
  classical
  by_contra h
  push Not at h
  have h1 : letterCount S i (halfElem φ i a b) = Multiplicative.ofAdd 1 := by
    have hK := pairSubgroup_le_ker S i (φ.symm (mk ((basisWord φ i a b).take
      ((basisWord φ i a b).length / 2)))).2
    rw [MonoidHom.mem_ker] at hK
    rw [halfElem, _root_.map_mul, _root_.map_inv, hK]
    simp [letterCount]
  have h2 : letterCount S i (halfElem φ i a b) = 1 := by
    rw [← mk_toWord (x := halfElem φ i a b), letterCount, lift_mk]
    apply List.prod_eq_one
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    simp [h x hx]
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- 命题 8.10 的证明中的 `c(y)`，由有序对 `(a, b)` 算出：长度为奇数时，`a b⁻¹` 的中间字母属于 `B`
就取 `a`，否则取 `b`；长度为偶数时，取 `α` 的约化字中最先出现的 `S i` 的元素。 -/
noncomputable def pairPick {Y : Type u} (φ : pairSubgroup S ≃* FreeGroup Y) (i : I) (a b : S i) : α :=
  if (basisWord φ i a b).length % 2 = 1 then
    (if ((basisWord φ i a b)[(basisWord φ i a b).length / 2]?).map Prod.snd = some true
      then (a : α) else (b : α))
  else
    (((halfElem φ i a b).toWord.find? (fun x => decide (x.1.1 = i))).map
      (fun x => (x.1.2 : α))).getD a

/-- 命题 8.10 的证明：`c(y) ∈ y`。 -/
theorem pairPick_mem {Y : Type u} (φ : pairSubgroup S ≃* FreeGroup Y) (i : I) (a b : S i) :
    pairPick φ i a b ∈ S i := by
  classical
  unfold pairPick
  split_ifs
  · exact a.2
  · exact b.2
  · cases hx : (halfElem φ i a b).toWord.find? (fun x => decide (x.1.1 = i)) with
    | none => exact a.2
    | some x =>
      have h := List.find?_some hx
      simp only [decide_eq_true_eq] at h
      simp only [Option.map_some, Option.getD_some]
      exact h ▸ x.1.2.2

/-- 命题 8.10 的证明：定义对两个元素是对称的。 -/
theorem pairPick_swap {Y : Type u} (φ : pairSubgroup S ≃* FreeGroup Y) (i : I) (a b : S i) :
    pairPick φ i b a = pairPick φ i a b := by
  classical
  unfold pairPick
  rw [basisWord_swap φ i a b, invRev_length]
  set L := basisWord φ i a b with hL
  by_cases hodd : L.length % 2 = 1
  · rw [ite_eq_left hodd, ite_eq_left hodd]
    have hlt : L.length / 2 < L.length := by omega
    -- `invRev L` 的中间字母是 `L` 的中间字母的逆。
    have hmid : (invRev L)[L.length / 2]? = (L[L.length / 2]?).map (fun g => (g.1, !g.2)) := by
      rw [invRev, List.getElem?_reverse (by simpa using hlt), List.length_map,
        show L.length - 1 - L.length / 2 = L.length / 2 by omega, List.getElem?_map]
    rw [hmid]
    obtain ⟨y, hy⟩ : ∃ y, L[L.length / 2]? = some y := ⟨_, List.getElem?_eq_getElem hlt⟩
    rw [hy]
    obtain ⟨y1, y2⟩ := y
    cases y2 <;> simp
  · rw [ite_eq_right hodd, ite_eq_right hodd]
    rw [halfElem_swap φ i a b (by rw [← hL]; omega)]
    obtain ⟨x, hx, hxi⟩ := exists_letter_halfElem φ i a b
    obtain ⟨z, hz⟩ : ∃ z, (halfElem φ i a b).toWord.find? (fun x => decide (x.1.1 = i)) = some z :=
      Option.ne_none_iff_exists'.1 (by
        rw [Ne, List.find?_eq_none]
        push Not
        exact ⟨x, hx, by simpa using hxi⟩)
    rw [hz]
    rfl

end PairChoice

/-- 命题 8.10：Nielsen–Schreier 定理推出二元集的选择公理。 -/
theorem pairChoice_of_nielsenSchreier : NielsenSchreier.{u} → Ch07.ChoiceN.{u} 2 := by
  intro hNS I α S hS
  -- `F = F_X`，`K` 是上面的子群。由 Nielsen–Schreier 定理，`K` 有一组基 `B`，以下 `B` 固定。
  obtain ⟨Y, ⟨e⟩⟩ := hNS (FreeGroup (Σ i, S i)) ⟨_, ⟨(reducedWordMulEquiv _).symm⟩⟩ (pairSubgroup S)
  let φ : pairSubgroup S ≃* FreeGroup Y := e.trans (reducedWordMulEquiv Y)
  -- `c(i)` 是这样的 `x ∈ S i`：对 `S i` 的任意两个不同元素 `a`、`b`，`pairPick φ i a b = x`。
  have hc : ∀ i, ∃ x, x ∈ S i ∧ ∀ a b : S i, a ≠ b → pairPick φ i a b = x := by
    intro i
    obtain ⟨g⟩ := hS i
    refine ⟨pairPick φ i (g.symm 0) (g.symm 1), pairPick_mem φ i _ _, fun a b hab => ?_⟩
    have hne : g a ≠ g b := g.injective.ne hab
    have h01 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k => by fin_cases k <;> simp
    rcases h01 (g a) with ha | ha <;> rcases h01 (g b) with hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · rw [← g.symm_apply_apply a, ← g.symm_apply_apply b, ha, hb]
    · rw [← g.symm_apply_apply a, ← g.symm_apply_apply b, ha, hb, pairPick_swap]
    · exact absurd (ha.trans hb.symm) hne
  exact ⟨fun i => (hc i).choose, fun i => (hc i).choose_spec.1⟩

end AC.Ch08
