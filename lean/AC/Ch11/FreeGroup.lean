import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.GroupAction.Blocks
import AC.Sec06.Algebra
import AC.Ch01
import AC.Ch07.Principles
import AC.Ch11.Basic

/-!
# 两个生成元的自由群与它的作用（定理 11.1、引理 11.2、定理 11.3）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* `F₂` 是第 0.6 节的约化字的群 `AC.Sec06.ReducedWord (Fin 2)`。字母 `(0, true)`、`(0, false)`、
  `(1, true)`、`(1, false)` 是 `a`、`a⁻¹`、`b`、`b⁻¹`，生成元 `a`、`b` 是 `ReducedWord.of 0`、
  `ReducedWord.of 1`。`W x` 是第一个字母为 `x` 的约化字组成的集合。
* 定理 11.1 按正文证明，对任意集合上的自由群成立。左乘一个字母的结果由 Mathlib 的
  `FreeGroup.toWord_mk_mul_eq` 算出。
* 引理 11.2 按正文证明，`S • M` 是 `{g • m | g ∈ S, m ∈ M}`。
* 定理 11.3：以选择公理为假设，经过第 1 章的定理 1.4（`AC.Ch01.transversal_of_ac`）取出截面。
  由 Hahn–Banach 定理推出它的形式（Pawlikowski）只写出陈述。
-/

namespace AC.Ch11

open Set Pointwise Function Sec06 FreeGroup

universe u

/-- 11.2 节：两个生成元的自由群 `F₂`，即第 0.6 节的约化字的群 `ReducedWord (Fin 2)`。 -/
abbrev F₂ : Type := ReducedWord (Fin 2)

/-- 11.2 节：`W x`，第一个字母是 `x` 的约化字组成的集合；`(i, true)` 是第 `i` 个生成元，
`(i, false)` 是它的逆。 -/
def W {X : Type u} (x : X × Bool) : Set (ReducedWord X) := {w | w.1.head? = some x}

/-- 例 11.3：约化字 `v` 以 `x⁻¹` 开头时，`x v` 是 `v` 去掉开头的 `x⁻¹`。 -/
theorem of_mul_val_of_head {X : Type u} (x : X) (v : ReducedWord X)
    (h : v.1.head? = some (x, false)) : (ReducedWord.of x * v).1 = v.1.tail := by
  classical
  have h' : (ReducedWord.of x * v).1 =
      FreeGroup.toWord (FreeGroup.mk [(x, true)] * FreeGroup.mk v.1) := rfl
  rw [h', toWord_mk_mul_eq, toWord_mk, v.2.reduce_eq, Bool.not_true, ite_eq_left h]

/-- 例 11.3：约化字 `v` 不以 `x⁻¹` 开头时，`x v` 是在 `v` 前面写上 `x`。 -/
theorem of_mul_val_of_not_head {X : Type u} (x : X) (v : ReducedWord X)
    (h : v.1.head? ≠ some (x, false)) : (ReducedWord.of x * v).1 = (x, true) :: v.1 := by
  classical
  have h' : (ReducedWord.of x * v).1 =
      FreeGroup.toWord (FreeGroup.mk [(x, true)] * FreeGroup.mk v.1) := rfl
  rw [h', toWord_mk_mul_eq, toWord_mk, v.2.reduce_eq, Bool.not_true, ite_eq_right h]

/-- 定理 11.1：各个 `W x` 两两不相交，因为一个约化字只有一个第一个字母。 -/
theorem W_pairwise_disjoint {X : Type u} :
    Pairwise (Disjoint on (W : X × Bool → Set (ReducedWord X))) := by
  intro x y hxy
  rw [Function.onFun, Set.disjoint_left]
  intro w hx hy
  exact hxy (Option.some_injective _ ((hx : w.1.head? = some x).symm.trans hy))

/-- 定理 11.1 的证明：`x W(x⁻¹)` 恰是不以 `x` 开头的约化字组成的集合。 -/
theorem of_smul_W (X : Type u) (x : X) :
    ReducedWord.of x • W (x, false) = (W (x, true))ᶜ := by
  ext v
  constructor
  · -- `w = x⁻¹ t` 是约化字，`x w = t` 不以 `x` 开头。
    rintro ⟨w, hw, rfl⟩
    change ¬ (ReducedWord.of x * w).1.head? = some (x, true)
    rw [of_mul_val_of_head x w hw]
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 (hw : w.1.head? = some (x, false))
    intro hcontra
    obtain ⟨t', rfl⟩ := List.head?_eq_some_iff.1 (by rwa [ht] at hcontra)
    have hred := w.2
    rw [ht, isReduced_cons_cons] at hred
    exact Bool.false_ne_true (hred.1 rfl)
  · -- 反过来，`v` 不以 `x` 开头，则 `x⁻¹ v` 是约化字，`v = x (x⁻¹ v)`。
    intro hv
    have hv' : v.1.head? ≠ some (x, true) := hv
    have hred : IsReduced ((x, false) :: v.1) := by
      obtain ⟨L, hL⟩ := v
      cases L with
      | nil => exact IsReduced.singleton
      | cons c L =>
        rw [isReduced_cons_cons]
        refine ⟨fun hc => ?_, hL⟩
        cases hc2 : c.2
        · rfl
        · have hcx : c = (x, true) := Prod.ext hc.symm hc2
          exact absurd (by rw [List.head?_cons, hcx]) hv'
    refine ⟨⟨(x, false) :: v.1, hred⟩, rfl, ?_⟩
    exact Subtype.ext ((of_mul_val_of_head x ⟨(x, false) :: v.1, hred⟩ rfl).trans rfl)

/-- 定理 11.1：`F_X = W(x) ∪ x W(x⁻¹)`，两部分不相交。 -/
theorem W_union_of_smul_W {X : Type u} (x : X) :
    W (x, true) ∪ ReducedWord.of x • W (x, false) = univ ∧
      Disjoint (W (x, true)) (ReducedWord.of x • W (x, false)) := by
  rw [of_smul_W]
  exact ⟨union_compl_self _, disjoint_compl_right⟩

/-- 定理 11.1 的证明：用块 `W(x)`、`W(x⁻¹)` 和群元素 `e`、`x`，`W(x) ∪ W(x⁻¹) ∼ F_X`。 -/
theorem equidecomposable_W {X : Type u} (x : X) :
    Equidecomposable (ReducedWord X) (W (x, true) ∪ W (x, false)) univ := by
  obtain ⟨hunion, hdisj⟩ := W_union_of_smul_W x
  refine equidecomposable_of_finite (fun b : Bool => W (x, b))
    (fun b => cond b 1 (ReducedWord.of x)) ?_ ?_ ?_ ?_
  · intro b b' hbb'
    exact W_pairwise_disjoint (fun h => hbb' (congrArg Prod.snd h))
  · ext w
    simp [Bool.exists_bool, or_comm]
  · rintro (_ | _) (_ | _) hbb'
    · exact absurd rfl hbb'
    · simpa [Function.onFun] using hdisj.symm
    · simpa [Function.onFun] using hdisj
    · exact absurd rfl hbb'
  · rw [← hunion]
    ext w
    simp [Bool.exists_bool, or_comm]

/-- 定理 11.1：在左乘作用下，`A = W(a) ∪ W(a⁻¹)` 和 `A' = W(b) ∪ W(b⁻¹)` 是 `F₂` 的一个
`F₂`-悖论分解。 -/
theorem freeGroup_paradoxical :
    IsParadoxicalDecomp F₂ (univ : Set F₂) (W (0, true) ∪ W (0, false))
      (W (1, true) ∪ W (1, false)) := by
  refine ⟨univ_nonempty, subset_univ _, subset_univ _, ?_, equidecomposable_W 0,
    equidecomposable_W 1⟩
  refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_) <;>
    exact W_pairwise_disjoint (by decide)

section Section

variable {X : Type u} [MulAction F₂ X]

/-- 引理 11.2 的证明：`(g, m) ↦ g • m` 是从 `F₂ × M` 到 `X` 的双射时，不相交的 `S`、`S'` 给出
不相交的 `S • M`、`S' • M`。 -/
theorem disjoint_smul_section {M : Set X} (hM : ∀ x : X, ∃! p : F₂ × X, p.2 ∈ M ∧ p.1 • p.2 = x)
    {S S' : Set F₂} (h : Disjoint S S') : Disjoint (S • M) (S' • M) := by
  rw [Set.disjoint_left]
  rintro _ ⟨g, hg, m, hm, rfl⟩ ⟨g', hg', m', hm', heq⟩
  have := (hM (g • m)).unique (y₁ := (g, m)) (y₂ := (g', m')) ⟨hm, rfl⟩ ⟨hm', heq⟩
  rw [Prod.mk.injEq] at this
  exact Set.disjoint_left.1 h hg (this.1 ▸ hg')

/-- 引理 11.2 的证明：若 `S ∼_{F₂} F₂`，则 `S • M ∼_{F₂} X`。块 `P i` 换成 `P i • M`，
群元素不变，因为 `(g • P) • M = g • (P • M)`。 -/
theorem equidecomposable_smul_section {M : Set X}
    (hM : ∀ x : X, ∃! p : F₂ × X, p.2 ∈ M ∧ p.1 • p.2 = x) {S : Set F₂}
    (h : Equidecomposable F₂ S univ) : Equidecomposable F₂ (S • M) (univ : Set X) := by
  obtain ⟨k, P, g, h1, h2, h3, h4⟩ := h
  have hassoc : ∀ i, g i • (P i • M) = (g i • P i) • M := fun i => (smul_assoc _ _ _).symm
  refine ⟨k, fun i => P i • M, g, fun i j hij => disjoint_smul_section hM (h1 hij), ?_,
    fun i j hij => ?_, ?_⟩
  · rw [← iUnion_smul, h2]
  · change Disjoint (g i • (P i • M)) (g j • (P j • M))
    rw [hassoc, hassoc]
    exact disjoint_smul_section hM (h3 hij)
  · simp only [hassoc]
    rw [← iUnion_smul, h4]
    -- 每个 `x` 都是某个 `g • m`。
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨⟨g, m⟩, ⟨hm, hx⟩, -⟩ := hM x
    exact ⟨g, mem_univ _, m, hm, hx⟩

/-- 引理 11.2：`F₂` 自由地作用在非空集合 `X` 上，`M ⊆ X` 与每条轨道恰有一个公共点。则 `X` 的
每个点恰好以一种方式写成 `g • m`（`g ∈ F₂`，`m ∈ M`），并且 `(W(a) ∪ W(a⁻¹)) M` 和
`(W(b) ∪ W(b⁻¹)) M` 是 `X` 的一个 `F₂`-悖论分解。 -/
theorem paradoxical_of_section [Nonempty X] (hfree : IsFreeAction F₂ X) (M : Set X)
    (hM : ∀ x : X, ∃! m, m ∈ M ∧ m ∈ MulAction.orbit F₂ x) :
    (∀ x : X, ∃! p : F₂ × X, p.2 ∈ M ∧ p.1 • p.2 = x) ∧
      IsParadoxicalDecomp F₂ (univ : Set X) ((W (0, true) ∪ W (0, false) : Set F₂) • M)
        ((W (1, true) ∪ W (1, false) : Set F₂) • M) := by
  have hbij : ∀ x : X, ∃! p : F₂ × X, p.2 ∈ M ∧ p.1 • p.2 = x := by
    intro x
    -- `x` 的轨道与 `M` 的公共点 `m = g • x`，于是 `x = g⁻¹ • m`。
    obtain ⟨m, ⟨hm, g, hg⟩, huniq⟩ := hM x
    have hg : g • x = m := hg
    refine ⟨(g⁻¹, m), ⟨hm, by rw [← hg, inv_smul_smul]⟩, ?_⟩
    rintro ⟨g', m'⟩ ⟨hm', hx⟩
    have hx : g' • m' = x := hx
    -- `m'` 与 `x` 在同一条轨道上，所以 `m' = m`；再由自由性得 `g' = g⁻¹`。
    have hm'm : m' = m := huniq m' ⟨hm', ⟨g'⁻¹, show g'⁻¹ • x = m' by rw [← hx, inv_smul_smul]⟩⟩
    subst hm'm
    have hfix : (g * g') • m' = m' := by
      rw [mul_smul, hx, hg]
    have h1 : g * g' = 1 := hfree _ _ hfix
    exact Prod.ext (eq_inv_of_mul_eq_one_right h1) rfl
  refine ⟨hbij, univ_nonempty, subset_univ _, subset_univ _, ?_,
    equidecomposable_smul_section hbij (equidecomposable_W 0),
    equidecomposable_smul_section hbij (equidecomposable_W 1)⟩
  exact disjoint_smul_section hbij (freeGroup_paradoxical.2.2.2.1)

/-- 定理 11.3：设选择公理成立，两个生成元的自由群 `F₂` 自由地作用在非空集合 `X` 上，
则 `X` 有 `F₂`-悖论分解。由定理 1.4，全体轨道组成的集合族有截面 `M`，再用引理 11.2。 -/
theorem hasParadoxicalDecomp_of_free_of_ac (hAC : AxiomOfChoice.{u}) {X : Type u}
    [MulAction F₂ X] [Nonempty X] (hfree : IsFreeAction F₂ X) :
    HasParadoxicalDecomp F₂ (univ : Set X) := by
  -- 全体轨道是两两不相交的非空集合。
  let 𝒜 : Set (Set X) := range fun x => MulAction.orbit F₂ x
  have hne : ∀ A ∈ 𝒜, A.Nonempty := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, MulAction.mem_orbit_self x⟩
  have hdisj : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → Disjoint A B := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    exact (MulAction.orbit.eq_or_disjoint x y).resolve_left hxy
  -- 由定理 1.4 取截面 `M`：这是证明中唯一的选取。
  obtain ⟨M, hM⟩ := Ch01.transversal_of_ac hAC 𝒜 hne hdisj
  exact ⟨_, _, (paradoxical_of_section hfree M fun x => hM _ ⟨x, rfl⟩).2⟩

/-- 定理 11.3 由 Hahn–Banach 定理推出（Pawlikowski）：设 Hahn–Banach 定理（定理 7.14 的命题
`AC.Ch07.HahnBanach`）成立，`F₂` 自由地作用在非空集合 `X` 上，则 `X` 有 `F₂`-悖论分解。 -/
def HahnBanachImpliesFreeParadox : Prop :=
  Ch07.HahnBanach.{u} → ∀ (X : Type u) [MulAction F₂ X], Nonempty X → IsFreeAction F₂ X →
    HasParadoxicalDecomp F₂ (univ : Set X)

end Section

end AC.Ch11
