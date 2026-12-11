import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import AC.Ch06.Lemmas
import AC.Ch06.WellOrdering
import AC.Ch14.Games

/-!
# 逐个击败每个策略（引理 14.3，定理 14.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* `leastOrd X`：与 `X` 等势的最小的序数 `κ`，写成 `sInf {o | o.card = #X}`。比 `κ` 小的序数
  写成类型 `κ.ToType` 的元素，它与 `κ` 序同构。
* 引理 14.3 以"`X` 上有良序"为假设，按正文的证明：沿 `κ.ToType` 用引理 6.1
  （`AC.Ch06.transfinite_recursion`）递归，每一步取假设中的良序下的最小元；
  计数用 Cantor–Bernstein 定理（Mathlib 的 `Function.Embedding.antisymm`）。
* 定理 14.1 以"`{0,1}^ℕ` 上有良序"为假设，按正文的证明；选择公理经定理 6.1
  （`AC.Ch06.wellOrdering_of_ac`）给出这个假设，这是 `exists_neither_winning`。
-/

namespace AC.Ch14

universe u

open Cardinal

/-- 引理 14.3：与 `X` 等势的最小的序数 `κ`。序数 `o` 与 `X` 等势，即 `o.card = #X`。 -/
noncomputable def leastOrd (X : Type u) : Ordinal.{u} := sInf {o : Ordinal.{u} | o.card = #X}

/-- 引理 14.3：设集合 `X` 可以良序化，`κ` 是与 `X` 等势的最小的序数。设 `(P α)_{α<κ}` 是 `X` 的子集族，
每个 `P α` 与 `X` 等势。则存在两两不同的 `z α ∈ P α`（`α < κ`）。 -/
theorem exists_injective_mem {X : Type u} (h : ∃ r : X → X → Prop, IsWellOrder X r)
    (P : (leastOrd X).ToType → Set X) (hP : ∀ α, Nonempty (P α ≃ X)) :
    ∃ z : (leastOrd X).ToType → X, (∀ α, z α ∈ P α) ∧ Function.Injective z := by
  classical
  -- 取定 `X` 上的一个良序 `r`，即正文的 `≺`。
  obtain ⟨r, hr⟩ := h
  have hwf : WellFounded r := hr.wf
  -- `κ` 存在：`r` 的序型与 `X` 等势。假设只用在这里和下面取最小元的地方。
  let S : Set Ordinal.{u} := {o | o.card = #X}
  have hS : S.Nonempty := ⟨Ordinal.type r, Ordinal.card_type r⟩
  have hκ : (leastOrd X).card = #X := csInf_mem hS
  obtain ⟨e⟩ : Nonempty ((leastOrd X).ToType ≃ X) := by rw [← Cardinal.eq, mk_toType, hκ]
  -- `F(α, s)` 是 `P α \ ran s` 在 `r` 下的最小元；这个集合为空时取 `X` 在 `r` 下的最小元。
  let F : ∀ a : (leastOrd X).ToType, (∀ b, b < a → X) → X := fun a s =>
    if hne : (P a \ {w | ∃ b, ∃ hb : b < a, s b hb = w}).Nonempty then hwf.min _ hne
    else hwf.min Set.univ ⟨e a, trivial⟩
  -- 超限递归（引理 6.1）：`z α = F(α, (z β)_{β<α})`。
  obtain ⟨z, hz, -⟩ := Ch06.transfinite_recursion (C := fun _ : (leastOrd X).ToType => X) wellFounded_lt F
  let U : (leastOrd X).ToType → Set X := fun a => {w | ∃ b, ∃ _ : b < a, z b = w}
  -- 只需证明：对每个 `α < κ`，`P α \ {z β : β < α}` 非空。
  have hrest : ∀ a, (P a \ U a).Nonempty := by
    intro a
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    -- `h(u)` 是满足 `z β = u` 的最小的 `β`，`h` 是从 `U` 到 `α` 的单射。
    have hex : ∀ u : U a, {b : {b : (leastOrd X).ToType // b < a} | z b = u.1}.Nonempty := fun u => by
      obtain ⟨b, hb, hbu⟩ := u.2
      exact ⟨⟨b, hb⟩, hbu⟩
    let hU : U a → {b : (leastOrd X).ToType // b < a} := fun u => wellFounded_lt.min _ (hex u)
    have hUz : ∀ u, z (hU u).1 = u.1 := fun u => wellFounded_lt.min_mem _ (hex u)
    have hUinj : Function.Injective hU := fun u v huv =>
      Subtype.ext ((hUz u).symm.trans ((congrArg (fun b => z b.1) huv).trans (hUz v)))
    -- 一串单射 `X → P α → U → α`，另一方面 `α ⊆ κ ≈ X`。
    obtain ⟨eP⟩ := hP a
    let f₁ : X ↪ {b : (leastOrd X).ToType // b < a} :=
      ⟨fun x => hU ⟨eP.symm x, hempty (eP.symm x).2⟩, fun x y hxy => by
        have := congrArg Subtype.val (hUinj hxy)
        exact eP.symm.injective (Subtype.ext this)⟩
    let f₂ : {b : (leastOrd X).ToType // b < a} ↪ X := ⟨fun b => e b.1, fun b c hbc =>
      Subtype.ext (e.injective hbc)⟩
    -- 由 Cantor–Bernstein 定理，`α ≈ X`，与 `κ` 的最小性矛盾。
    obtain ⟨eα⟩ := Function.Embedding.antisymm f₁ f₂
    have hlt : Ordinal.typein (α := (leastOrd X).ToType) (· < ·) a < leastOrd X := by
      have := Ordinal.typein_lt_type (α := (leastOrd X).ToType) (· < ·) a
      rwa [Ordinal.type_toType] at this
    have hmem : Ordinal.typein (α := (leastOrd X).ToType) (· < ·) a ∈ S := by
      change Ordinal.card _ = _
      rw [Ordinal.card_typein]
      exact Cardinal.mk_congr eα.symm
    exact notMem_of_lt_csInf hlt (OrderBot.bddBelow S) hmem
  -- 所以 `z α` 属于 `P α`，并且不等于任何 `z β`（`β < α`）。
  have hzmem : ∀ a, z a ∈ P a \ U a := by
    intro a
    rw [hz a]
    change (if hne : (P a \ U a).Nonempty then hwf.min _ hne
      else hwf.min Set.univ ⟨e a, trivial⟩) ∈ P a \ U a
    rw [dite_eq_left (hrest a)]
    exact hwf.min_mem _ _
  refine ⟨z, fun a => (hzmem a).1, fun a b hab => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (hzmem b).2 ⟨a, hlt, hab⟩
  · exact (hzmem a).2 ⟨b, hlt, hab.symm⟩

/-- 定理 14.1：设 `{0,1}^ℕ` 可以良序化。则存在 `A ⊆ {0,1}^ℕ`，使得在博弈 `G(A)` 中
I 和 II 都没有必胜策略。 -/
theorem exists_neither_winning_of_wellOrder
    (h : ∃ r : (ℕ → Bool) → (ℕ → Bool) → Prop, IsWellOrder (ℕ → Bool) r) :
    ∃ A : Set (ℕ → Bool), (¬ ∃ σ : StrategyI Bool, IsWinningI A σ) ∧
      ¬ ∃ τ : StrategyII Bool, IsWinningII A τ := by
  -- `κ` 是与 `X = {0,1}^ℕ` 等势的最小的序数。
  have hκ : (leastOrd (ℕ → Bool)).card = #(ℕ → Bool) := by
    obtain ⟨r, hr⟩ := h
    exact csInf_mem (s := {o : Ordinal.{0} | o.card = #(ℕ → Bool)})
      ⟨Ordinal.type r, Ordinal.card_type r⟩
  obtain ⟨e⟩ : Nonempty ((leastOrd (ℕ → Bool)).ToType ≃ (ℕ → Bool)) := by rw [← Cardinal.eq, mk_toType, hκ]
  -- 由引理 14.2 第 1 条，取定从 `κ` 到 `𝒮_I ∪ 𝒮_II` 的双射 `α ↦ ρ α`。
  obtain ⟨eS⟩ := strategies_equiv
  let ρ : (leastOrd (ℕ → Bool)).ToType ≃ (StrategyI Bool ⊕ StrategyII Bool) := e.trans eS.symm
  -- `P α` 是服从 `ρ α` 的全体对局组成的集合；由引理 14.2 第 2 条，`P α ≈ X`。
  let P : (leastOrd (ℕ → Bool)).ToType → Set (ℕ → Bool) := fun a =>
    {x | Sum.elim (fun σ => FollowsI σ x) (fun τ => FollowsII τ x) (ρ a)}
  have hP : ∀ a, Nonempty (P a ≃ (ℕ → Bool)) := fun a => by
    simp only [P]
    cases ρ a with
    | inl σ => exact followsI_equiv σ
    | inr τ => exact followsII_equiv τ
  -- 由引理 14.3，有两两不同的 `z α ∈ P α`。
  obtain ⟨z, hzP, hzinj⟩ := exists_injective_mem h P hP
  -- `A = {z α : ρ α ∈ 𝒮_II}`。
  refine ⟨{w | ∃ a, (ρ a).isRight ∧ z a = w}, ?_, ?_⟩
  · -- `σ = ρ α`，`z α` 服从 `σ`，`z α ∉ A`。
    rintro ⟨σ, hσ⟩
    have hρa : ρ (ρ.symm (.inl σ)) = .inl σ := ρ.apply_symm_apply _
    have hfol : FollowsI σ (z (ρ.symm (.inl σ))) := by
      have := hzP (ρ.symm (.inl σ))
      simp only [P, hρa, Sum.elim_inl] at this
      exact this
    obtain ⟨b, hb, hba⟩ := hσ _ hfol
    rw [hzinj hba, hρa] at hb
    exact Bool.false_ne_true hb
  · -- `τ = ρ α`，`z α` 服从 `τ`，`z α ∈ A`。
    rintro ⟨τ, hτ⟩
    have hρa : ρ (ρ.symm (.inr τ)) = .inr τ := ρ.apply_symm_apply _
    have hfol : FollowsII τ (z (ρ.symm (.inr τ))) := by
      have := hzP (ρ.symm (.inr τ))
      simp only [P, hρa, Sum.elim_inr] at this
      exact this
    exact hτ _ hfol ⟨ρ.symm (.inr τ), by rw [hρa]; rfl, rfl⟩

/-- 定理 14.1 之后：设选择公理成立，则存在 `A ⊆ {0,1}^ℕ`，使得在 `G(A)` 中 I 和 II 都没有必胜策略。
由选择公理，良序定理（定理 6.1）给出 `{0,1}^ℕ` 的良序。 -/
theorem exists_neither_winning (hAC : AxiomOfChoice.{0}) :
    ∃ A : Set (ℕ → Bool), (¬ ∃ σ : StrategyI Bool, IsWinningI A σ) ∧
      ¬ ∃ τ : StrategyII Bool, IsWinningII A τ :=
  exists_neither_winning_of_wellOrder (Ch06.wellOrdering_of_ac hAC _)

end AC.Ch14
