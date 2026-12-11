import AC.Ch02.Sequences
import AC.Ch03
import AC.Ch06.WellOrdering
import AC.Ch14.Games
import AC.Ch14.Recursion
import AC.Ch21.Formulations

/-!
# 决定性公理与选择公理（例 24.4，定理 24.2，推论 24.3，定理 24.4）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

博弈、策略、必胜策略和决定的博弈沿用第 14 章的 `AC.Ch14.StrategyI`、`AC.Ch14.IsWinningI`、
`AC.Ch14.IsDetermined` 等，取招的集合 `M` 为 `ℕ`；决定性公理是第 21 章的 `AC.Ch21.Determinacy`。

* 24.1 节的 `ℝ ≈ ℕ^ℕ`：由定理 0.5.9 的 `ℝ ≈ 𝒫(ℕ)`，`𝒫(ℕ)` 经特征函数单射进 `ℕ^ℕ`，
  `ℕ^ℕ` 经图像 `{⟨n, x n⟩}`（有序对用 `Nat.pair` 编号）单射进 `𝒫(ℕ)`，再用 Cantor–Bernstein 定理。
* 例 24.4：两方的全体策略组成的集合与 `ℕ^ℕ` 等势，按正文的两个单射和 Cantor–Bernstein 定理。
* 定理 24.2：按正文，即定理 14.1 的证明，引理 14.3 用第 14 章的 `AC.Ch14.exists_injective_mem`。
* 推论 24.3、定理 24.4：按正文的证明，都把决定性公理用于正文的博弈。
-/

namespace AC.Ch24

open AC.Ch14 AC.Sec05

universe u

/-! ## 24.1 节：`ℝ ≈ ℕ^ℕ` -/

/-- 24.1 节的证明所用：`x ∈ ℕ^ℕ` 的图像 `{⟨n, x n⟩ : n ∈ ℕ}`，有序对 `⟨n, m⟩` 用 `Nat.pair` 编号。 -/
def graphCode (x : ℕ → ℕ) : Set ℕ := {k | x (Nat.unpair k).1 = (Nat.unpair k).2}

/-- 24.1 节的证明所用：`x ↦ x` 的图像是从 `ℕ^ℕ` 到 `𝒫(ℕ)` 的单射。 -/
theorem graphCode_injective : Function.Injective graphCode := by
  intro x y h
  funext n
  have hx : Nat.pair n (x n) ∈ graphCode x := by simp [graphCode, Nat.unpair_pair]
  rw [h] at hx
  simp only [graphCode, Set.mem_ofPred_eq, Nat.unpair_pair] at hx
  exact hx.symm

/-- 24.1 节：`ℝ ≈ ℕ^ℕ`。由定理 0.5.9，`ℝ ≈ 𝒫(ℕ)`；`𝒫(ℕ)` 经特征函数单射进 `ℕ^ℕ`，`ℕ^ℕ` 经图像
单射进 `𝒫(ℕ)`；由 Cantor–Bernstein 定理（`Function.Embedding.antisymm`），`𝒫(ℕ) ≈ ℕ^ℕ`。 -/
theorem real_equiv_nat_nat : Nonempty (ℝ ≃ (ℕ → ℕ)) := by
  classical
  obtain ⟨e⟩ := real_equiv_set_nat
  -- 特征函数：`n ∈ S` 时取 `1`，否则取 `0`。
  let f : Set ℕ ↪ (ℕ → ℕ) := ⟨fun S n => if n ∈ S then 1 else 0, fun S T h => by
    ext n
    have := congrFun h n
    by_cases hS : n ∈ S <;> by_cases hT : n ∈ T <;> simp_all⟩
  obtain ⟨g⟩ := Function.Embedding.antisymm f ⟨graphCode, graphCode_injective⟩
  exact ⟨e.trans g⟩

/-! ## 例 24.4：策略与对局一样多 -/

/-- 例 24.4：长度为偶数的局面组成的集合是无穷集：每个偶数长度都有全由 `0` 组成的局面。 -/
theorem infinite_posI_nat : Infinite (PosI ℕ) :=
  Infinite.of_injective (fun k => (⟨List.replicate (2 * k) 0, by simp⟩ : PosI ℕ))
    fun a b h => by
      have := congrArg (fun p : PosI ℕ => p.1.length) h
      simp only [List.length_replicate] at this
      omega

/-- 例 24.4：长度为奇数的局面组成的集合是无穷集。 -/
theorem infinite_posII_nat : Infinite (PosII ℕ) :=
  Infinite.of_injective (fun k => (⟨List.replicate (2 * k + 1) 0, by simp⟩ : PosII ℕ))
    fun a b h => by
      have := congrArg (fun p : PosII ℕ => p.1.length) h
      simp only [List.length_replicate] at this
      omega

/-- 例 24.4：在序列前面添上一项 `a`，得到第 `0` 项为 `a`、其后依次是 `f` 各项的序列。 -/
def consSeq (a : ℕ) (f : ℕ → ℕ) : ℕ → ℕ := fun n => Nat.casesOn n a f

/-- 例 24.4：两方的全体策略组成的集合与 `ℕ^ℕ` 等势。两种策略的定义域不同，两个集合不相交，
它们的并写成和类型 `StrategyI ℕ ⊕ StrategyII ℕ`。 -/
theorem strategies_equiv_nat : Nonempty ((StrategyI ℕ ⊕ StrategyII ℕ) ≃ (ℕ → ℕ)) := by
  -- 两种局面都可数（Mathlib 给 `List ℕ` 的编码是到 `ℕ` 的单射）并且无穷，所以都与 `ℕ` 等势。
  have := infinite_posI_nat
  have := infinite_posII_nat
  let e : PosI ℕ ≃ ℕ := @Denumerable.eqv _ (Denumerable.ofEncodableOfInfinite _)
  let o : PosII ℕ ≃ ℕ := @Denumerable.eqv _ (Denumerable.ofEncodableOfInfinite _)
  -- `σ ↦ σ ∘ e⁻¹` 和 `τ ↦ τ ∘ o⁻¹` 分别是从 I、II 的全体策略到 `ℕ^ℕ` 的双射。
  let fI : StrategyI ℕ ≃ (ℕ → ℕ) := Equiv.arrowCongr e (Equiv.refl ℕ)
  let fII : StrategyII ℕ ≃ (ℕ → ℕ) := Equiv.arrowCongr o (Equiv.refl ℕ)
  -- I 的策略送到第 `0` 项为 `0` 的序列，II 的策略送到第 `0` 项为 `1` 的序列。
  let i : (StrategyI ℕ ⊕ StrategyII ℕ) ↪ (ℕ → ℕ) :=
    ⟨Sum.elim (fun σ => consSeq 0 (fI σ)) (fun τ => consSeq 1 (fII τ)), by
      rintro (σ | τ) (σ' | τ') h
      · exact congrArg Sum.inl (fI.injective (funext fun n => congrFun h (n + 1)))
      · exact absurd (congrFun h 0) (by simp [consSeq])
      · exact absurd (congrFun h 0) (by simp [consSeq])
      · exact congrArg Sum.inr (fII.injective (funext fun n => congrFun h (n + 1)))⟩
  -- 反方向的单射由 I 的策略得到。
  let j : (ℕ → ℕ) ↪ (StrategyI ℕ ⊕ StrategyII ℕ) :=
    ⟨fun x => Sum.inl (fI.symm x), fun x y h => fI.symm.injective (Sum.inl_injective h)⟩
  -- 由 Cantor–Bernstein 定理。
  exact Function.Embedding.antisymm i j

/-! ## 定理 24.2 -/

/-- 定理 24.2：如果 `ℕ^ℕ` 可以良序化，那么存在 `A ⊆ ℕ^ℕ`，使 `G(A)` 不是决定的。 -/
theorem exists_not_isDetermined_of_wellOrder
    (h : ∃ r : (ℕ → ℕ) → (ℕ → ℕ) → Prop, IsWellOrder (ℕ → ℕ) r) :
    ∃ A : Set (ℕ → ℕ), ¬ IsDetermined A := by
  -- `κ` 是与 `X = ℕ^ℕ` 等势的最小的序数；可以良序化的 `X` 与某个序数等势，所以 `κ` 存在。
  have hκ : (leastOrd (ℕ → ℕ)).card = Cardinal.mk (ℕ → ℕ) := by
    obtain ⟨r, hr⟩ := h
    exact csInf_mem (s := {o : Ordinal.{0} | o.card = Cardinal.mk (ℕ → ℕ)})
      ⟨Ordinal.type r, Ordinal.card_type r⟩
  obtain ⟨e⟩ : Nonempty ((leastOrd (ℕ → ℕ)).ToType ≃ (ℕ → ℕ)) := by
    rw [← Cardinal.eq, Cardinal.mk_toType, hκ]
  -- 由例 24.4，取定从 `κ` 到两方的全体策略组成的集合的双射 `α ↦ ρ α`。
  obtain ⟨eS⟩ := strategies_equiv_nat
  let ρ : (leastOrd (ℕ → ℕ)).ToType ≃ (StrategyI ℕ ⊕ StrategyII ℕ) := e.trans eS.symm
  -- `P α` 是服从 `ρ α` 的全体对局组成的集合；由例 24.4（引理 14.2 第 2 条），`P α ≈ X`。
  let P : (leastOrd (ℕ → ℕ)).ToType → Set (ℕ → ℕ) := fun a =>
    {x | Sum.elim (fun σ => FollowsI σ x) (fun τ => FollowsII τ x) (ρ a)}
  have hP : ∀ a, Nonempty (P a ≃ (ℕ → ℕ)) := fun a => by
    simp only [P]
    cases ρ a with
    | inl σ => exact followsI_equiv σ
    | inr τ => exact followsII_equiv τ
  -- 引理 14.3 对任意可以良序化的集合成立：有两两不同的 `z α ∈ P α`。
  obtain ⟨z, hzP, hzinj⟩ := exists_injective_mem h P hP
  -- `A = {z α : ρ α 是 II 的策略}`。
  refine ⟨{w | ∃ a, (ρ a).isRight ∧ z a = w}, ?_⟩
  rintro (⟨σ, hσ⟩ | ⟨τ, hτ⟩)
  · -- `σ = ρ α`，`z α` 服从 `σ`，`z α ∉ A`，`σ` 不是 I 的必胜策略。
    have hρa : ρ (ρ.symm (.inl σ)) = .inl σ := ρ.apply_symm_apply _
    have hfol : FollowsI σ (z (ρ.symm (.inl σ))) := by
      have := hzP (ρ.symm (.inl σ))
      simp only [P, hρa, Sum.elim_inl] at this
      exact this
    obtain ⟨b, hb, hba⟩ := hσ _ hfol
    rw [hzinj hba, hρa] at hb
    exact Bool.false_ne_true hb
  · -- `τ = ρ α`，`z α` 服从 `τ` 并且属于 `A`，`τ` 不是 II 的必胜策略。
    have hρa : ρ (ρ.symm (.inr τ)) = .inr τ := ρ.apply_symm_apply _
    have hfol : FollowsII τ (z (ρ.symm (.inr τ))) := by
      have := hzP (ρ.symm (.inr τ))
      simp only [P, hρa, Sum.elim_inr] at this
      exact this
    exact hτ _ hfol ⟨ρ.symm (.inr τ), by rw [hρa]; rfl, rfl⟩

/-- 定理 24.2 之后：设选择公理成立，则存在不决定的博弈 `G(A)`，`A ⊆ ℕ^ℕ`。由选择公理，
良序定理（定理 6.1）给出 `ℕ^ℕ` 的良序。 -/
theorem exists_not_isDetermined (hAC : AxiomOfChoice.{0}) :
    ∃ A : Set (ℕ → ℕ), ¬ IsDetermined A :=
  exists_not_isDetermined_of_wellOrder (Ch06.wellOrdering_of_ac hAC _)

/-! ## 推论 24.3 -/

/-- 推论 24.3：设决定性公理成立。则 `ℕ^ℕ` 和 `ℝ` 都不能良序化，因此选择公理不成立。 -/
theorem not_wellOrderable_of_determinacy (hAD : AC.Ch21.Determinacy) :
    (¬ ∃ r : (ℕ → ℕ) → (ℕ → ℕ) → Prop, IsWellOrder (ℕ → ℕ) r) ∧
      ¬ AC.Ch07.RealsWellOrderable ∧ ¬ AxiomOfChoice.{u} := by
  -- 由定理 24.2，`ℕ^ℕ` 的良序给出不决定的 `G(A)`，与决定性公理矛盾。
  have h1 : ¬ ∃ r : (ℕ → ℕ) → (ℕ → ℕ) → Prop, IsWellOrder (ℕ → ℕ) r := fun hw => by
    obtain ⟨A, hA⟩ := exists_not_isDetermined_of_wellOrder hw
    exact hA (hAD A)
  -- `ℝ ≈ ℕ^ℕ`：`ℝ` 的良序沿双射搬到 `ℕ^ℕ` 上。
  have h2 : ¬ AC.Ch07.RealsWellOrderable := by
    rintro ⟨r, hr⟩
    obtain ⟨e⟩ := real_equiv_nat_nat
    exact h1 ⟨_, AC.Ch03.isWellOrder_of_injective r e.symm e.symm.injective⟩
  -- 由良序定理（定理 6.1），选择公理给出 `ℝ` 的良序；`ℝ` 先复制到第 `u` 层（`ULift`）。
  refine ⟨h1, h2, fun hAC => h2 ?_⟩
  obtain ⟨r, hr⟩ := Ch06.wellOrdering_of_ac hAC (ULift.{u} ℝ)
  exact ⟨_, AC.Ch03.isWellOrder_of_injective r ULift.up ULift.up_injective⟩

/-- 推论 24.3 之后：在 ZFC 中决定性公理不成立。Lean 中每个类型都有良序（第 6 章的
`AC.Ch06.wellOrdering`），所以决定性公理在 Lean 中可以否定。 -/
theorem not_determinacy : ¬ AC.Ch21.Determinacy :=
  fun hAD => (not_wellOrderable_of_determinacy.{0} hAD).1 (Ch06.wellOrdering _)

/-- 定理 21.3 第 2 条，由推论 24.3：设决定性公理成立，则 `ℝ` 不能良序化。 -/
theorem determinacyImpliesNotWellOrderable : AC.Ch21.DeterminacyImpliesNotWellOrderable :=
  fun hAD => (not_wellOrderable_of_determinacy.{0} hAD).2.1

/-! ## 定理 24.4 -/

/-- 定理 24.4 的证明所用：`x` 的奇数项组成的序列 `x^odd`，即 II 出的招。 -/
def oddPart (x : ℕ → ℕ) : ℕ → ℕ := fun k => x (2 * k + 1)

/-- 定理 24.4 的证明所用：对每个对局 `x`，空局面 `x↾0` 就是长度为 `0` 的局面 `⟨⟩`。 -/
theorem posI_zero {M : Type*} (x : ℕ → M) : posI x 0 = ⟨[], by simp⟩ :=
  Subtype.ext (by simp [posI, restrict])

/-- 定理 24.4：设决定性公理成立。则 `AC_ω(ℝ)` 成立：对每一族非空集合 `X n ⊆ ℝ`，存在函数
`f : ℕ → ℝ`，使每个 `f n ∈ X n`。 -/
theorem countableChoiceReal_of_determinacy (hAD : AC.Ch21.Determinacy) :
    AC.Ch02.CountableChoiceReal := by
  intro S hS
  -- 取定双射 `h : ℝ → ℕ^ℕ`，把 `S n` 换成 `X n = h[S n]`。
  obtain ⟨h⟩ := real_equiv_nat_nat
  let X : ℕ → Set (ℕ → ℕ) := fun n => h '' S n
  have hX : ∀ n, (X n).Nonempty := fun n => (hS n).image h
  -- `A = {x : x^odd ∉ X (x 0)}`。
  let A : Set (ℕ → ℕ) := {x | oddPart x ∉ X (x 0)}
  -- I 没有必胜策略：设 `σ` 的第一招是 `n`，取 `y ∈ X n`，则 `σ * y ∉ A`。
  have hI : ¬ ∃ σ : StrategyI ℕ, IsWinningI A σ := by
    rintro ⟨σ, hσ⟩
    obtain ⟨y, hy⟩ := hX (σ ⟨[], by simp⟩)
    have h0 : playI σ y 0 = σ ⟨[], by simp⟩ := by
      rw [← posI_zero (playI σ y)]
      exact playI_even σ y 0
    have hodd : oddPart (playI σ y) = y := funext fun k => playI_odd σ y k
    have hmem := hσ (playI σ y) (playI_even σ y)
    simp only [A, Set.mem_ofPred_eq, h0, hodd] at hmem
    exact hmem hy
  -- 由决定性公理，`G(A)` 是决定的，所以 II 有必胜策略 `τ`。
  obtain ⟨τ, hτ⟩ := (hAD A).resolve_left hI
  -- `u n = (n, 0, 0, …)`，`f n = (u n * τ)^odd`，用 `h⁻¹` 换回 `ℝ`。
  let u : ℕ → ℕ → ℕ := fun n k => if k = 0 then n else 0
  refine ⟨fun n => h.symm (oddPart (playII (u n) τ)), fun n => ?_⟩
  have h0 : playII (u n) τ 0 = n := by
    have := playII_even (u n) τ 0
    simpa [u] using this
  -- `τ` 是必胜的，所以 `u n * τ ∉ A`，即 `f n ∈ X n`。
  have hmem := hτ (playII (u n) τ) (playII_odd (u n) τ)
  simp only [A, Set.mem_ofPred_eq, not_not, h0] at hmem
  obtain ⟨r, hr, hr'⟩ := hmem
  simp only
  rw [← hr', h.symm_apply_apply]
  exact hr

end AC.Ch24
