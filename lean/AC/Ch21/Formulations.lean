import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Data.Rat.Encodable
import AC.Sec05
import AC.Ch03
import AC.Ch05.Cardinals
import AC.Ch06.Lemmas
import AC.Ch07.Principles
import AC.Ch14.Games

/-!
# 连续统假设的三种说法（定义 21.1，定理 21.1 至 21.3，引理 21.1，推论 21.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean
没有检查选择公理的使用。

集合写成类型，`X ≈ Y` 写成 `Nonempty (X ≃ Y)`，`|X| ≤ |Y|` 写成 `Nonempty (X ↪ Y)`，与第 0.5 节相同；
可数用第 0.5 节的 `AC.Sec05.IsCountable`，`CH` 是第 0.5 节的 `AC.Sec05.ContinuumHypothesis`。
`ω₁` 是 Mathlib 的 `ω_ 1`，即第 5 章的阿列夫；`hartogs_nat` 证明它就是第 5 章的 `ℵ(ℕ)`，由此
`lt_omega_one_iff` 和 `not_isCountable_omega_one` 说它是最小的不可数序数。序数 `ω₁` 作为集合写成
比它小的序数组成的集合 `Set.Iio ω₁`；需要与 `ℝ` 同在一层的集合时，用 Mathlib 的 `ω₁.ToType`。
"`ℝ` 可以良序化"是第 7 章的 `AC.Ch07.RealsWellOrderable`。

* 例 21.1 的 `ℝ × ℝ ≈ ℝ`：由定理 0.5.9 的 `ℝ ≈ 𝒫(ℕ)` 和偶数、奇数的双射 `Equiv.natSumNatEquivNat`。
* 定理 21.1、引理 21.1、定理 21.2、推论 21.1：按正文的论证。
* 定理 21.3：决定性公理写成 `Determinacy`，博弈和策略用第 14 章的 `AC.Ch14.IsDetermined`，三条结论
  只写陈述。
-/

namespace AC.Ch21

open Ordinal AC.Sec05

universe u v

/-! ## 三种说法 -/

/-- 定义 21.1 第 1 条（Cantor 的说法）：`ℝ` 的每个子集或者可数，或者与 `ℝ` 等势。 -/
def CantorCH : Prop := ∀ A : Set ℝ, IsCountable A ∨ Nonempty (A ≃ ℝ)

/-- 定义 21.1 第 2 条（`2^ℵ₀ = ℵ₁`）：`ℝ ≈ ω₁`。 -/
def RealEquivOmegaOne : Prop := Nonempty (ℝ ≃ Set.Iio (ω₁ : Ordinal.{0}))

/-! ## 最小的不可数序数 -/

/-- 21.1 节：`ω₁` 就是 `ℕ` 的 Hartogs 数 `ℵ(ℕ)`（定理 5.12），即不能单射进 `ℕ` 的最小序数。 -/
theorem hartogs_nat : AC.Ch05.hartogs ℕ = ω₁ := by
  rw [AC.Ch05.hartogs_eq_ord_succ, Cardinal.mk_nat, Cardinal.succ_aleph0, Cardinal.ord_aleph]

/-- 21.1 节：比 `ω₁` 小的序数都可数，反之亦然。 -/
theorem lt_omega_one_iff (o : Ordinal.{0}) : o < ω₁ ↔ IsCountable (Set.Iio o) := by
  rw [← hartogs_nat, (AC.Ch05.hartogs_spec ℕ).1 o, isCountable_iff_embedding]

/-- 21.1 节：`ω₁` 本身不可数。 -/
theorem not_isCountable_omega_one : ¬ IsCountable (Set.Iio (ω₁ : Ordinal.{0})) := by
  rw [isCountable_iff_embedding]
  rintro ⟨f⟩
  rw [← hartogs_nat] at f
  exact (AC.Ch05.hartogs_spec ℕ).2.1.false f

/-- 21.1 节：作为序数的 `ℕ`，即 `ω`，是 `ω₁` 的子集；`n ↦ n` 是从 `ℕ` 到 `ω₁` 的单射。 -/
theorem nat_embedding_omega_one : Nonempty (ℕ ↪ Set.Iio (ω₁ : Ordinal.{0})) :=
  ⟨⟨fun n => ⟨n, (natCast_lt_omega0 n).trans omega0_lt_omega_one⟩, fun m n h => by
    simpa using congrArg Subtype.val h⟩⟩

/-- 21.2 节的证明所用：`ω₁` 与同一层的 `ω₁.ToType` 序同构。 -/
noncomputable def omegaOneToType : Set.Iio (ω₁ : Ordinal.{0}) ≃ (ω₁ : Ordinal.{0}).ToType :=
  ToType.mk.toEquiv

/-! ## 例 21.1 -/

/-- 例 21.1：`ℝ × ℝ ≈ ℝ`。由定理 0.5.9，`ℝ ≈ 𝒫(ℕ)`；`(S, T)` 送到 `{2n : n ∈ S} ∪ {2n+1 : n ∈ T}`
是从 `𝒫(ℕ) × 𝒫(ℕ)` 到 `𝒫(ℕ)` 的双射，它是 `𝒫(ℕ) × 𝒫(ℕ) ≃ 𝒫(ℕ ⊕ ℕ)` 与 `Equiv.natSumNatEquivNat`
（`inl n ↦ 2n`，`inr n ↦ 2n+1`）诱导的双射的复合。 -/
theorem real_prod_equiv : Nonempty (ℝ × ℝ ≃ ℝ) := by
  obtain ⟨e⟩ := real_equiv_set_nat
  have e2 : Set ℕ × Set ℕ ≃ Set ℕ :=
    ((Equiv.sumArrowEquivProdArrow ℕ ℕ Prop).symm : Set ℕ × Set ℕ ≃ Set (ℕ ⊕ ℕ)).trans
      (Equiv.setCongr Equiv.natSumNatEquivNat)
  exact ⟨(e.prodCongr e).trans (e2.trans e.symm)⟩

/-! ## 21.1 节：Cantor 的说法与 CH -/

/-- 定理 21.1 的证明所用（定理 0.5.5）：`S` 可数，则它在 `f` 下的像可数。`S` 非空时，从 `ℕ` 到 `S`
的满射与 `f` 复合，就是到 `f[S]` 的满射。 -/
theorem image_embedding_nat {α : Type u} {β : Type v} (f : α → β) (S : Set α)
    (hS : Nonempty (S ↪ ℕ)) : Nonempty (f '' S ↪ ℕ) := by
  rcases (embedding_iff_surjective S).1 hS with h | ⟨s, hs⟩
  · exact (embedding_iff_surjective _).2 (Or.inl ⟨fun ⟨_, x, hx, _⟩ => h.false ⟨x, hx⟩⟩)
  · refine (embedding_iff_surjective _).2
      (Or.inr ⟨fun n => ⟨f (s n), (s n).1, (s n).2, rfl⟩, ?_⟩)
    rintro ⟨_, x, hx, rfl⟩
    obtain ⟨n, hn⟩ := hs ⟨x, hx⟩
    exact ⟨n, Subtype.ext (by simp [hn])⟩

/-- 定理 21.1：`CH` 成立，当且仅当 Cantor 的说法成立。 -/
theorem ch_iff_cantorCH : ContinuumHypothesis ↔ CantorCH := by
  constructor
  · -- 设 `CH` 成立，`A ⊆ ℝ` 不可数。
    intro hCH A
    by_cases hA : IsCountable A
    · exact Or.inl hA
    right
    -- `Q` 是有理数组成的子集，`B = A ∪ Q`。
    let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
    let B : Set ℝ := A ∪ Q
    have hQ : Nonempty (Q ↪ ℕ) :=
      ⟨(Equiv.ofInjective _ Rat.cast_injective).symm.toEmbedding.trans
        ⟨Encodable.encode, Encodable.encode_injective⟩⟩
    -- `B` 不可数，因为可数集的子集可数；`ℕ` 经过 `Q` 单射进 `B`。
    have hB : ¬ IsCountable B := fun h =>
      hA (isCountable_of_embedding ⟨⟨Set.inclusion Set.subset_union_left,
        Set.inclusion_injective _⟩⟩ h)
    have hNB : Nonempty (ℕ ↪ B) :=
      ⟨⟨fun n => ⟨((n : ℚ) : ℝ), Or.inr ⟨n, rfl⟩⟩, fun m n h => by
        simpa using congrArg Subtype.val h⟩⟩
    -- 由 `CH`，`|B| < |ℝ|` 不成立，于是 `B ≈ ℝ`。
    have hBR : Nonempty (B ≃ ℝ) := by
      by_contra hne
      exact hCH ⟨B, ⟨hNB, fun ⟨e⟩ => hB (Or.inr ⟨e.symm⟩)⟩,
        ⟨⟨Function.Embedding.subtype _⟩, hne⟩⟩
    obtain ⟨eB⟩ := hBR
    obtain ⟨p⟩ := real_prod_equiv
    -- 双射 `h : ℝ × ℝ → B`，`S = h⁻¹[B ∖ A]`。
    let h : ℝ × ℝ ≃ B := p.trans eB.symm
    let S : Set (ℝ × ℝ) := {z | (h z).1 ∉ A}
    have hmemQ : ∀ z ∈ S, (h z).1 ∈ Q := fun z hz => ((h z).2).resolve_left hz
    -- `S` 单射进 `Q`，所以可数。
    have hS : Nonempty (S ↪ ℕ) := by
      obtain ⟨q⟩ := hQ
      refine ⟨Function.Embedding.trans ⟨fun z => ⟨(h z.1).1, hmemQ z.1 z.2⟩, fun z w hzw => ?_⟩ q⟩
      have h1 : ((h z.1 : B) : ℝ) = (h w.1 : ℝ) := by simpa using hzw
      exact Subtype.ext (h.injective (Subtype.ext h1))
    -- `π[S]` 可数，所以有 `x₀ ∈ ℝ ∖ π[S]`。
    obtain ⟨g⟩ := image_embedding_nat Prod.fst S hS
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ ∉ Prod.fst '' S := by
      by_contra hall
      push Not at hall
      exact real_not_isCountable ((isCountable_iff_embedding ℝ).2
        ⟨⟨fun x => g ⟨x, hall x⟩, fun x y hxy => by simpa using g.injective hxy⟩⟩)
    -- `t ↦ h(x₀, t)` 的值都属于 `A`，它是从 `ℝ` 到 `A` 的单射。
    have hmem : ∀ t : ℝ, (h (x₀, t)).1 ∈ A := fun t => by
      by_contra hn
      exact hx₀ ⟨(x₀, t), hn, rfl⟩
    have hinj : Function.Injective fun t : ℝ => (⟨(h (x₀, t)).1, hmem t⟩ : A) := by
      intro t t' htt'
      have h1 : ((h (x₀, t) : B) : ℝ) = (h (x₀, t') : ℝ) := by simpa using htt'
      exact (Prod.mk.inj (h.injective (Subtype.ext h1))).2
    -- 由定理 0.5.8（Cantor–Bernstein），`A ≈ ℝ`。
    exact Function.Embedding.antisymm ⟨Subtype.val, Subtype.val_injective⟩ ⟨_, hinj⟩
  · -- 设 Cantor 的说法成立，`|ℕ| < |X| < |ℝ|`。
    rintro hC ⟨X, ⟨⟨i⟩, hNX⟩, ⟨⟨f⟩, hXR⟩⟩
    -- `A = f[X] ≈ X`。
    let eA : X ≃ Set.range f := Equiv.ofInjective f f.injective
    -- `X` 不是有限集，否则 `ℕ` 单射进一个自然数（定理 0.5.2）；`X` 也不与 `ℕ` 等势。
    have hX : ¬ IsCountable X := by
      rintro (hfin | ⟨⟨e⟩⟩)
      · obtain ⟨n, ⟨e⟩⟩ := finite_iff_exists_equiv_fin.1 hfin
        exact no_injective_nat n ⟨e ∘ i, e.injective.comp i.injective⟩
      · exact hNX ⟨e.symm⟩
    rcases hC (Set.range f) with hA | ⟨⟨e⟩⟩
    · exact hX (isCountable_of_embedding ⟨eA.toEmbedding⟩ hA)
    · exact hXR ⟨eA.trans e⟩

/-! ## 21.2 节：实数集的良序 -/

/-- 引理 21.1：`ω₁` 的每个子集 `T` 或者可数，或者与 `ω₁` 等势。 -/
theorem subset_omega_one (T : Set (Set.Iio (ω₁ : Ordinal.{0}))) :
    IsCountable T ∨ Nonempty (T ≃ Set.Iio (ω₁ : Ordinal.{0})) := by
  -- 对良序集 `T` 和 `ω₁` 用引理 6.2。
  have : IsWellOrder (Set.Iio (ω₁ : Ordinal.{0})) (· < ·) := isWellOrder_lt
  have : IsWellOrder T (· < ·) := isWellOrder_lt
  rcases AC.Ch06.wellOrder_trichotomy (α := T) (β := Set.Iio (ω₁ : Ordinal.{0})) (· < ·) (· < ·)
    with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact Or.inr ⟨f.toEquiv⟩
  · -- `T` 与前段 `{y : y < f.top}` 序同构，这个前段就是 `f.top < ω₁`，它可数。
    left
    have htop : IsCountable (Set.Iio (f.top : Ordinal.{0})) := (lt_omega_one_iff _).1 f.top.2
    refine isCountable_of_embedding ⟨⟨fun x => ⟨(f x : Ordinal.{0}), f.lt_top x⟩, ?_⟩⟩ htop
    intro x y hxy
    have h1 := congrArg Subtype.val hxy
    exact f.injective (Subtype.ext h1)
  · -- `ω₁` 单射进 `T`，`T ⊆ ω₁`，由定理 0.5.8，`T ≈ ω₁`。
    right
    exact Function.Embedding.antisymm ⟨Subtype.val, Subtype.val_injective⟩
      f.toRelEmbedding.toEmbedding

/-- 定理 21.2 第 1 条：如果 `ℝ ≈ ω₁`，那么 Cantor 的说法和 `CH` 都成立，并且 `ℝ` 可以良序化。 -/
theorem of_realEquivOmegaOne (h : RealEquivOmegaOne) :
    CantorCH ∧ ContinuumHypothesis ∧ AC.Ch07.RealsWellOrderable := by
  obtain ⟨e⟩ := h
  -- `A ≈ h[A]`，由引理 21.1，`h[A]` 可数或者与 `ω₁ ≈ ℝ` 等势。
  have hC : CantorCH := by
    intro A
    rcases subset_omega_one (e '' A) with hc | ⟨⟨e'⟩⟩
    · exact Or.inl (isCountable_of_embedding ⟨(Equiv.Set.image e A e.injective).toEmbedding⟩ hc)
    · exact Or.inr ⟨((Equiv.Set.image e A e.injective).trans e').trans e.symm⟩
  -- 由定理 21.1，`CH` 成立；`ω₁` 的良序沿 `h` 搬到 `ℝ` 上。
  have : IsWellOrder (Set.Iio (ω₁ : Ordinal.{0})) (· < ·) := isWellOrder_lt
  exact ⟨hC, ch_iff_cantorCH.2 hC, ⟨_, AC.Ch03.isWellOrder_of_injective (· < ·) e e.injective⟩⟩

/-- 定理 21.2 第 2 条：如果 `|ℝ| ≤ |ω₁|`，那么 `ℝ ≈ ω₁`。 -/
theorem realEquivOmegaOne_of_embedding (h : Nonempty (ℝ ↪ Set.Iio (ω₁ : Ordinal.{0}))) :
    RealEquivOmegaOne := by
  obtain ⟨f⟩ := h
  -- `ℝ ≈ f[ℝ]`；由引理 21.1，`f[ℝ]` 可数或者与 `ω₁` 等势，前者与定理 0.5.9 矛盾。
  let eR : ℝ ≃ Set.range f := Equiv.ofInjective f f.injective
  rcases subset_omega_one (Set.range f) with hc | ⟨⟨e'⟩⟩
  · exact (real_not_isCountable (isCountable_of_embedding ⟨eR.toEmbedding⟩ hc)).elim
  · exact ⟨eR.trans e'⟩

/-- 定理 21.2 第 3 条：如果 `ℝ` 可以良序化，那么 `|ω₁| ≤ |ℝ|`。 -/
theorem omegaOne_embedding_of_wellOrderable (h : AC.Ch07.RealsWellOrderable) :
    Nonempty (Set.Iio (ω₁ : Ordinal.{0}) ↪ ℝ) := by
  obtain ⟨r, hr⟩ := h
  -- 对 `(ℝ, r)` 和 `ω₁` 用引理 6.2。
  have : IsWellOrder (Set.Iio (ω₁ : Ordinal.{0})) (· < ·) := isWellOrder_lt
  rcases AC.Ch06.wellOrder_trichotomy (α := ℝ) (β := Set.Iio (ω₁ : Ordinal.{0})) r (· < ·)
    with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · -- `ℝ` 与 `ω₁` 序同构。
    exact ⟨f.symm.toEquiv.toEmbedding⟩
  · -- `ℝ` 与 `ω₁` 的一个前段序同构：`|ℝ| ≤ |ω₁|`，由第 2 条 `ℝ ≈ ω₁`。
    obtain ⟨e⟩ := realEquivOmegaOne_of_embedding ⟨f.toRelEmbedding.toEmbedding⟩
    exact ⟨e.symm.toEmbedding⟩
  · -- `ω₁` 与 `ℝ` 的一个前段序同构。
    exact ⟨f.toRelEmbedding.toEmbedding⟩

/-- 定理 21.2 第 4 条的证明：`CH` 成立并且 `|ω₁| ≤ |ℝ|` 时 `ℝ ≈ ω₁`。`|ℕ| < |ω₁| ≤ |ℝ|`，由 `CH`，
`|ω₁| < |ℝ|` 不成立。`CH` 说的集合在 `Type` 中，`ω₁` 取同一层的 `ω₁.ToType`。 -/
theorem realEquivOmegaOne_of_ch_of_embedding (hCH : ContinuumHypothesis)
    (h : Nonempty (Set.Iio (ω₁ : Ordinal.{0}) ↪ ℝ)) : RealEquivOmegaOne := by
  obtain ⟨f⟩ := h
  obtain ⟨n⟩ := nat_embedding_omega_one
  let m := omegaOneToType
  by_contra hne
  refine hCH ⟨(ω₁ : Ordinal.{0}).ToType, ⟨⟨n.trans m.toEmbedding⟩, ?_⟩,
    ⟨⟨m.symm.toEmbedding.trans f⟩, ?_⟩⟩
  · -- `ω₁` 不可数，所以不与 `ℕ` 等势。
    rintro ⟨e⟩
    exact not_isCountable_omega_one (Or.inr ⟨m.trans e.symm⟩)
  · rintro ⟨e⟩
    exact hne ⟨e.symm.trans m.symm⟩

/-- 定理 21.2 第 4 条：(a) `ℝ ≈ ω₁`；(b) `CH` 成立，并且 `|ω₁| ≤ |ℝ|`；(c) `CH` 成立，并且 `ℝ`
可以良序化。三条等价，写成 (a) 与 (b) 等价、(a) 与 (c) 等价。 -/
theorem realEquivOmegaOne_iff :
    (RealEquivOmegaOne ↔ ContinuumHypothesis ∧ Nonempty (Set.Iio (ω₁ : Ordinal.{0}) ↪ ℝ)) ∧
      (RealEquivOmegaOne ↔ ContinuumHypothesis ∧ AC.Ch07.RealsWellOrderable) := by
  -- 由第 1 条，(a) 推出 (c)；由第 3 条，(c) 推出 (b)；(b) 推出 (a)。
  have ac : RealEquivOmegaOne → ContinuumHypothesis ∧ AC.Ch07.RealsWellOrderable :=
    fun h => ⟨(of_realEquivOmegaOne h).2.1, (of_realEquivOmegaOne h).2.2⟩
  have cb : ContinuumHypothesis ∧ AC.Ch07.RealsWellOrderable →
      ContinuumHypothesis ∧ Nonempty (Set.Iio (ω₁ : Ordinal.{0}) ↪ ℝ) :=
    fun h => ⟨h.1, omegaOne_embedding_of_wellOrderable h.2⟩
  have ba : ContinuumHypothesis ∧ Nonempty (Set.Iio (ω₁ : Ordinal.{0}) ↪ ℝ) →
      RealEquivOmegaOne := fun h => realEquivOmegaOne_of_ch_of_embedding h.1 h.2
  exact ⟨⟨fun h => cb (ac h), ba⟩, ⟨ac, fun h => ba (cb h)⟩⟩

/-- 推论 21.1：设 `CH` 成立，而 `ℝ` 不能良序化。则 `|ω₁| ≤ |ℝ|` 和 `|ℝ| ≤ |ω₁|` 都不成立，
`2^ℵ₀ = ℵ₁` 也不成立。 -/
theorem not_comparable (hCH : ContinuumHypothesis) (hW : ¬ AC.Ch07.RealsWellOrderable) :
    ¬ Nonempty (Set.Iio (ω₁ : Ordinal.{0}) ↪ ℝ) ∧ ¬ Nonempty (ℝ ↪ Set.Iio (ω₁ : Ordinal.{0})) ∧
      ¬ RealEquivOmegaOne := by
  -- 由第 1 条，`ℝ ≈ ω₁` 推出 `ℝ` 可以良序化。
  have h1 : ¬ RealEquivOmegaOne := fun h => hW (of_realEquivOmegaOne h).2.2
  -- 由第 4 条和第 2 条，另两种情形都给出 `ℝ ≈ ω₁`。
  exact ⟨fun h => h1 (realEquivOmegaOne_iff.1.2 ⟨hCH, h⟩),
    fun h => h1 (realEquivOmegaOne_of_embedding h), h1⟩

/-! ## 21.3 节：决定性公理下的连续统假设 -/

/-- 定理 21.3 所用的决定性公理（第 24 章）：对每个 `A ⊆ ℕ^ℕ`，博弈 `G(A)` 是决定的（定义 24.1），
即 I 或 II 有必胜策略。决定的博弈是第 14 章的 `AC.Ch14.IsDetermined`；策略和必胜策略是
`AC.Ch14.StrategyI`、`AC.Ch14.StrategyII` 和 `AC.Ch14.IsWinningI`、`AC.Ch14.IsWinningII`（定义 14.2）。 -/
def Determinacy : Prop := ∀ A : Set (ℕ → ℕ), AC.Ch14.IsDetermined A

/-- 定理 21.3 第 1 条：设决定性公理成立。则 `ℝ` 的每个不可数子集都与 `ℝ` 等势，从而 Cantor 的
说法和 `CH` 都成立。 -/
def DeterminacyImpliesCantorCH : Prop :=
  Determinacy → (∀ A : Set ℝ, ¬ IsCountable A → Nonempty (A ≃ ℝ)) ∧ CantorCH ∧ ContinuumHypothesis

/-- 定理 21.3 第 2 条：设决定性公理成立。则 `ℝ` 不能良序化。 -/
def DeterminacyImpliesNotWellOrderable : Prop :=
  Determinacy → ¬ AC.Ch07.RealsWellOrderable

/-- 定理 21.3 第 3 条：设决定性公理成立。则 `|ω₁| ≤ |ℝ|` 和 `|ℝ| ≤ |ω₁|` 都不成立，`2^ℵ₀ = ℵ₁`
也不成立。 -/
def DeterminacyImpliesIncomparable : Prop :=
  Determinacy → ¬ Nonempty (Set.Iio (ω₁ : Ordinal.{0}) ↪ ℝ) ∧
    ¬ Nonempty (ℝ ↪ Set.Iio (ω₁ : Ordinal.{0})) ∧ ¬ RealEquivOmegaOne

/-- 定理 21.3 的证明中本章补上的部分：由第 24 章给出的两件事，即 `ℝ` 的每个不可数子集与 `ℝ` 等势
（推论 24.7）和 `ℝ` 不能良序化（推论 24.3），得到 Cantor 的说法、`CH` 和第 3 条。 -/
theorem determinacy_conclusions
    (h1 : ∀ A : Set ℝ, ¬ IsCountable A → Nonempty (A ≃ ℝ)) (h2 : ¬ AC.Ch07.RealsWellOrderable) :
    CantorCH ∧ ContinuumHypothesis ∧
      (¬ Nonempty (Set.Iio (ω₁ : Ordinal.{0}) ↪ ℝ) ∧
        ¬ Nonempty (ℝ ↪ Set.Iio (ω₁ : Ordinal.{0})) ∧ ¬ RealEquivOmegaOne) := by
  -- 每个子集或者可数，或者不可数而与 `ℝ` 等势，这就是 Cantor 的说法；由定理 21.1，`CH` 成立。
  have hC : CantorCH := fun A => (em (IsCountable A)).imp id (h1 A)
  have hCH : ContinuumHypothesis := ch_iff_cantorCH.2 hC
  -- 第 3 条由第 1、2 条和推论 21.1 得到。
  exact ⟨hC, hCH, not_comparable hCH h2⟩

end AC.Ch21
