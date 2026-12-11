import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import AC.Ch03
import AC.Ch06.Lemmas

/-!
# Hartogs 数、初始序数、阿列夫与基数（定理 5.12 至 5.17）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean 没有
检查选择公理的使用。Mathlib 的基数理论随处用到选择公理，例如任意两个基数可以比较、`κ · κ = κ`；
书中这些定理在 ZF 中成立，引用这些结果的证明不说明这一点。

集合写成类型 `X`，序数是 Mathlib 的 `Ordinal`，即良序的序型。序数 `o` 作为集合写成比它小的序数组成的
集合 `Set.Iio o`，这对应 von Neumann 的定义：序数就是比它小的序数组成的集合。"`o` 能单射进 `X`"写成
`Nonempty (Set.Iio o ↪ X)`，"`X ≈ o`"写成 `Nonempty (X ≃ Set.Iio o)`。需要一个与 `X` 同在一层的、
与 `o` 序同构的集合时，用 Mathlib 的 `o.ToType`。

* 定义 5.9：初始序数 `IsInitialOrdinal`，按正文写出，`isInitialOrdinal_iff` 证明它与 Mathlib 的
  `Ordinal.IsInitial` 一致。
* 定理 5.12：`hartogs X` 定义为不能单射进 `X` 的最小序数；存在性引用第 6 章的引理 6.3
  （`AC.Ch06.hartogs`），其余按正文的第四步。
* 定理 5.13：第 1 条引用 Mathlib，第 2 至 4 条按正文，Cantor–Bernstein 定理用 Mathlib 的
  `Function.Embedding.antisymm`。
* 定义 5.10：阿列夫用 Mathlib 的 `ω_ α`，`omega_eqs` 证明它满足正文的三个等式。定理 5.14 引用 Mathlib。
* 定理 5.15：第一句引用 Mathlib 的 `Cardinal.mul_eq_self`；第二句按正文的论证，其中排在一个元素前面的
  元素组成的集合的大小用 `Cardinal.mul_eq_self` 估计。
* 定义 5.11：可以良序化的集合的基数写成 `(#X).ord`，`ord_card_isLeast` 证明它是与 `X` 等势的最小序数。
  Lean 的每个类型都可以良序化，所以对类型只出现定义 5.11 第 1 条；第 2 条（Scott 技巧）写在 `ZFSet` 中，
  见 `AC.Ch05.Scott`。定理 5.16 按正文的论证。
* 定理 5.17：第 1、3 条的互相推出，按正文的论证；第 1、2 条的互推见 `AC.Ch05.Scott`。
-/

namespace AC.Ch05

universe u

open Ordinal Cardinal

/-! ### 初始序数与 Hartogs 数 -/

/-- 定义 5.9：序数 `κ` 是初始序数，即不与任何比它小的序数等势。序数 `o` 作为集合写成比它小的序数组成的集合 `Set.Iio o`。 -/
def IsInitialOrdinal (κ : Ordinal.{u}) : Prop :=
  ∀ β < κ, IsEmpty (Set.Iio κ ≃ Set.Iio β)

/-- 定理 5.13 至 5.16 的证明用到：`Set.Iio o` 与 `Set.Iio o'` 等势，当且仅当两个序数的基数相同。 -/
private lemma iio_equiv_iff {o o' : Ordinal.{u}} :
    Nonempty (Set.Iio o ≃ Set.Iio o') ↔ o.card = o'.card := by
  rw [← Cardinal.eq, mk_Iio_ordinal, mk_Iio_ordinal, Cardinal.lift_inj]

/-- 定理 5.13 至 5.16 的证明用到：`Set.Iio o` 能单射进 `Set.Iio o'`，当且仅当 `o` 的基数不超过 `o'` 的基数。 -/
private lemma iio_embedding_iff {o o' : Ordinal.{u}} :
    Nonempty (Set.Iio o ↪ Set.Iio o') ↔ o.card ≤ o'.card := by
  rw [← Cardinal.le_def, mk_Iio_ordinal, mk_Iio_ordinal, Cardinal.lift_le]

/-- 定义 5.9 与 Mathlib 的 `Ordinal.IsInitial`（`κ` 的基数对应的最小序数就是 `κ`）一致。 -/
theorem isInitialOrdinal_iff (κ : Ordinal.{u}) : IsInitialOrdinal κ ↔ κ.IsInitial := by
  constructor
  · intro h
    refine le_antisymm (ord_card_le κ) (not_lt.1 fun hlt => ?_)
    exact (h _ hlt).false (Classical.choice (iio_equiv_iff.2 (card_ord κ.card).symm))
  · intro h β hβ
    refine ⟨fun e => ?_⟩
    have := iio_equiv_iff.1 ⟨e⟩
    exact (h.card_lt_card.2 hβ).ne this.symm

/-- 定理 5.12 的 `H`，即 `X` 的 Hartogs 数 `ℵ(X)`：不能单射进 `X` 的最小序数。定理 5.12 证明它就是能单射进 `X` 的序数组成的集合。 -/
noncomputable def hartogs (X : Type u) : Ordinal.{u} :=
  sInf {o : Ordinal.{u} | IsEmpty (Set.Iio o ↪ X)}

/-- 定理 5.12（Hartogs 定理）：能单射进 `X` 的序数恰好是比 `ℵ(X)` 小的序数，即它们组成的集合就是序数 `ℵ(X)`；没有从 `ℵ(X)` 到 `X` 的单射；`ℵ(X)` 是具有这一性质的最小序数。 -/
theorem hartogs_spec (X : Type u) :
    (∀ o : Ordinal.{u}, o < hartogs X ↔ Nonempty (Set.Iio o ↪ X)) ∧
      IsEmpty (Set.Iio (hartogs X) ↪ X) ∧
      ∀ o : Ordinal.{u}, IsEmpty (Set.Iio o ↪ X) → hartogs X ≤ o := by
  -- 不能单射进 `X` 的序数存在，这是引理 6.3。
  have hne : {o : Ordinal.{u} | IsEmpty (Set.Iio o ↪ X)}.Nonempty := AC.Ch06.hartogs X
  have hmem : IsEmpty (Set.Iio (hartogs X) ↪ X) := csInf_mem hne
  have hle : ∀ o : Ordinal.{u}, IsEmpty (Set.Iio o ↪ X) → hartogs X ≤ o :=
    fun o ho => csInf_le' ho
  refine ⟨fun o => ⟨fun h => ?_, fun ⟨f⟩ => ?_⟩, hmem, hle⟩
  · by_contra h'
    exact (not_le.2 h) (hle o (not_nonempty_iff.1 h'))
  · -- 能单射进 `X` 的序数小于 `ℵ(X)`：否则 `ℵ(X) ⊆ o` 也能单射进 `X`。
    by_contra h'
    have hsub : Set.Iio (hartogs X) ⊆ Set.Iio o := Set.Iio_subset_Iio (not_lt.1 h')
    exact hmem.false ((Set.embeddingOfSubset _ _ hsub).trans f)

/-- 定义 5.10 的证明用到：`ℵ(X)` 是 `X` 的基数的后继基数对应的序数。 -/
theorem hartogs_eq_ord_succ (X : Type u) : hartogs X = (Order.succ (Cardinal.mk X)).ord := by
  have key : ∀ o, o < hartogs X ↔ o < (Order.succ (Cardinal.mk X)).ord := fun o => by
    rw [(hartogs_spec X).1 o, lt_ord, Order.lt_succ_iff, ← Cardinal.lift_mk_le', mk_Iio_ordinal,
      Cardinal.lift_lift, Cardinal.lift_le]
  exact le_antisymm (le_of_forall_lt fun o h => (key o).1 h) (le_of_forall_lt fun o h => (key o).2 h)


/-- 定理 5.13 的证明用到：序数 `o` 作为集合是有限集，当且仅当 `o < ω`。 -/
private lemma finite_iio_iff (o : Ordinal.{u}) : Finite (Set.Iio o) ↔ o < ω := by
  rw [← Cardinal.mk_lt_aleph0_iff, mk_Iio_ordinal, ← Cardinal.lift_aleph0.{u + 1, u},
    Cardinal.lift_lt, card_lt_aleph0]

/-- 定理 5.13 第 1 条：每个自然数和 `ω` 都是初始序数；序数作为集合是有限集当且仅当它小于 `ω`。 -/
theorem isInitialOrdinal_nat_omega :
    (∀ n : ℕ, IsInitialOrdinal (n : Ordinal.{u})) ∧ IsInitialOrdinal (ω : Ordinal.{u}) ∧
      ∀ o : Ordinal.{u}, Finite (Set.Iio o) ↔ o < ω :=
  ⟨fun n => (isInitialOrdinal_iff _).2 (isInitial_natCast n),
    (isInitialOrdinal_iff _).2 isInitial_omega0, finite_iio_iff⟩

/-- 定理 5.13 第 2 条：对每个集合 `X`，`ℵ(X)` 是初始序数。 -/
theorem isInitialOrdinal_hartogs (X : Type u) : IsInitialOrdinal (hartogs X) := by
  -- 如果 `ℵ(X)` 与某个 `β < ℵ(X)` 等势，`β` 能单射进 `X`，于是 `ℵ(X)` 也能，矛盾。
  intro β hβ
  refine ⟨fun e => ?_⟩
  obtain ⟨f⟩ := ((hartogs_spec X).1 β).1 hβ
  exact (hartogs_spec X).2.1.false (e.toEmbedding.trans f)

/-- 定理 5.13 第 3 条：`ℵ(κ)` 是大于 `κ` 的最小初始序数。正文假设 `κ` 是初始序数，证明没有用到这一点，这里对每个序数 `κ` 陈述。`κ` 作为与它的元素同一层的集合写成 Mathlib 的 `κ.ToType`，它与 `Set.Iio κ` 序同构。 -/
theorem hartogs_least_initial_gt (κ : Ordinal.{u}) :
    κ < hartogs κ.ToType ∧ IsInitialOrdinal (hartogs κ.ToType) ∧
      ∀ μ, IsInitialOrdinal μ → κ < μ → hartogs κ.ToType ≤ μ := by
  have hspec := hartogs_spec κ.ToType
  refine ⟨(hspec.1 κ).2 ⟨ToType.mk.toEquiv.toEmbedding⟩, isInitialOrdinal_hartogs _,
    fun μ hμ hκμ => not_lt.1 fun hlt => ?_⟩
  -- `μ` 能单射进 `κ`，`κ ⊆ μ`，由 Cantor–Bernstein 定理 `μ ≈ κ`，与 `μ` 是初始序数矛盾。
  obtain ⟨f⟩ := (hspec.1 μ).1 hlt
  obtain ⟨e⟩ := Function.Embedding.antisymm (f.trans ToType.mk.symm.toEquiv.toEmbedding)
    (Set.embeddingOfSubset _ _ (Set.Iio_subset_Iio hκμ.le))
  exact (hμ κ hκμ).false e

/-- 定理 5.13 第 4 条：由初始序数组成的集合的并集是初始序数。集合写成以 `ι` 为指标的一族序数 `f`，它的并集是上确界 `⨆ i, f i`。 -/
theorem isInitialOrdinal_iSup {ι : Type u} (f : ι → Ordinal.{u}) (hf : ∀ i, IsInitialOrdinal (f i)) :
    IsInitialOrdinal (⨆ i, f i) := by
  -- 如果并集 `λ` 与 `β < λ` 等势，`β` 属于某个 `κ = f i`，`κ ⊆ λ` 能单射进 `β ⊆ κ`，由 Cantor–Bernstein 定理 `κ ≈ β`。
  intro β hβ
  refine ⟨fun e => ?_⟩
  obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.1 hβ
  have hsub : Set.Iio (f i) ⊆ Set.Iio (⨆ i, f i) :=
    Set.Iio_subset_Iio (Ordinal.le_iSup f i)
  obtain ⟨e'⟩ := Function.Embedding.antisymm
    ((Set.embeddingOfSubset _ _ hsub).trans e.toEmbedding)
    (Set.embeddingOfSubset _ _ (Set.Iio_subset_Iio hi.le))
  exact (hf i β hi).false e'

/-! ### 阿列夫 -/

/-- 定义 5.10：Mathlib 的 `ω_ α`（无穷初始序数的递增排列）满足正文的三个等式：`ω_0 = ω`，`ω_{α+1} = ℵ(ω_α)`，极限序数 `λ` 处 `ω_λ = ⋃_{β<λ} ω_β`。 -/
theorem omega_eqs :
    ω_ (0 : Ordinal.{u}) = ω ∧ (∀ α : Ordinal.{u}, ω_ (α + 1) = hartogs (ω_ α).ToType) ∧
      ∀ l : Ordinal.{u}, Order.IsSuccLimit l → ω_ l = ⨆ β : Set.Iio l, ω_ β.1 := by
  refine ⟨omega_zero, fun α => ?_, fun l hl => isNormal_omega.apply_of_isSuccLimit hl⟩
  rw [hartogs_eq_ord_succ, mk_toType, card_omega, succ_aleph, ord_aleph]

/-- 定理 5.14 的证明用到：序数作为集合是无穷集，当且仅当它不小于 `ω`。 -/
private lemma infinite_iio_iff (o : Ordinal.{u}) : Infinite (Set.Iio o) ↔ ω ≤ o := by
  rw [← not_finite_iff_infinite, finite_iio_iff, not_lt]

/-- 定理 5.14 第 1 条：每个 `ω_α` 是无穷的初始序数；`α < β` 推出 `ω_α < ω_β`。 -/
theorem omega_infinite_initial :
    (∀ α : Ordinal.{u}, Infinite (Set.Iio (ω_ α)) ∧ IsInitialOrdinal (ω_ α)) ∧
      ∀ α β : Ordinal.{u}, α < β → ω_ α < ω_ β :=
  ⟨fun α => ⟨(infinite_iio_iff _).2 (omega0_le_omega α),
    (isInitialOrdinal_iff _).2 (isInitial_omega α)⟩, fun _ _ h => omega_strictMono h⟩

/-- 定理 5.14 第 2 条：每个无穷的初始序数恰好等于一个 `ω_α`。 -/
theorem exists_unique_omega {κ : Ordinal.{u}} (hinf : Infinite (Set.Iio κ))
    (hκ : IsInitialOrdinal κ) : ∃! α : Ordinal.{u}, ω_ α = κ := by
  obtain ⟨α, hα⟩ := mem_range_omega_iff.2
    ⟨(infinite_iio_iff κ).1 hinf, (isInitialOrdinal_iff κ).1 hκ⟩
  exact ⟨α, hα, fun β hβ => omega_strictMono.injective (hβ.trans hα.symm)⟩


/-! ### 序数与自身的乘积 -/

/-- 定理 5.15 之前的顺序 `◁`：`(γ₁, γ₂) ◁ (δ₁, δ₂)` 当且仅当较大的分量 `max γ₁ γ₂ < max δ₁ δ₂`，或者较大者相同而 `γ₁ < δ₁`，或者较大者和第一个分量都相同而 `γ₂ < δ₂`。 -/
def squareLt (κ : Ordinal.{u}) (p q : Set.Iio κ × Set.Iio κ) : Prop :=
  max p.1 p.2 < max q.1 q.2 ∨
    (max p.1 p.2 = max q.1 q.2 ∧ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

/-- 定理 5.15 的证明用到：`◁` 是 `(较大者, 第一个分量, 第二个分量)` 的字典序。 -/
private lemma squareLt_iff (κ : Ordinal.{u}) (p q : Set.Iio κ × Set.Iio κ) :
    squareLt κ p q ↔ toLex (max p.1 p.2, toLex (p.1, p.2)) < toLex (max q.1 q.2, toLex (q.1, q.2)) := by
  simp only [squareLt, Prod.Lex.toLex_lt_toLex]

/-- 定理 5.15 之前：`◁` 是良序。它是字典序沿单射 `p ↦ (max p.1 p.2, p.1, p.2)` 拉回的关系。 -/
instance squareLt_isWellOrder (κ : Ordinal.{u}) : IsWellOrder _ (squareLt κ) := by
  have h := AC.Ch03.isWellOrder_of_injective
    ((· < ·) : Lex (Set.Iio κ × Lex (Set.Iio κ × Set.Iio κ)) → _ → Prop)
    (fun p : Set.Iio κ × Set.Iio κ => toLex (max p.1 p.2, toLex (p.1, p.2))) (fun p q h => by
      have h' := congrArg (fun x => (ofLex x).2) h
      simp only [ofLex_toLex] at h'
      exact Prod.ext (congrArg Prod.fst h') (congrArg Prod.snd h'))
  have e : squareLt κ = fun p q =>
      toLex (max p.1 p.2, toLex (p.1, p.2)) < toLex (max q.1 q.2, toLex (q.1, q.2)) := by
    funext p q
    exact propext (squareLt_iff κ p q)
  rw [e]
  exact h

/-- 定理 5.15 第一句：对每个无穷序数 `β`，`β × β ≈ β`。 -/
theorem iio_prod_self_equiv {β : Ordinal.{u}} (hβ : Infinite (Set.Iio β)) :
    Nonempty (Set.Iio β × Set.Iio β ≃ Set.Iio β) := by
  rw [← Cardinal.eq, Cardinal.mk_prod, Cardinal.lift_id,
    Cardinal.mul_eq_self (Cardinal.infinite_iff.1 hβ)]


/-- 定理 5.15 第二句：对每个无穷的初始序数 `κ`，`(κ × κ, ◁)` 的序型是 `κ`，即 `(κ × κ, ◁) ≅ (κ, ∈)`。 -/
theorem squareLt_iso {κ : Ordinal.{u}} (hinf : Infinite (Set.Iio κ)) (hκ : IsInitialOrdinal κ) :
    Nonempty (squareLt κ ≃r ((· < ·) : Set.Iio κ → Set.Iio κ → Prop)) := by
  have hω : ω ≤ κ := (infinite_iio_iff κ).1 hinf
  have hκ' : κ.IsInitial := (isInitialOrdinal_iff κ).1 hκ
  have hcard : ℵ₀ ≤ κ.card := card_omega0 ▸ card_le_card hω
  -- 无穷的初始序数是极限序数。
  have hlim : Order.IsSuccLimit κ := hκ'.ord_card ▸ isSuccLimit_ord hcard
  apply Ordinal.type_eq.1
  apply le_antisymm
  · -- 设序型 `θ` 大于 `κ`，`g(κ) = p`：排在 `p` 前面的元素与 `κ` 等势，却都属于 `n × n`，`n < κ`。
    by_contra hlt
    obtain ⟨p, hp⟩ := Ordinal.typein_surj (squareLt κ) (not_le.1 hlt)
    set n := Order.succ (max p.1 p.2).1 with hn_def
    have hn : n < κ := hlim.succ_lt (max p.1 p.2).2
    have hle : ∀ y : Set.Iio κ × Set.Iio κ, squareLt κ y p →
        y.1.1 < n ∧ y.2.1 < n := by
      intro y hy
      have h : max y.1 y.2 ≤ max p.1 p.2 := by
        rcases hy with h | ⟨h, -⟩
        · exact h.le
        · exact h.le
      exact ⟨Order.lt_succ_iff.2 (Subtype.coe_le_coe.2 ((le_max_left _ _).trans h)),
        Order.lt_succ_iff.2 (Subtype.coe_le_coe.2 ((le_max_right _ _).trans h))⟩
    let j : {y // squareLt κ y p} → Set.Iio n × Set.Iio n := fun y =>
      (⟨y.1.1.1, (hle y.1 y.2).1⟩, ⟨y.1.2.1, (hle y.1 y.2).2⟩)
    have hj : Function.Injective j := by
      intro y y' h
      simp only [j, Prod.mk.injEq] at h
      have h1 : y.1.1.1 = y'.1.1.1 := congrArg (fun x : Set.Iio n => x.1) h.1
      have h2 : y.1.2.1 = y'.1.2.1 := congrArg (fun x : Set.Iio n => x.1) h.2
      exact Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
    have h1 : Cardinal.mk {y // squareLt κ y p} ≤ Cardinal.lift.{u + 1} (n.card * n.card) := by
      have := Cardinal.mk_le_of_injective hj
      rwa [Cardinal.mk_prod, Cardinal.lift_id, mk_Iio_ordinal, ← Cardinal.lift_mul] at this
    have h2 : Cardinal.mk {y // squareLt κ y p} = Cardinal.lift.{u + 1} κ.card := by
      rw [← Ordinal.card_typein, hp, type_lt_Iio, Ordinal.lift_card]
    have h3 : n.card * n.card < κ.card := by
      by_cases hfin : n.card < ℵ₀
      · exact (Cardinal.mul_lt_aleph0 hfin hfin).trans_le hcard
      · rw [Cardinal.mul_eq_self (not_lt.1 hfin)]
        exact hκ'.card_lt_card.2 hn
    have := h2 ▸ h1
    exact (Cardinal.lift_lt.2 h3).not_ge this
  · -- `δ ↦ (0, δ)` 从 `κ` 严格递增地映到 `(κ × κ, ◁)`，所以序型至少是 `κ`。
    have hpos : (0 : Ordinal.{u}) < κ := omega0_pos.trans_le hω
    let z : Set.Iio κ := ⟨0, hpos⟩
    have hz : ∀ a : Set.Iio κ, max z a = a := fun a => max_eq_right (Subtype.mk_le_mk.2 zero_le)
    refine (RelEmbedding.ofMonotone (fun δ : Set.Iio κ => (z, δ)) fun a b h => ?_).ordinal_type_le
    left
    simpa only [hz] using h

/-- 定理 5.15 的"特别地"：`ω_α × ω_α ≈ ω_α`，并且 `(ω_α × ω_α, ◁)` 的序型是 `ω_α`。 -/
theorem omega_prod_self (α : Ordinal.{u}) :
    Nonempty (Set.Iio (ω_ α) × Set.Iio (ω_ α) ≃ Set.Iio (ω_ α)) ∧
      Nonempty (squareLt (ω_ α) ≃r ((· < ·) : Set.Iio (ω_ α) → Set.Iio (ω_ α) → Prop)) :=
  ⟨iio_prod_self_equiv (omega_infinite_initial.1 α).1,
    squareLt_iso (omega_infinite_initial.1 α).1 (omega_infinite_initial.1 α).2⟩


/-! ### 基数 -/

/-- 定义 5.11 第 1 条：可以良序化的集合 `X` 的基数 `|X|` 是与 `X` 等势的最小序数。Lean 中写成 `(#X).ord`，即 Mathlib 的基数 `#X` 对应的最小序数；这里证明它就是与 `X` 等势的最小序数。 -/
theorem ord_card_isLeast (X : Type u) :
    IsLeast {o : Ordinal.{u} | Nonempty (X ≃ Set.Iio o)} (Cardinal.mk X).ord := by
  have key : ∀ o : Ordinal.{u}, Nonempty (X ≃ Set.Iio o) ↔ o.card = Cardinal.mk X := fun o => by
    rw [← Cardinal.lift_mk_eq', mk_Iio_ordinal, Cardinal.lift_lift, Cardinal.lift_inj, eq_comm]
  exact ⟨(key _).2 (card_ord _), fun o ho => (key o).1 ho ▸ ord_card_le o⟩

/-- 定理 5.16 第 1 条：`|X| = |Y|` 当且仅当 `X ≈ Y`。 -/
theorem ord_card_eq_iff (X Y : Type u) :
    (Cardinal.mk X).ord = (Cardinal.mk Y).ord ↔ Nonempty (X ≃ Y) := by
  constructor
  · -- `X ≈ |X| = |Y| ≈ Y`。
    intro h
    obtain ⟨e⟩ := (ord_card_isLeast X).1
    obtain ⟨e'⟩ := (ord_card_isLeast Y).1
    rw [h] at e
    exact ⟨e.trans e'.symm⟩
  · -- 与 `X` 等势的序数就是与 `Y` 等势的序数，最小的相同。
    rintro ⟨e⟩
    have hset : {o : Ordinal.{u} | Nonempty (X ≃ Set.Iio o)} =
        {o : Ordinal.{u} | Nonempty (Y ≃ Set.Iio o)} := by
      ext o
      exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩
    exact (ord_card_isLeast X).unique (hset ▸ ord_card_isLeast Y)

/-- 定理 5.16 第 2 条：`|X|` 是初始序数；`X` 是有限集时 `|X|` 是与 `X` 等势的自然数，`X` 是无穷集时 `|X|` 是阿列夫；特别地 `|ℕ| = ℵ₀`。正文假设 `X` 可以良序化，Lean 的每个类型都可以良序化，这里不写这个假设。 -/
theorem ord_card_initial (X : Type u) :
    IsInitialOrdinal (Cardinal.mk X).ord ∧
      (Finite X → ∃ n : ℕ, Nonempty (X ≃ Fin n) ∧ (Cardinal.mk X).ord = n) ∧
      (Infinite X → ∃ α : Ordinal.{u}, (Cardinal.mk X).ord = ω_ α) ∧
      (Cardinal.mk ℕ).ord = ω := by
  obtain ⟨hmem, hleast⟩ := ord_card_isLeast X
  obtain ⟨e⟩ := hmem
  -- `|X|` 与比它小的 `β` 等势时 `X ≈ β`，与最小性矛盾。
  have hinit : IsInitialOrdinal (Cardinal.mk X).ord := fun β hβ =>
    ⟨fun e' => (not_le.2 hβ) (hleast ⟨e.trans e'⟩)⟩
  refine ⟨hinit, fun hfin => ?_, fun hinf => ?_, ?_⟩
  · obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin X
    refine ⟨n, ⟨f⟩, ?_⟩
    rw [Cardinal.mk_eq_nat_iff.2 ⟨f⟩, Cardinal.ord_natCast]
  · have : Infinite (Set.Iio (Cardinal.mk X).ord) := e.infinite_iff.1 hinf
    obtain ⟨α, hα, -⟩ := exists_unique_omega this hinit
    exact ⟨α, hα.symm⟩
  · rw [Cardinal.mk_nat, Cardinal.ord_aleph0]

/-- 定理 5.16 第 3 条：存在从 `X` 到 `Y` 的单射，当且仅当作为序数 `|X| ≤ |Y|`。正文假设 `X`、`Y` 可以良序化，理由同第 2 条。 -/
theorem embedding_iff_ord_card_le (X Y : Type u) :
    Nonempty (X ↪ Y) ↔ (Cardinal.mk X).ord ≤ (Cardinal.mk Y).ord := by
  obtain ⟨e⟩ := (ord_card_isLeast X).1
  obtain ⟨e'⟩ := (ord_card_isLeast Y).1
  constructor
  · -- 单射给出从 `κ` 到 `λ` 的单射；`λ < κ` 时由 Cantor–Bernstein 定理 `κ ≈ λ`，与 `κ` 是初始序数矛盾。
    rintro ⟨f⟩
    refine not_lt.1 fun hlt => ?_
    obtain ⟨g⟩ := Function.Embedding.antisymm (e.symm.toEmbedding.trans (f.trans e'.toEmbedding))
      (Set.embeddingOfSubset _ _ (Set.Iio_subset_Iio hlt.le))
    exact ((ord_card_initial X).1 _ hlt).false g
  · -- `X ≈ κ ⊆ λ ≈ Y`。
    intro hle
    exact ⟨e.toEmbedding.trans ((Set.embeddingOfSubset _ _ (Set.Iio_subset_Iio hle)).trans
      e'.symm.toEmbedding)⟩

/-- 定理 5.17：第 1 条（每个集合都可以良序化）推出第 3 条（每个无穷集都与某个 `ω_α` 等势）。 -/
theorem omega_equiv_of_wellOrdering : AC.WellOrderingTheorem.{u} →
    ∀ X : Type u, Infinite X → ∃ α : Ordinal.{u}, Nonempty (X ≃ Set.Iio (ω_ α)) := by
  intro hW X hX
  obtain ⟨r, hr⟩ := hW X
  -- `X` 与它的序型 `θ` 等势；与 `θ` 等势的最小序数 `κ` 是无穷的初始序数，由定理 5.14 是某个 `ω_α`。
  have e1 : X ≃ Set.Iio (Ordinal.type r) := (Ordinal.enum r).symm.toEquiv
  have hκ : IsInitialOrdinal (Ordinal.type r).card.ord := (isInitialOrdinal_iff _).2 (isInitial_ord _)
  obtain ⟨e2⟩ := iio_equiv_iff.2 (card_ord (Ordinal.type r).card)
  have hinf : Infinite (Set.Iio (Ordinal.type r).card.ord) := (e1.trans e2.symm).infinite_iff.1 hX
  obtain ⟨α, hα, -⟩ := exists_unique_omega hinf hκ
  rw [← hα] at e2
  exact ⟨α, ⟨e1.trans e2.symm⟩⟩

/-- 定理 5.17：第 3 条推出第 1 条。无穷集沿双射从 `ω_α` 搬来良序，有限集与自然数等势，也可以良序化。 -/
theorem wellOrdering_of_omega_equiv :
    (∀ X : Type u, Infinite X → ∃ α : Ordinal.{u}, Nonempty (X ≃ Set.Iio (ω_ α))) →
      AC.WellOrderingTheorem.{u} := by
  intro h X
  by_cases hX : Finite X
  · exact AC.Ch03.wellOrderable_of_finite
  · obtain ⟨α, ⟨e⟩⟩ := h X (not_finite_iff_infinite.1 hX)
    have : IsWellOrder (Set.Iio (ω_ α)) (· < ·) := isWellOrder_lt
    exact ⟨_, AC.Ch03.isWellOrder_of_injective (· < ·) e e.injective⟩

end AC.Ch05
