import AC.Ch33.ProductFrame

/-!
# 乘积 locale：Tychonoff 定理、点、不退化（定理 33.1、命题 33.1、定理 33.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

Mathlib 有框架、框架同态、locale 的范畴和点的函子，没有框架的余积，也没有由生成元和关系
给出框架的构造。乘积框架在这里由正文所说的性质刻画（`IsFrameCoproduct`）：陈述对具有这个
性质的任何框架 `P` 成立。`AC.Ch33.ProductFrame` 构造了一个具有这个性质的框架，所以这些陈述
不是空的。

* 定理 33.1：`LocaleTychonoff`，只有陈述。
* 命题 33.1 第 1 条：`points_prod_bijective`，照正文由"恰好一个"得到，所用的框架 `M` 是 `Prop`，
  所以性质只要求对 `Type` 中的框架成立。
* 命题 33.1 第 2 条：`principalPoint`、`point_set_iff` 和 `points_prod_set`。
* 定理 33.2：`productLocaleNondegenerate`，由 `AC.Ch33.ProductFrame` 的
  `prodFrame_bot_ne_top` 得到。
-/

namespace AC.Ch33

universe u v w

open Order

/-- 定理 33.1（locale 的 Tychonoff 定理）：一族紧 locale 的乘积 locale 是紧的。乘积框架 `P`
连同 `inj i` 具有定义 33.5 的性质。 -/
def LocaleTychonoff : Prop :=
  ∀ (ι : Type u) (L : ι → Type u) [∀ i, Frame (L i)] (P : Type u) [Frame P]
    (inj : ∀ i, FrameHom (L i) P), IsFrameCoproduct.{u} L P inj →
      (∀ i, IsCompactElement (⊤ : L i)) → IsCompactElement (⊤ : P)

/-- 命题 33.1 第 1 条：设 `P` 连同 `inj i` 是乘积框架（性质对 `Type` 中的框架成立，`Prop` 在其中）。
则 `p ↦ (p ∘ inj i)ᵢ` 是从 `pt(P)` 到 `∏ᵢ pt(Lᵢ)` 的双射：单射来自"恰有一个"中的唯一性，
满射来自存在性。 -/
theorem points_prod_bijective {ι : Type u} {L : ι → Type v} [∀ i, Frame (L i)] {P : Type w}
    [Frame P] {inj : ∀ i, FrameHom (L i) P} (hP : IsFrameCoproduct.{0} L P inj) :
    Function.Bijective (fun (p : Locale.PT P) (i : ι) => p.comp (inj i)) := by
  constructor
  · -- 两个点在每个生成元 `inj i u` 上取值相同，由唯一性相等。
    intro p q hpq
    obtain ⟨h, -, huniq⟩ := hP Prop (fun i => p.comp (inj i))
    exact (huniq p fun _ => rfl).trans (huniq q fun i => (congrFun hpq i).symm).symm
  · -- 给定每个 `i` 的点 `g i`，由性质恰有一个点 `h` 使 `h ∘ inj i = g i`。
    intro g
    obtain ⟨h, hh, -⟩ := hP Prop g
    exact ⟨h, funext hh⟩

/-- 命题 33.1 第 2 条：`x ∈ X` 给出 `𝒫(X)` 的点 `{A ⊆ X : x ∈ A}`。 -/
def principalPoint {X : Type u} (x : X) : Locale.PT (Set X) where
  toFun A := x ∈ A
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' S := by simp [Prop.exists]

/-- 命题 33.1 第 2 条：`x` 给出的点在 `A` 处为真，当且仅当 `x ∈ A`。 -/
@[simp] theorem principalPoint_apply {X : Type u} (x : X) (A : Set X) : principalPoint x A ↔ x ∈ A :=
  Iff.rfl

/-- 命题 33.1 第 2 条：`𝒫(X)` 的完全素滤子恰好是 `{A ⊆ X : x ∈ A}`。`X = ⋃ₓ {x}` 属于 `p`，
所以有 `x` 使 `{x} ∈ p`；`{x} ∩ {y} = ∅` 说明这样的 `x` 唯一；`A` 属于 `p` 当且仅当 `x ∈ A`。 -/
theorem point_set_iff {X : Type u} (p : Locale.PT (Set X)) : ∃! x : X, ∀ A, p A ↔ x ∈ A := by
  have huniv : p (sSup (Set.range fun x : X => ({x} : Set X))) := by
    have : sSup (Set.range fun x : X => ({x} : Set X)) = ⊤ := by
      ext y
      simp
    rw [this, map_top]
    trivial
  rw [map_sSup] at huniv
  obtain ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, hx⟩ := huniv
  have hmono : Monotone p := OrderHomClass.mono p
  refine ⟨x, fun A => ⟨fun hA => ?_, fun hxA => hmono (Set.singleton_subset_iff.2 hxA) hx⟩,
    fun y hy => ((hy {x}).1 hx)⟩
  -- `x ∉ A` 时 `A ∩ {x} = ∅`，不属于 `p`。
  by_contra hxA
  have hAx : A ⊓ {x} = ⊥ := by
    ext y
    simp only [Set.inf_eq_inter, Set.mem_inter_iff, Set.mem_singleton_iff, Set.bot_eq_empty,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro hy rfl
    exact hxA hy
  have h : p (A ⊓ {x}) := by
    rw [map_inf]
    exact ⟨hA, hx⟩
  rw [hAx, map_bot] at h
  exact h

/-- 命题 33.1 第 2 条：设 `P` 连同 `inj i` 是集合 `X i`（以 `𝒫(X i)` 为框架）的乘积框架。
则 `P` 的点与选择函数一一对应：对应关系是"对每个 `i` 和 `A ⊆ X i`，`p (inj i A)` 当且仅当
`f i ∈ A`"，每个选择函数 `f` 恰对应一个点，每个点恰对应一个选择函数。 -/
theorem points_prod_set {I : Type u} {X : I → Type v} {P : Type w} [Frame P]
    {inj : ∀ i, FrameHom (Set (X i)) P} (hP : IsFrameCoproduct.{0} (fun i => Set (X i)) P inj) :
    (∀ f : (∀ i, X i), ∃! p : Locale.PT P, ∀ i A, p (inj i A) ↔ f i ∈ A) ∧
      (∀ p : Locale.PT P, ∃! f : (∀ i, X i), ∀ i A, p (inj i A) ↔ f i ∈ A) := by
  have hbij := points_prod_bijective hP
  -- `p` 与 `f` 对应，即每个 `p ∘ inj i` 是 `f i` 给出的点。
  have hiff : ∀ (p : Locale.PT P) (f : ∀ i, X i),
      (∀ i A, p (inj i A) ↔ f i ∈ A) ↔ (fun i => p.comp (inj i)) = fun i => principalPoint (f i) := by
    intro p f
    constructor
    · intro h
      funext i
      ext A
      exact h i A
    · intro h i A
      have := DFunLike.congr_fun (congrFun h i) A
      simpa using this
  constructor
  · intro f
    obtain ⟨p, hp⟩ := hbij.2 fun i => principalPoint (f i)
    refine ⟨p, (hiff p f).2 hp, fun q hq => hbij.1 ?_⟩
    exact ((hiff q f).1 hq).trans hp.symm
  · intro p
    -- 每个 `p ∘ inj i` 是 `𝒫(X i)` 的点，恰好来自一个 `x`。在 ZF 中 `f i` 是这个唯一的 `x`，
    -- 由公式确定；Lean 中把它取成函数用 `Exists.choose`。
    have hx := fun i => point_set_iff (p.comp (inj i))
    refine ⟨fun i => (hx i).exists.choose, fun i A => (hx i).exists.choose_spec A, ?_⟩
    intro g hg
    funext i
    exact (hx i).unique (fun A => hg i A) ((hx i).exists.choose_spec)

/-- 定理 33.2：一族非空集合 `X i`（以 `𝒫(X i)` 为框架）的乘积框架中 `0 ≠ 1`。 -/
def ProductLocaleNondegenerate : Prop :=
  ∀ (I : Type u) (X : I → Type u), (∀ i, Nonempty (X i)) →
    ∀ (P : Type u) [Frame P] (inj : ∀ i, FrameHom (Set (X i)) P),
      IsFrameCoproduct.{u} (fun i => Set (X i)) P inj → (⊥ : P) ≠ ⊤

/-- 定理 33.2：一族非空集合的乘积框架中 `0 ≠ 1`。在 `ProdFrame` 中，最小元由至少有一个坐标是空集
的族组成（`prodFrame_bot_ne_top`）；`P` 具有乘积框架的性质，所以有框架同态 `P → ProdFrame`，
它把 `0`、`1` 送到 `0`、`1`。 -/
theorem productLocaleNondegenerate : ProductLocaleNondegenerate.{u} := by
  intro I X hX P _ inj hP
  obtain ⟨h, -, -⟩ := hP (ProdFrame fun i => Set (X i)) (prodInj _)
  intro hbt
  refine prodFrame_bot_ne_top (L := fun i => Set (X i)) (fun i => ?_) ?_
  · have := hX i
    exact Set.empty_ne_univ
  · rw [← map_bot h, hbt, map_top]

end AC.Ch33
