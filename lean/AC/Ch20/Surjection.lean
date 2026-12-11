import AC.Defs
import AC.Ch03
import AC.Ch05.Cardinals
import AC.Ch20.Hartogs

/-!
# 用满射比较大小（定义 20.1，定理 20.5、20.7）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

`|X| ≤* |Y|` 写成 `SurjLE X Y`：`X` 为空（`IsEmpty X`），或者存在从 `Y` 到 `X` 的满射。两个集合
可以在不同的层。

* 定理 20.5：按正文。第 1 条中"唯一满足 `j(x) = y` 的 `x`"由 `Exists.choose` 取成 Lean 的函数，
  第 4 条中的最小元由 Mathlib 的 `WellFounded.min` 取出，两者都经过 `Classical.choice`；
  正文中它们由公式确定。
* 定理 20.7：正方向以第 6 章的 `AC.CardinalComparability` 为假设，即定理 6.4 的结论，再用定理 20.5
  第 1 条。反方向按正文：`κ = ℵ(𝒫(X))` 写成与 `X` 同在一层的良序集 `κ.ToType`，与定理 6.4 的
  反方向（`AC.Ch06.wellOrdering_of_comparability`）相同；最后一步是定理 6.1 的反方向，这里在库
  `AC` 中重写为 `ac_of_wellOrdering`：每个 `S i` 取最小元。
-/

namespace AC.Ch20

universe u v w

/-- 定义 20.1（满射比较）：`|X| ≤* |Y|`，即 `X = ∅`，或者存在从 `Y` 到 `X` 的满射。 -/
def SurjLE (X : Type u) (Y : Type v) : Prop := IsEmpty X ∨ ∃ s : Y → X, Function.Surjective s

/-- 定理 20.5 第 1 条：`|X| ≤ |Y|` 推出 `|X| ≤* |Y|`。`y ∈ j[X]` 时 `s(y)` 是唯一满足 `j(x) = y` 的
`x`，否则 `s(y) = x₀`。 -/
theorem surjLE_of_embedding {X : Type u} {Y : Type v} (h : Nonempty (X ↪ Y)) : SurjLE X Y := by
  obtain ⟨j⟩ := h
  rcases isEmpty_or_nonempty X with hX | hne
  · exact Or.inl hX
  · obtain ⟨x₀⟩ := hne
    classical
    let s : Y → X := fun y => if hy : ∃ x, j x = y then hy.choose else x₀
    refine Or.inr ⟨s, fun x => ⟨j x, ?_⟩⟩
    -- `s(j(x)) = x`。
    have hx : ∃ x', j x' = j x := ⟨x, rfl⟩
    simp only [s, dite_eq_left hx]
    exact j.injective hx.choose_spec

/-- 定理 20.5 第 2 条：`|X| ≤* |X|`；`|X| ≤* |Y|` 和 `|Y| ≤* |Z|` 推出 `|X| ≤* |Z|`。
恒等函数是满射，两个满射的复合是满射。 -/
theorem surjLE_refl_trans (X : Type u) (Y : Type v) (Z : Type w) :
    SurjLE X X ∧ (SurjLE X Y → SurjLE Y Z → SurjLE X Z) := by
  refine ⟨Or.inr ⟨id, Function.surjective_id⟩, fun h1 h2 => ?_⟩
  rcases h1 with hX | ⟨s, hs⟩
  · exact Or.inl hX
  · rcases h2 with hY | ⟨t, ht⟩
    · -- `Y = ∅`：`X` 的每个元素是 `s` 的值，所以 `X` 也是空集。
      exact Or.inl ⟨fun x => by
        obtain ⟨y, _⟩ := hs x
        exact hY.false y⟩
    · exact Or.inr ⟨s ∘ t, hs.comp ht⟩

/-- 定理 20.5 第 3 条：`|X| ≤* |Y|` 推出 `|𝒫(X)| ≤ |𝒫(Y)|`。`A ↦ s⁻¹[A]` 是单射，因为
`s[s⁻¹[A]] = A`：`X` 的每个点都是某个 `s(y)`。 -/
theorem powerset_embedding_of_surjLE {X : Type u} {Y : Type v} (h : SurjLE X Y) :
    Nonempty (Set X ↪ Set Y) := by
  rcases h with hX | ⟨s, hs⟩
  · -- `X = ∅`：`𝒫(X)` 只有一个元素。
    refine ⟨⟨fun _ => ∅, fun A B _ => Set.ext fun x => (hX.false x).elim⟩⟩
  · refine ⟨⟨fun A => s ⁻¹' A, fun A B hAB => Set.ext fun x => ?_⟩⟩
    -- `x = s(y)`；`y ∈ s⁻¹[A]` 当且仅当 `y ∈ s⁻¹[B]`，所以 `x ∈ A` 当且仅当 `x ∈ B`。
    obtain ⟨y, rfl⟩ := hs x
    show y ∈ s ⁻¹' A ↔ y ∈ s ⁻¹' B
    rw [show s ⁻¹' A = s ⁻¹' B from hAB]

/-- 定理 20.5 第 4 条：如果 `Y` 可以良序化，那么 `|X| ≤* |Y|` 推出 `|X| ≤ |Y|`。`t(x)` 是
`s⁻¹[{x}]` 的最小元，`s(t(x)) = x`，所以 `t` 是单射。 -/
theorem embedding_of_surjLE {X : Type u} {Y : Type v} (hY : Ch03.WellOrderable Y)
    (h : SurjLE X Y) : Nonempty (X ↪ Y) := by
  rcases h with hX | ⟨s, hs⟩
  · exact ⟨⟨fun x => (hX.false x).elim, fun x => (hX.false x).elim⟩⟩
  · obtain ⟨r, hr⟩ := hY
    let t : X → Y := fun x => hr.wf.min (s ⁻¹' {x}) (hs x)
    have ht : ∀ x, s (t x) = x := fun x => hr.wf.min_mem (s ⁻¹' {x}) (hs x)
    exact ⟨⟨t, fun x x' hxx' => by rw [← ht x, ← ht x', hxx']⟩⟩

/-! ## 定理 20.7 -/

/-- 定理 20.7 的命题：任意两个集合 `X`、`Y` 满足 `|X| ≤* |Y|` 或者 `|Y| ≤* |X|`。 -/
def SurjComparability : Prop := ∀ (X Y : Type u), SurjLE X Y ∨ SurjLE Y X

/-- 定理 20.7：设任意两个集合可以用单射比较（定理 6.4 的结论），则任意两个集合可以用满射比较。 -/
theorem surjComparability_of_comparability :
    CardinalComparability.{u} → SurjComparability.{u} :=
  fun h X Y => (h X Y).imp surjLE_of_embedding surjLE_of_embedding

/-- 定理 20.7 反方向：设任意两个集合可以用满射比较，则每个集合都可以良序化。 -/
theorem wellOrdering_of_surjComparability :
    SurjComparability.{u} → WellOrderingTheorem.{u} := by
  intro h X
  -- `κ = ℵ(𝒫(X))`，作为与 `X` 同在一层的良序集写成 `κ.ToType`。
  let κ := Ch05.hartogs (Set X)
  have hspec := Ch05.hartogs_spec (Set X)
  -- 空集能单射进任何集合，所以 `κ ≠ 0`。
  have hκ : (0 : Ordinal.{u}) < κ := (hspec.1 0).2
    ⟨⟨fun o => (not_lt_of_ge zero_le (Set.mem_Iio.1 o.2)).elim,
      fun o => (not_lt_of_ge zero_le (Set.mem_Iio.1 o.2)).elim⟩⟩
  -- `|κ| ≤* |X|` 不成立。
  have hnot : ¬ SurjLE κ.ToType X := by
    rintro (hE | ⟨s, hs⟩)
    · exact hE.false (Ordinal.ToType.mk ⟨0, hκ⟩)
    · -- 各个 `s⁻¹[{β}]` 非空并且两两不相交，`β ↦ s⁻¹[{β}]` 是从 `κ` 到 `𝒫(X)` 的单射。
      have hinj : Function.Injective fun β : κ.ToType => s ⁻¹' {β} := by
        intro β β' hββ'
        obtain ⟨x, hx⟩ := hs β
        have hx' : x ∈ s ⁻¹' {β'} := by
          rw [← show s ⁻¹' {β} = s ⁻¹' {β'} from hββ']
          exact hx
        exact hx.symm.trans hx'
      exact hspec.2.1.false
        (Ordinal.ToType.mk.toEquiv.toEmbedding.trans ⟨fun β => s ⁻¹' {β}, hinj⟩)
  -- 由假设，`|X| ≤* |κ|`；`κ` 是良序集，由定理 20.5 第 4 条，`|X| ≤ |κ|`。
  have hXκ : SurjLE X κ.ToType := (h X κ.ToType).resolve_right hnot
  obtain ⟨j⟩ := embedding_of_surjLE ⟨(· < ·), isWellOrder_lt⟩ hXκ
  -- 由定理 20.1 第 2 条，`X` 可以良序化。
  exact wellOrderable_of_embedding_ordinal ⟨j.trans Ordinal.ToType.mk.symm.toEquiv.toEmbedding⟩

/-- 定理 6.1 的反方向在库 `AC` 中的写法，供定理 20.7 反方向使用：设每个集合都可以良序化，则选择
公理成立。在 `α` 的良序下取 `S i` 的最小元。 -/
theorem ac_of_wellOrdering : WellOrderingTheorem.{u} → AxiomOfChoice.{u} := by
  intro hW I α S hS
  obtain ⟨r, hr⟩ := hW α
  exact ⟨fun i => hr.wf.min (S i) (hS i), fun i => hr.wf.min_mem (S i) (hS i)⟩

/-- 定理 20.7 反方向：设任意两个集合可以用满射比较，则选择公理成立。由
`wellOrdering_of_surjComparability` 和定理 6.1 的反方向。 -/
theorem ac_of_surjComparability : SurjComparability.{u} → AxiomOfChoice.{u} :=
  fun h => ac_of_wellOrdering (wellOrdering_of_surjComparability h)

end AC.Ch20
