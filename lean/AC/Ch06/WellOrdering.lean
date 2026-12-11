import Mathlib.SetTheory.Cardinal.Order
import AC.Ch06.Lemmas

/-!
# 良序定理（定理 6.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* `wellOrdering_of_ac` 按正文中 Zermelo 的证明：取定一个选择函数 `f`，沿 Hartogs 数
  （引理 6.3）用超限递归（引理 6.1）逐个取元素。正文中的 `∞` 写成 `none`，
  取出的元素 `x` 写成 `some x`。
* `wellOrdering` 引用 Mathlib 的 `WellOrderingRel`。Mathlib 的路线与书中不同：
  它先用 Zorn 引理证明任意两个类型之间有单射，由此得到基数的良序，再把 `α`
  单射进基数类，拉回基数上的 `<`。

反方向（良序定理推出选择公理）在库 `ACStrict` 中，见 `ACStrict.ac_of_wellOrdering`。
-/

namespace AC.Ch06

universe u

/-- 定理 6.1（正文的证明）：设选择公理成立，则每个集合 `α` 上都有良序。 -/
theorem wellOrdering_of_ac : AxiomOfChoice.{u} → WellOrderingTheorem.{u} := by
  intro hAC α
  classical
  -- 由选择公理，取 `α` 的全体非空子集上的选择函数 `f`：`f A ∈ A`。
  obtain ⟨f, hf⟩ := hAC (fun A : {A : Set α // A.Nonempty} => A.1) (fun A => A.2)
  -- 引理 6.3：序数 `o` 不能单射进 `α`。递归沿与 `o` 序同构的良序集 `o.ToType` 进行。
  obtain ⟨o, ho⟩ := hartogs_toType α
  -- 引理 6.1：沿 `o.ToType` 递归定义 `x`。`α` 中不等于此前任何值的元素组成的集合非空时，
  -- `x a` 是 `f` 在这个集合上的值；否则 `x a` 是 `none`，即正文中的 `∞`。
  obtain ⟨x, hx, -⟩ := transfinite_recursion (C := fun _ : o.ToType => Option α) wellFounded_lt
    (fun a IH =>
      if h : {y : α | ∀ b (hb : b < a), IH b hb ≠ some y}.Nonempty then some (f ⟨_, h⟩) else none)
  -- `rest a` 是 `X ∖ {x_b : b < a}`。
  let rest : o.ToType → Set α := fun a => {y | ∀ b, b < a → x b ≠ some y}
  have hxa : ∀ a, x a = if h : (rest a).Nonempty then some (f ⟨rest a, h⟩) else none := hx
  -- 第一步：设 `a < a'` 并且 `x a' = some z`。则 `x a ≠ none`，并且 `x a ≠ x a'`。
  have step1 : ∀ a a' z, a < a' → x a' = some z → x a ≠ none ∧ x a ≠ some z := by
    intro a a' z haa' hz
    by_cases h : (rest a').Nonempty
    · rw [hxa a', dite_eq_left h] at hz
      -- `z` 取自 `rest a'`，所以它不等于任何更早的值。
      have hzr : z ∈ rest a' := Option.some.inj hz ▸ hf ⟨rest a', h⟩
      refine ⟨fun hnone => ?_, hzr a haa'⟩
      -- 若 `x a = none`，则 `rest a` 是空集，更小的 `rest a'` 也是空集，矛盾。
      by_cases h' : (rest a).Nonempty
      · rw [hxa a, dite_eq_left h'] at hnone
        cases hnone
      · exact h' ⟨z, fun b hb => hzr b (hb.trans haa')⟩
    · rw [hxa a', dite_eq_right h] at hz
      cases hz
  -- 第二步：存在 `a` 使 `x a = none`。否则由第一步，`a ↦ x a` 是从 `o.ToType` 到 `α` 的单射，
  -- 与引理 6.3 矛盾。
  have step2 : ∃ a, x a = none := by
    by_contra hne
    push Not at hne
    have hsome : ∀ a, (x a).isSome := fun a => Option.ne_none_iff_isSome.1 (hne a)
    let g : o.ToType → α := fun a => (x a).get (hsome a)
    have hgx : ∀ a, x a = some (g a) := fun a => (Option.some_get (hsome a)).symm
    have hg : Function.Injective g := by
      intro a a' h
      by_contra hneq
      rcases lt_or_gt_of_ne hneq with hlt | hlt
      · exact (step1 a a' (g a') hlt (hgx a')).2 (by rw [hgx a, h])
      · exact (step1 a' a (g a) hlt (hgx a)).2 (by rw [hgx a', h])
    exact ho.false ⟨g, hg⟩
  -- 第三步：取 `θ` 使 `x θ = none`。这时 `rest θ` 是空集，`α` 的每个元素 `y` 都是某个 `x b`。
  obtain ⟨θ, hθ⟩ := step2
  have hsurj : ∀ y : α, ∃ b, x b = some y := by
    intro y
    by_cases h : (rest θ).Nonempty
    · rw [hxa θ, dite_eq_left h] at hθ
      cases hθ
    · by_contra hy
      push Not at hy
      exact h ⟨y, fun b _ => hy b⟩
  -- 对每个 `y`，`j y` 是使 `x b = some y` 的 `b`。`j` 是单射，把 `o.ToType` 上的良序沿 `j` 搬到 `α` 上，
  -- 即 `x_b ≼ x_c` 当且仅当 `b ≤ c`。
  let j : α → o.ToType := fun y => (hsurj y).choose
  have hj : Function.Injective j := fun y y' h =>
    Option.some.inj ((hsurj y).choose_spec.symm.trans ((congrArg x h).trans (hsurj y').choose_spec))
  exact ⟨_, (RelEmbedding.preimage ⟨j, hj⟩ (· < ·)).isWellOrder⟩

/-- 定理 6.1：每个集合 `α` 上都有良序。 -/
theorem wellOrdering : WellOrderingTheorem.{u} :=
  fun _ => ⟨WellOrderingRel, WellOrderingRel.isWellOrder⟩

end AC.Ch06
