import Mathlib.Order.WellFounded
import Mathlib.Data.Set.Lattice.Bounded
import AC.Defs
import AC.Sec05
import AC.Ch06.Lemmas
import AC.Ch03.Exercises

/-!
# 第 3 章 良序定理

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

集合 `X` 写成类型 `α`，`X` 上的良序写成 Mathlib 的 `IsWellOrder α r`，其中 `r y x` 读作
`y ≺ x`。`X` 的全体非空子集组成的集合写成子类型 `{A : Set α // A.Nonempty}`，它上面的
选择函数 `f` 满足 `f A ∈ A.1`。前段 `X_{≺x}` 写成 `{y | r y x}`，`X ∖ X_{≺x}` 写成它的补集。

* 命题 3.1：按书中的论证，第 2 条用第 0.5 节的 `AC.Sec05.IsCountable`。
* 定理 3.1：它就是第 6 章的定理 6.1，正方向和反方向分别在第 6 章和库 `ACStrict` 中
  （`AC.Ch06.wellOrdering_of_ac`、`ACStrict.ac_of_wellOrdering`）。`wellOrdering_of_ac_1908`
  按本章的证明思路，由选择公理取定选择函数，再用定理 3.2 的 1908 年的证明。
* 定理 3.2 的三种证明：`exists_wellOrder_of_choice` 沿序数逐个取元素，与第 6 章定理 6.1 的
  证明相同；`exists_wellOrder_of_choice_1904` 是 3.3 节 Zermelo 1904 年的证明；
  `exists_wellOrder_of_choice_1908` 是 3.4 节 Zermelo 1908 年的证明。
* 命题 3.2 和推论 3.1：按书中的论证。
* `AC.Ch03.Exercises`：习题 3.8 的解答，在库 `ACStrict` 的写法下重做命题 3.1。
-/

namespace AC.Ch03

universe u v

/-! ## 3.1 可以良序化的集合 -/

/-- 定义 3.1：类型 `α` 可良序化，即 `α` 上存在良序。 -/
def WellOrderable (α : Type u) : Prop := ∃ r : α → α → Prop, IsWellOrder α r

/-- 命题 3.1：设 `r` 是 `β` 上的良序，`j : α → β` 是单射，则 `j x` 与 `j y` 在 `r` 下的先后
给出 `α` 上的良序。Mathlib 中同样的结论是 `Function.Injective.isWellOrder`。 -/
theorem isWellOrder_of_injective {α : Type u} {β : Type v} (r : β → β → Prop)
    [IsWellOrder β r] (j : α → β) (hj : Function.Injective j) :
    IsWellOrder α (fun x y => r (j x) (j y)) where
  -- `x ≠ y` 时 `j x ≠ j y`，两者在 `r` 下可比较。
  trichotomous x y hxy hyx := hj (Std.Trichotomous.trichotomous (r := r) (j x) (j y) hxy hyx)
  -- 非空的 `S` 的像 `j[S]` 在 `r` 下有最小元 `j s`，`s` 就是 `S` 的最小元。
  wf := by
    rw [WellFounded.wellFounded_iff_has_min]
    intro S hS
    obtain ⟨_, ⟨s, hs, rfl⟩, hmin⟩ := (IsWellOrder.wf (r := r)).has_min (j '' S) (hS.image j)
    exact ⟨s, hs, fun t ht => hmin (j t) ⟨t, ht, rfl⟩⟩

/-- 命题 3.1 第 1 条：可良序化的类型 `α` 的每个子集 `Y` 都可良序化。 -/
theorem wellOrderable_subset {α : Type u} (h : WellOrderable α) (Y : Set α) :
    WellOrderable Y := by
  obtain ⟨r, hr⟩ := h
  -- 把 `Y` 的每个元素送到它自己，是到良序集 `α` 的单射。
  exact ⟨_, isWellOrder_of_injective r Subtype.val Subtype.val_injective⟩

/-- 命题 3.1 第 2 条：可数集（定义 0.5.3）可良序化。由定理 0.5.5，它有到 `ℕ` 的单射。 -/
theorem wellOrderable_of_isCountable {α : Type u} (h : AC.Sec05.IsCountable α) :
    WellOrderable α := by
  obtain ⟨j⟩ := (AC.Sec05.isCountable_iff_embedding α).1 h
  exact ⟨_, isWellOrder_of_injective (· < · : ℕ → ℕ → Prop) j j.injective⟩

/-- 命题 3.1 第 2 条（特别地）：有限集可良序化。有限集是可数集。 -/
theorem wellOrderable_of_finite {α : Type u} [Finite α] : WellOrderable α :=
  wellOrderable_of_isCountable (Or.inl inferInstance)

/-! ## 3.2 良序定理 -/

/-- 定理 3.2 中的等式：对每个 `x`，`f` 在 `X ∖ X_{≺x}` 上的值是 `x`。`X ∖ X_{≺x}` 写成
`{y | r y x}ᶜ`；`f` 只作用于非空子集，`hx` 是这个集合非空的证明。`r` 是良序时它含有 `x`，
所以 `hx` 总存在。 -/
def ChoiceEq {α : Type u} (f : {A : Set α // A.Nonempty} → α) (r : α → α → Prop) : Prop :=
  ∀ x (hx : ({y | r y x}ᶜ : Set α).Nonempty), f ⟨{y | r y x}ᶜ, hx⟩ = x

/-- 定理 3.2（第一种证明，与第 6 章定理 6.1 的证明相同）：设 `f` 是 `α` 的全体非空子集上的
选择函数，则 `α` 上有良序 `r`，满足等式 `x = f(X ∖ X_{≺x})`。沿 Hartogs 数（引理 6.3）用超限递归
（引理 6.1）逐个取元素，第 6 章证明中的 `∞` 写成 `none`。 -/
theorem exists_wellOrder_of_choice {α : Type u} (f : {A : Set α // A.Nonempty} → α)
    (hf : ∀ A, f A ∈ A.1) : ∃ r : α → α → Prop, IsWellOrder α r ∧ ChoiceEq f r := by
  classical
  -- 引理 6.3：序数 `o` 不能单射进 `α`。递归沿与 `o` 序同构的良序集 `o.ToType` 进行。
  obtain ⟨o, ho⟩ := AC.Ch06.hartogs_toType α
  -- 引理 6.1：`x a` 是 `f` 在尚未取出的元素组成的集合上的值；这个集合是空集时 `x a` 是 `none`。
  obtain ⟨x, hx, -⟩ := AC.Ch06.transfinite_recursion (C := fun _ : o.ToType => Option α)
    wellFounded_lt
    (fun a IH =>
      if h : {y : α | ∀ b (hb : b < a), IH b hb ≠ some y}.Nonempty then some (f ⟨_, h⟩) else none)
  -- `rest a` 是 `X ∖ {x_b : b < a}`。
  let rest : o.ToType → Set α := fun a => {y | ∀ b, b < a → x b ≠ some y}
  have hxa : ∀ a, x a = if h : (rest a).Nonempty then some (f ⟨rest a, h⟩) else none := hx
  -- 第一步：设 `a < a'` 并且 `x a' = some z`。则 `x a ≠ none`，并且 `x a ≠ some z`。
  have step1 : ∀ a a' z, a < a' → x a' = some z → x a ≠ none ∧ x a ≠ some z := by
    intro a a' z haa' hz
    by_cases h : (rest a').Nonempty
    · rw [hxa a', dite_eq_left h] at hz
      have hzr : z ∈ rest a' := Option.some.inj hz ▸ hf ⟨rest a', h⟩
      refine ⟨fun hnone => ?_, hzr a haa'⟩
      by_cases h' : (rest a).Nonempty
      · rw [hxa a, dite_eq_left h'] at hnone
        cases hnone
      · exact h' ⟨z, fun b hb => hzr b (hb.trans haa')⟩
    · rw [hxa a', dite_eq_right h] at hz
      cases hz
  -- 第二步：存在 `a` 使 `x a = none`，否则 `a ↦ x a` 是从 `o.ToType` 到 `α` 的单射。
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
  -- 第三步：`α` 的每个元素 `y` 都是某个 `x b`，`j y` 是这样的 `b`，并且只有一个。
  obtain ⟨θ, hθ⟩ := step2
  have hsurj : ∀ y : α, ∃ b, x b = some y := by
    intro y
    by_cases h : (rest θ).Nonempty
    · rw [hxa θ, dite_eq_left h] at hθ
      cases hθ
    · by_contra hy
      push Not at hy
      exact h ⟨y, fun b _ => hy b⟩
  let j : α → o.ToType := fun y => (hsurj y).choose
  have hjx : ∀ y, x (j y) = some y := fun y => (hsurj y).choose_spec
  have huniq : ∀ b y, x b = some y → b = j y := by
    intro b y hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (step1 b (j y) y hlt (hjx y)).2 hb
    · exact (step1 (j y) b y hlt hb).2 (hjx y)
  have hj : Function.Injective j := fun y y' h =>
    Option.some.inj ((hjx y).symm.trans ((congrArg x h).trans (hjx y')))
  -- 取出的先后就是良序：`y ≺ z` 当且仅当 `j y < j z`（命题 3.1）。
  refine ⟨fun y z => j y < j z, isWellOrder_of_injective (· < ·) j hj, fun y hy => ?_⟩
  -- 不排在 `y` 前面的元素组成的集合就是 `rest (j y)`，`y` 是 `f` 在它上面的值。
  have hset : ({z | j z < j y}ᶜ : Set α) = rest (j y) := by
    ext z
    constructor
    · intro hz b hb hbz
      obtain rfl := huniq b z hbz
      exact hz hb
    · intro hz hlt
      exact hz (j z) hlt (hjx z)
  have hy' := hjx y
  rw [hxa (j y)] at hy'
  by_cases hne : (rest (j y)).Nonempty
  · rw [dite_eq_left hne] at hy'
    have hsub : (⟨{z | j z < j y}ᶜ, hy⟩ : {A : Set α // A.Nonempty}) = ⟨rest (j y), hne⟩ :=
      Subtype.ext hset
    exact hsub ▸ Option.some.inj hy'
  · rw [dite_eq_right hne] at hy'
    cases hy'

/-- 命题 3.2：两个良序 `r₁`、`r₂` 都满足定理 3.2 中的等式，则它们相同。 -/
theorem wellOrder_unique {α : Type u} (f : {A : Set α // A.Nonempty} → α)
    (r₁ r₂ : α → α → Prop) [IsWellOrder α r₁] [IsWellOrder α r₂]
    (h₁ : ChoiceEq f r₁) (h₂ : ChoiceEq f r₂) : r₁ = r₂ := by
  -- 先证明：对每个 `x`，`I₁(x) = I₂(x)`。对 `x` 在 `r₁` 下作良基归纳，这就是取最小的反例。
  have key : ∀ x, {y | r₁ y x} = {y | r₂ y x} := by
    intro x
    induction x using (IsWellOrder.wf (r := r₁)).induction with
    | _ x IH =>
      -- `A = I₁(x) ⊆ I₂(x)`。
      have hA : ∀ y, r₁ y x → r₂ y x := by
        intro y hy
        have hxy : ¬ r₂ x y := by
          intro h
          have : x ∈ {z | r₁ z y} := (IH y hy).symm ▸ h
          exact asymm hy this
        have hne : y ≠ x := fun h => irrefl x (h ▸ hy)
        rcases trichotomous_of r₂ y x with h | h | h
        · exact h
        · exact absurd h hne
        · exact absurd h hxy
      ext y
      refine ⟨hA y, fun hy => ?_⟩
      -- `I₂(x) ⊆ A`：否则取 `I₂(x) ∖ A` 在 `r₂` 下的最小元 `z`。
      by_contra hyA
      obtain ⟨z, ⟨hzx, hzA⟩, hzmin⟩ :=
        (IsWellOrder.wf (r := r₂)).has_min {z | r₂ z x ∧ ¬ r₁ z x} ⟨y, hy, hyA⟩
      -- `I₂(z) = A`。
      have hIz : {w | r₂ w z} = {w | r₁ w x} := by
        ext w
        constructor
        · intro hwz
          by_contra hwx
          exact hzmin w ⟨_root_.trans hwz hzx, hwx⟩ hwz
        · intro hwx
          rcases trichotomous_of r₂ w z with h | h | h
          · exact h
          · exact absurd (h ▸ hwx) hzA
          · -- `z ∈ I₂(w) = I₁(w)`，于是 `z ≺₁ w ≺₁ x`。
            have : z ∈ {v | r₁ v w} := (IH w hwx).symm ▸ h
            exact absurd (_root_.trans (show r₁ z w from this) hwx) hzA
      -- 由等式，`z = f(X ∖ I₂(z)) = f(X ∖ I₁(x)) = x`，与 `z ≺₂ x` 矛盾。
      have hz : f ⟨{w | r₂ w z}ᶜ, z, irrefl z⟩ = z := h₂ z _
      have hx : f ⟨{w | r₁ w x}ᶜ, x, irrefl x⟩ = x := h₁ x _
      have hsub : (⟨{w | r₂ w z}ᶜ, z, irrefl z⟩ : {A : Set α // A.Nonempty}) =
          ⟨{w | r₁ w x}ᶜ, x, irrefl x⟩ := Subtype.ext (congrArg compl hIz)
      rw [hsub, hx] at hz
      subst hz
      exact irrefl _ hzx
  -- 于是 `y ≺₁ x` 当且仅当 `y ≺₂ x`。
  funext y x
  exact propext (Set.ext_iff.1 (key x) y)

/-- 推论 3.1：`α` 可良序化，当且仅当 `α` 的全体非空子集组成的集合有选择函数。
一个方向是定理 3.2；另一个方向令 `f A` 为 `A` 在良序下的最小元，用 Mathlib 的 `WellFounded.min`。 -/
theorem wellOrderable_iff_choice {α : Type u} :
    WellOrderable α ↔ ∃ f : {A : Set α // A.Nonempty} → α, ∀ A, f A ∈ A.1 := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨fun A => hr.wf.min A.1 A.2, fun A => hr.wf.min_mem A.1 A.2⟩
  · rintro ⟨f, hf⟩
    obtain ⟨r, hr, -⟩ := exists_wellOrder_of_choice f hf
    exact ⟨r, hr⟩

/-! ## 3.3 Zermelo 1904 年的证明 -/

section Zermelo1904

variable {α : Type u} (f : {A : Set α // A.Nonempty} → α)

/-- 定义 3.2：`α` 的子集 `W` 连同 `W` 上的良序 `s` 是 γ 集：对每个 `w ∈ W`，`f` 在
`X ∖ W_{≺w}` 上的值是 `w`。`s` 写成 `α` 上的关系，只用到它在 `W` 上的部分。 -/
structure IsGammaSet (W : Set α) (s : α → α → Prop) : Prop where
  /-- 定义 3.2：`s` 是 `W` 上的良序。 -/
  wellOrder : IsWellOrder W (fun a b => s a.1 b.1)
  /-- 定义 3.2 中的等式，`W_{≺w}` 写成 `{v | v ∈ W ∧ s v w}`，`hw` 与 `ChoiceEq` 中的一样。 -/
  eq : ∀ w ∈ W, ∀ hw : ({v | v ∈ W ∧ s v w}ᶜ : Set α).Nonempty,
    f ⟨{v | v ∈ W ∧ s v w}ᶜ, hw⟩ = w

/-- 3.3 节：带良序的子集 `(W, s)` 是 `(W', s')` 的前段：`W ⊆ W'`，`s` 是 `s'` 在 `W` 上的限制，
并且 `W'` 中排在 `W` 的某个元素前面的元素都属于 `W`。 -/
def IsInitial (W : Set α) (s : α → α → Prop) (W' : Set α) (s' : α → α → Prop) : Prop :=
  W ⊆ W' ∧ (∀ a ∈ W, ∀ b ∈ W, (s a b ↔ s' a b)) ∧ ∀ b ∈ W, ∀ a ∈ W', s' a b → a ∈ W

/-- 3.3 节第一步：设 `(W, s)`、`(W', s')` 是 γ 集，`φ` 是从 `W` 到 `W'` 的某个前段的保持先后的双射
（Mathlib 的 `InitialSeg`），则 `φ` 把每个元素送到它自己。 -/
theorem gamma_initialSeg_eq {W W' : Set α} {s s' : α → α → Prop} (hW : IsGammaSet f W s)
    (hW' : IsGammaSet f W' s')
    (φ : InitialSeg (fun a b : W => s a.1 b.1) (fun a b : W' => s' a.1 b.1)) :
    ∀ w : W, (φ w).1 = w.1 := by
  have := hW.wellOrder
  have := hW'.wellOrder
  intro w
  -- 取使 `φ(w) ≠ w` 的最小的 `w`，即对 `w` 作良基归纳。
  induction w using (IsWellOrder.wf (r := fun a b : W => s a.1 b.1)).induction with
  | _ w IH =>
    -- `W` 中排在 `w` 前面的元素恰好是 `W'` 中排在 `φ(w)` 前面的元素。
    have hset : {v | v ∈ W ∧ s v w.1} = {v | v ∈ W' ∧ s' v (φ w).1} := by
      ext v
      constructor
      · rintro ⟨hv, hvw⟩
        have h1 : s' (φ ⟨v, hv⟩).1 (φ w).1 := φ.map_rel_iff.2 hvw
        have h2 : (φ ⟨v, hv⟩).1 = v := IH ⟨v, hv⟩ hvw
        rw [h2] at h1
        exact ⟨h2 ▸ (φ ⟨v, hv⟩).2, h1⟩
      · rintro ⟨hv, hvw⟩
        obtain ⟨u, hu⟩ := φ.mem_range_of_rel (a := w) (b := ⟨v, hv⟩) hvw
        have hsu : s u.1 w.1 := φ.map_rel_iff.1 (hu ▸ hvw)
        have hvu : v = u.1 := by rw [← IH u hsu, hu]
        subst hvu
        exact ⟨u.2, hsu⟩
    -- 由 γ 集的定义，`w = f(X ∖ A) = φ(w)`。
    have hn : ({v | v ∈ W ∧ s v w.1}ᶜ : Set α).Nonempty := ⟨w.1, fun h => irrefl (r := fun a b : W => s a.1 b.1) w h.2⟩
    have hn' : ({v | v ∈ W' ∧ s' v (φ w).1}ᶜ : Set α).Nonempty :=
      ⟨(φ w).1, fun h => irrefl (r := fun a b : W' => s' a.1 b.1) (φ w) h.2⟩
    have e : f ⟨_, hn⟩ = w.1 := hW.eq w.1 w.2 hn
    have e' : f ⟨_, hn'⟩ = (φ w).1 := hW'.eq (φ w).1 (φ w).2 hn'
    have hsub : (⟨_, hn⟩ : {A : Set α // A.Nonempty}) = ⟨_, hn'⟩ :=
      Subtype.ext (congrArg compl hset)
    rw [hsub, e'] at e
    exact e

/-- 3.3 节第一步：`φ` 把每个元素送到它自己，所以 `(W, s)` 是 `(W', s')` 的前段。 -/
theorem isInitial_of_initialSeg {W W' : Set α} {s s' : α → α → Prop} (hW : IsGammaSet f W s)
    (hW' : IsGammaSet f W' s')
    (φ : InitialSeg (fun a b : W => s a.1 b.1) (fun a b : W' => s' a.1 b.1)) :
    IsInitial W s W' s' := by
  have hφ := gamma_initialSeg_eq f hW hW' φ
  refine ⟨fun a ha => ?_, fun a ha b hb => ?_, fun b hb a ha hab => ?_⟩
  · have h := (φ ⟨a, ha⟩).2
    rw [hφ] at h
    exact h
  · have h := φ.map_rel_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    change s' (φ ⟨a, ha⟩).1 (φ ⟨b, hb⟩).1 ↔ s a b at h
    rw [hφ, hφ] at h
    exact h.symm
  · have h' : s' (⟨a, ha⟩ : W').1 (φ ⟨b, hb⟩).1 := (hφ ⟨b, hb⟩).symm ▸ hab
    obtain ⟨u, hu⟩ := φ.mem_range_of_rel (a := ⟨b, hb⟩) (b := ⟨a, ha⟩) h'
    have hua : u.1 = a := (hφ u).symm.trans (congrArg Subtype.val hu)
    exact hua ▸ u.2

/-- 3.3 节第一步：两个 γ 集中，一个是另一个的前段。比较两个良序集用 Mathlib 的
`InitialSeg.total`（定理 5.2）。 -/
theorem gamma_compare {W W' : Set α} {s s' : α → α → Prop} (hW : IsGammaSet f W s)
    (hW' : IsGammaSet f W' s') : IsInitial W s W' s' ∨ IsInitial W' s' W s := by
  have := hW.wellOrder
  have := hW'.wellOrder
  rcases InitialSeg.total (fun a b : W => s a.1 b.1) (fun a b : W' => s' a.1 b.1) with φ | φ
  · exact Or.inl (isInitial_of_initialSeg f hW hW' φ)
  · exact Or.inr (isInitial_of_initialSeg f hW' hW φ)

/-- 3.3 节第二步：全体 γ 集的并集 `L`。 -/
def gammaUnion : Set α := {x | ∃ W s, IsGammaSet f W s ∧ x ∈ W}

/-- 3.3 节第二步：`L` 上的顺序，`x` 排在 `y` 前面，如果某个同时含有 `x`、`y` 的 γ 集把 `x` 排在 `y` 前面。 -/
def gammaLt (x y : α) : Prop := ∃ W s, IsGammaSet f W s ∧ x ∈ W ∧ y ∈ W ∧ s x y

/-- 3.3 节第二步：对 γ 集 `(W, s)` 和 `y ∈ W`，`L` 中排在 `y` 前面的元素恰好是 `W_{≺y}` 的元素。 -/
theorem gammaLt_iff {W : Set α} {s : α → α → Prop} (hW : IsGammaSet f W s) {y : α} (hy : y ∈ W)
    (x : α) : gammaLt f x y ↔ x ∈ W ∧ s x y := by
  constructor
  · rintro ⟨W', s', hW', hx, hy', hxy⟩
    rcases gamma_compare f hW' hW with h | h
    · exact ⟨h.1 hx, (h.2.1 x hx y hy').1 hxy⟩
    · have hxW := h.2.2 y hy x hx hxy
      exact ⟨hxW, (h.2.1 x hxW y hy).2 hxy⟩
  · rintro ⟨hx, hxy⟩
    exact ⟨W, s, hW, hx, hy, hxy⟩

/-- 3.3 节第二步：`L` 的任意两个元素属于同一个 γ 集。 -/
theorem gamma_common {x y : α} (hx : x ∈ gammaUnion f) (hy : y ∈ gammaUnion f) :
    ∃ W s, IsGammaSet f W s ∧ x ∈ W ∧ y ∈ W := by
  obtain ⟨W, s, hW, hxW⟩ := hx
  obtain ⟨W', s', hW', hyW'⟩ := hy
  rcases gamma_compare f hW hW' with h | h
  · exact ⟨W', s', hW', h.1 hxW, hyW'⟩
  · exact ⟨W, s, hW, hxW, h.1 hyW'⟩

/-- 3.3 节第二步：全体 γ 集的并集 `L` 连同上面的顺序是 γ 集。 -/
theorem gammaUnion_isGamma : IsGammaSet f (gammaUnion f) (gammaLt f) where
  wellOrder := by
    refine { trichotomous := fun a b hab hba => ?_, wf := ⟨fun a => ?_⟩ }
    · -- 严格线序：`a`、`b` 属于同一个 γ 集，在那里可比较。
      obtain ⟨W, s, hW, ha, hb⟩ := gamma_common f a.2 b.2
      have := hW.wellOrder
      have h := Std.Trichotomous.trichotomous (r := fun a b : W => s a.1 b.1) ⟨a.1, ha⟩ ⟨b.1, hb⟩
        (fun h => hab ⟨W, s, hW, ha, hb, h⟩) (fun h => hba ⟨W, s, hW, hb, ha, h⟩)
      exact Subtype.ext (congrArg (fun x : W => x.1) h)
    · -- 良基：对含 `a` 的 γ 集 `W` 中的元素归纳，`L` 中排在它前面的元素都在 `W` 中。
      obtain ⟨W, s, hW, ha⟩ := a.2
      have := hW.wellOrder
      have key : ∀ w : W, Acc (fun a b : gammaUnion f => gammaLt f a.1 b.1)
          ⟨w.1, W, s, hW, w.2⟩ := by
        intro w
        induction w using (IsWellOrder.wf (r := fun a b : W => s a.1 b.1)).induction with
        | _ w IH =>
          refine Acc.intro _ fun b hb => ?_
          obtain ⟨hbW, hbw⟩ := (gammaLt_iff f hW w.2 b.1).1 hb
          exact IH ⟨b.1, hbW⟩ hbw
      exact key ⟨a.1, ha⟩
  eq w hw hn := by
    obtain ⟨W, s, hW, hwW⟩ := hw
    have hset : {v | v ∈ gammaUnion f ∧ gammaLt f v w} = {v | v ∈ W ∧ s v w} := by
      ext v
      constructor
      · rintro ⟨-, h⟩
        exact (gammaLt_iff f hW hwW v).1 h
      · rintro ⟨hv, h⟩
        exact ⟨⟨W, s, hW, hv⟩, (gammaLt_iff f hW hwW v).2 ⟨hv, h⟩⟩
    have hn' : ({v | v ∈ W ∧ s v w}ᶜ : Set α).Nonempty := hset ▸ hn
    have hsub : (⟨_, hn⟩ : {A : Set α // A.Nonempty}) = ⟨_, hn'⟩ :=
      Subtype.ext (congrArg compl hset)
    rw [hsub]
    exact hW.eq w hwW hn'

/-- 3.3 节第三步：`L` 是全体 `α`。否则把 `z = f(X ∖ L)` 排在 `L` 的全部元素后面，得到的
`L ∪ {z}` 仍是 γ 集，于是 `z ∈ L`，矛盾。 -/
theorem gammaUnion_eq_univ (hf : ∀ A, f A ∈ A.1) : gammaUnion f = Set.univ := by
  by_contra hL
  have hne : (gammaUnion f)ᶜ.Nonempty := Set.nonempty_compl.2 hL
  set L := gammaUnion f with hLdef
  set z := f ⟨Lᶜ, hne⟩ with hzdef
  have hz : z ∉ L := hf ⟨Lᶜ, hne⟩
  have hG := gammaUnion_isGamma f
  have := hG.wellOrder
  -- `gammaLt` 只在 `L` 的元素之间成立。
  have hlt : ∀ a b, gammaLt f a b → a ∈ L ∧ b ∈ L := fun a b ⟨W, s, hW, ha, hb, _⟩ =>
    ⟨⟨W, s, hW, ha⟩, ⟨W, s, hW, hb⟩⟩
  -- `L ∪ {z}` 上的顺序：`L` 的顺序，再把 `z` 排在最后。
  let s' : α → α → Prop := fun a b => gammaLt f a b ∨ (a ∈ L ∧ b = z)
  have hs'L : ∀ a b, b ∈ L → (s' a b ↔ gammaLt f a b) := fun a b hb =>
    ⟨fun h => h.resolve_right fun h' => hz (h'.2 ▸ hb), Or.inl⟩
  have hs'z : ∀ a, s' a z ↔ a ∈ L := fun a =>
    ⟨fun h => h.elim (fun h' => absurd (hlt a z h').2 hz) And.left, fun h => Or.inr ⟨h, rfl⟩⟩
  have hgamma : IsGammaSet f (insert z L) s' := by
    refine ⟨{ trichotomous := fun a b hab hba => ?_, wf := ⟨fun a => ?_⟩ }, ?_⟩
    · rcases a with ⟨a, ha | ha⟩ <;> rcases b with ⟨b, hb | hb⟩
      · exact Subtype.ext (ha.trans hb.symm)
      · exact absurd ((hs'z b).2 hb) (ha ▸ hba)
      · exact absurd ((hs'z a).2 ha) (hb ▸ hab)
      · have h := Std.Trichotomous.trichotomous (r := fun a b : L => gammaLt f a.1 b.1)
          ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (Or.inl h)) (fun h => hba (Or.inl h))
        exact Subtype.ext (congrArg (fun x : L => x.1) h)
    · -- `L` 的元素在 `L ∪ {z}` 中可及；`z` 前面的元素都在 `L` 中。
      have keyL : ∀ x : L, Acc (fun a b : (insert z L : Set α) => s' a.1 b.1)
          ⟨x.1, Set.mem_insert_of_mem z x.2⟩ := by
        intro x
        induction x using (IsWellOrder.wf (r := fun a b : L => gammaLt f a.1 b.1)).induction with
        | _ x IH =>
          refine Acc.intro _ fun b hb => ?_
          have hbx : gammaLt f b.1 x.1 := (hs'L b.1 x.1 x.2).1 hb
          exact IH ⟨b.1, (hlt _ _ hbx).1⟩ hbx
      rcases a with ⟨a, ha | ha⟩
      · subst ha
        refine Acc.intro _ fun b hb => ?_
        exact keyL ⟨b.1, (hs'z b.1).1 hb⟩
      · exact keyL ⟨a, ha⟩
    · intro w hw hn
      rcases hw with hw | hw
      · -- `z` 前面的元素恰好组成 `L`，而 `z = f(X ∖ L)`。
        subst hw
        have hset : {v | v ∈ insert z L ∧ s' v z} = L := by
          ext v
          exact ⟨fun h => (hs'z v).1 h.2, fun h => ⟨Set.mem_insert_of_mem z h, (hs'z v).2 h⟩⟩
        have hsub : (⟨_, hn⟩ : {A : Set α // A.Nonempty}) = ⟨Lᶜ, hne⟩ :=
          Subtype.ext (congrArg compl hset)
        rw [hsub]
      · -- `L` 的元素 `w` 前面的元素与在 `L` 中相同。
        have hset : {v | v ∈ insert z L ∧ s' v w} = {v | v ∈ L ∧ gammaLt f v w} := by
          ext v
          constructor
          · rintro ⟨-, h⟩
            have h' := (hs'L v w hw).1 h
            exact ⟨(hlt _ _ h').1, h'⟩
          · rintro ⟨hv, h⟩
            exact ⟨Set.mem_insert_of_mem z hv, (hs'L v w hw).2 h⟩
        have hn' : ({v | v ∈ L ∧ gammaLt f v w}ᶜ : Set α).Nonempty := hset ▸ hn
        have hsub : (⟨_, hn⟩ : {A : Set α // A.Nonempty}) = ⟨_, hn'⟩ :=
          Subtype.ext (congrArg compl hset)
        rw [hsub]
        exact hG.eq w hw hn'
  exact hz ⟨insert z L, s', hgamma, Set.mem_insert z L⟩

end Zermelo1904

/-- 定理 3.2（3.3 节，Zermelo 1904 年的证明）：设 `f` 是 `α` 的全体非空子集上的选择函数，
则全体 γ 集的并集是 `α`，它的顺序是满足等式 `x = f(X ∖ X_{≺x})` 的良序。 -/
theorem exists_wellOrder_of_choice_1904 {α : Type u} (f : {A : Set α // A.Nonempty} → α)
    (hf : ∀ A, f A ∈ A.1) : ∃ r : α → α → Prop, IsWellOrder α r ∧ ChoiceEq f r := by
  have hL := gammaUnion_eq_univ f hf
  have hG := gammaUnion_isGamma f
  have := hG.wellOrder
  have hmem : ∀ x, x ∈ gammaUnion f := fun x => hL ▸ Set.mem_univ x
  refine ⟨gammaLt f, ?_, fun x hx => ?_⟩
  · -- `L = X`，把 `L` 上的良序沿 `x ↦ x` 搬到 `α` 上（命题 3.1）。
    exact isWellOrder_of_injective (fun a b : gammaUnion f => gammaLt f a.1 b.1)
      (fun x => ⟨x, hmem x⟩) (fun x y h => congrArg Subtype.val h)
  · have hset : {v | gammaLt f v x} = {v | v ∈ gammaUnion f ∧ gammaLt f v x} := by
      ext v
      exact ⟨fun h => ⟨hmem v, h⟩, fun h => h.2⟩
    have hn' : ({v | v ∈ gammaUnion f ∧ gammaLt f v x}ᶜ : Set α).Nonempty := hset ▸ hx
    have hsub : (⟨_, hx⟩ : {A : Set α // A.Nonempty}) = ⟨_, hn'⟩ :=
      Subtype.ext (congrArg compl hset)
    rw [hsub]
    exact hG.eq x (hmem x) hn'

/-! ## 3.4 Zermelo 1908 年的证明

`A'` 只对非空的 `A` 有定义，写成 `A \ {f ⟨A, hA⟩}`，其中 `hA` 是 `A` 非空的证明。 -/

section Zermelo1908

variable {α : Type u} (f : {A : Set α // A.Nonempty} → α)

/-- 3.4 节：由 `α` 的子集组成的族 `𝒯` 是封闭的：含有 `α`，对非空的成员 `A` 含有 `A'`，
对每个非空的子族 `𝒟` 含有它的交。 -/
structure IsClosedFamily (𝒯 : Set (Set α)) : Prop where
  /-- 3.4 节封闭族的第 1 条：`X ∈ 𝒯`。 -/
  univ_mem : Set.univ ∈ 𝒯
  /-- 3.4 节封闭族的第 2 条：`A ∈ 𝒯` 并且 `A` 非空，则 `A' ∈ 𝒯`。 -/
  next_mem : ∀ A (hA : A.Nonempty), A ∈ 𝒯 → A \ {f ⟨A, hA⟩} ∈ 𝒯
  /-- 3.4 节封闭族的第 3 条：`𝒯` 的每个非空子族 `𝒟` 的交属于 `𝒯`。 -/
  sInter_mem : ∀ 𝒟 ⊆ 𝒯, 𝒟.Nonempty → ⋂₀ 𝒟 ∈ 𝒯

/-- 3.4 节第一步：最小的封闭族 `𝒯₀`，即全体封闭族的交。 -/
def T0 : Set (Set α) := ⋂₀ {𝒯 | IsClosedFamily f 𝒯}

/-- 3.4 节第一步：`𝒯₀` 包含于每个封闭族。 -/
theorem T0_subset {𝒯 : Set (Set α)} (h : IsClosedFamily f 𝒯) : T0 f ⊆ 𝒯 :=
  Set.sInter_subset_of_mem h

/-- 3.4 节第一步：`𝒯₀` 是封闭的。`𝒫(X)` 是封闭的，三条性质在取交时保持。 -/
theorem T0_closed : IsClosedFamily f (T0 f) where
  univ_mem := Set.mem_sInter.2 fun _ h => h.univ_mem
  next_mem A hA hT := Set.mem_sInter.2 fun _ h => h.next_mem A hA (Set.mem_sInter.1 hT _ h)
  sInter_mem 𝒟 h𝒟 hne := Set.mem_sInter.2 fun _ h =>
    h.sInter_mem 𝒟 (fun _ hD => Set.mem_sInter.1 (h𝒟 hD) _ h) hne

/-- 3.4 节第一步的证明方法：有性质 `P` 的成员组成的族是封闭的，则 `𝒯₀` 的成员都有性质 `P`。 -/
theorem T0_induction (P : Set α → Prop) (huniv : P Set.univ)
    (hnext : ∀ A (hA : A.Nonempty), A ∈ T0 f → P A → P (A \ {f ⟨A, hA⟩}))
    (hinter : ∀ 𝒟 ⊆ T0 f, 𝒟.Nonempty → (∀ D ∈ 𝒟, P D) → P (⋂₀ 𝒟)) :
    ∀ A ∈ T0 f, P A := by
  have hc : IsClosedFamily f {A | A ∈ T0 f ∧ P A} :=
    { univ_mem := ⟨(T0_closed f).univ_mem, huniv⟩
      next_mem := fun A hA h => ⟨(T0_closed f).next_mem A hA h.1, hnext A hA h.1 h.2⟩
      sInter_mem := fun 𝒟 h𝒟 hne =>
        ⟨(T0_closed f).sInter_mem 𝒟 (fun _ hD => (h𝒟 hD).1) hne,
          hinter 𝒟 (fun _ hD => (h𝒟 hD).1) hne (fun _ hD => (h𝒟 hD).2)⟩ }
  exact fun A hA => (T0_subset f hc hA).2

/-- 3.4 节第二步中的"好的"成员：`𝒯₀` 的每个成员都包含于 `C` 或包含 `C`。 -/
def Good (C : Set α) : Prop := ∀ A ∈ T0 f, A ⊆ C ∨ C ⊆ A

/-- 3.4 节第二步的前一半：设 `C` 是非空的好的成员，则 `𝒯₀` 的每个成员 `A` 满足
`A ⊆ C'` 或 `C ⊆ A`。 -/
theorem good_step {C : Set α} (hgood : Good f C) (hne : C.Nonempty) :
    ∀ A ∈ T0 f, A ⊆ C \ {f ⟨C, hne⟩} ∨ C ⊆ A := by
  refine T0_induction f _ (Or.inr (Set.subset_univ C)) ?_ ?_
  · intro A hA hAT hP
    rcases hP with hP | hP
    · exact Or.inl (Set.sdiff_subset.trans hP)
    · by_cases hCA : C = A
      · subst hCA
        exact Or.inl subset_rfl
      · rcases hgood _ ((T0_closed f).next_mem A hA hAT) with h | h
        · -- `A' ⊆ C ⊊ A`，`A'` 与 `A` 只差 `f(A)`，所以 `f(A) ∉ C`，`C ⊆ A'`。
          right
          have ha : f ⟨A, hA⟩ ∉ C := by
            intro ha
            refine hCA (Set.Subset.antisymm hP fun y hy => ?_)
            by_cases hya : y = f ⟨A, hA⟩
            · exact hya ▸ ha
            · exact h ⟨hy, hya⟩
          exact fun y hy => ⟨hP hy, fun hya => ha (hya ▸ hy)⟩
        · exact Or.inr h
  · intro 𝒟 _ _ hP
    by_cases h : ∃ D ∈ 𝒟, D ⊆ C \ {f ⟨C, hne⟩}
    · obtain ⟨D, hD, hDC⟩ := h
      exact Or.inl ((Set.sInter_subset_of_mem hD).trans hDC)
    · push Not at h
      exact Or.inr (Set.subset_sInter fun D hD => (hP D hD).resolve_left (h D hD))

/-- 3.4 节第二步的后一半：`𝒯₀` 的每个成员都是好的。 -/
theorem all_good : ∀ C ∈ T0 f, Good f C := by
  refine T0_induction f _ (fun A _ => Or.inl (Set.subset_univ A)) ?_ ?_
  · intro C hne _ hgood A hA
    rcases good_step f hgood hne A hA with h | h
    · exact Or.inl h
    · exact Or.inr (Set.sdiff_subset.trans h)
  · intro 𝒟 _ _ hgood A hA
    by_cases h : ∀ D ∈ 𝒟, A ⊆ D
    · exact Or.inl (Set.subset_sInter h)
    · push Not at h
      obtain ⟨D, hD, hAD⟩ := h
      exact Or.inr ((Set.sInter_subset_of_mem hD).trans ((hgood D hD A hA).resolve_left hAD))

/-- 3.4 节第二步：对 `𝒯₀` 的成员 `A`、`C`，`C` 非空时 `A ⊆ C'` 或 `C ⊆ A`。 -/
theorem subset_next_or_subset {A C : Set α} (hA : A ∈ T0 f) (hC : C ∈ T0 f) (hne : C.Nonempty) :
    A ⊆ C \ {f ⟨C, hne⟩} ∨ C ⊆ A :=
  good_step f (all_good f C hC) hne A hA

/-- 3.4 节第三步：`R x` 是 `𝒯₀` 中含有 `x` 的全体成员的交。 -/
def R (x : α) : Set α := ⋂₀ {A | A ∈ T0 f ∧ x ∈ A}

/-- 3.4 节第三步：`R x` 是 `𝒯₀` 的成员。 -/
theorem R_mem (x : α) : R f x ∈ T0 f :=
  (T0_closed f).sInter_mem _ (fun _ hA => hA.1) ⟨Set.univ, (T0_closed f).univ_mem, trivial⟩

/-- 3.4 节第三步：`x ∈ R x`。 -/
theorem mem_R (x : α) : x ∈ R f x := Set.mem_sInter.2 fun _ hA => hA.2

/-- 3.4 节第三步：`R x` 是 `𝒯₀` 中含有 `x` 的最小成员。 -/
theorem R_subset {x : α} {A : Set α} (hA : A ∈ T0 f) (hx : x ∈ A) : R f x ⊆ A :=
  Set.sInter_subset_of_mem ⟨hA, hx⟩

/-- 3.4 节第三步：`f(R(x)) = x`。否则 `x ∈ R(x)'`，而 `R(x)'` 也是 `𝒯₀` 的成员。 -/
theorem f_R (hf : ∀ A, f A ∈ A.1) (x : α) : f ⟨R f x, x, mem_R f x⟩ = x := by
  by_contra h
  have hx : x ∈ R f x \ {f ⟨R f x, x, mem_R f x⟩} := ⟨mem_R f x, fun hx => h hx.symm⟩
  have hsub := R_subset f ((T0_closed f).next_mem _ _ (R_mem f x)) hx
  exact (hsub (hf ⟨R f x, x, mem_R f x⟩)).2 rfl

/-- 定理 3.2（3.4 节，Zermelo 1908 年的证明）：设 `f` 是 `α` 的全体非空子集上的选择函数，则
`α` 上有良序 `r`，满足等式 `x = f(X ∖ X_{≺x})`。`r y x` 当且仅当 `R(x) ⊊ R(y)`。 -/
theorem exists_wellOrder_of_choice_1908 {α : Type u} (f : {A : Set α // A.Nonempty} → α)
    (hf : ∀ A, f A ∈ A.1) : ∃ r : α → α → Prop, IsWellOrder α r ∧ ChoiceEq f r := by
  -- 不同的元素 `x`、`y` 有不同的 `R(x)`、`R(y)`，由第二步，一个包含另一个。
  have hcomp : ∀ x y, R f x ⊆ R f y ∨ R f y ⊆ R f x := fun x y =>
    all_good f (R f y) (R_mem f y) (R f x) (R_mem f x)
  have hR : ∀ x y, R f x = R f y → x = y := by
    intro x y h
    have hx := f_R f hf x
    have hy := f_R f hf y
    have : (⟨R f x, x, mem_R f x⟩ : {A : Set α // A.Nonempty}) = ⟨R f y, y, mem_R f y⟩ :=
      Subtype.ext h
    rw [this, hy] at hx
    exact hx.symm
  -- `y` 不排在 `x` 前面，当且仅当 `y ∈ R(x)`。
  have hcompl : ∀ x, ({y | R f x ⊂ R f y}ᶜ : Set α) = R f x := by
    intro x
    ext y
    constructor
    · intro hy
      by_contra hyx
      refine hy ⟨?_, fun h => hyx (h (mem_R f y))⟩
      rcases hcomp x y with h | h
      · exact h
      · exact absurd (h (mem_R f y)) hyx
    · intro hy hlt
      exact hlt.2 (R_subset f (R_mem f x) hy)
  -- `x ≺ y` 当且仅当 `R(y) ⊊ R(x)`。
  refine ⟨fun x y => R f y ⊂ R f x, ?_, ?_⟩
  · refine { trichotomous := fun x y hxy hyx => ?_, wf := ?_ }
    · -- 严格线序：`x ≠ y` 时 `R(x) ≠ R(y)`，一个真包含另一个。
      by_contra hne
      have hne' : R f x ≠ R f y := fun e => hne (hR x y e)
      rcases hcomp x y with h | h
      · exact hyx (Set.ssubset_iff_subset_ne.2 ⟨h, hne'⟩)
      · exact hxy (Set.ssubset_iff_subset_ne.2 ⟨h, fun e => hne' e.symm⟩)
    · -- 非空的 `S` 有最小元。`U` 是 `𝒯₀` 中包含 `S` 的全体成员的交。
      rw [WellFounded.wellFounded_iff_has_min]
      intro S hS
      let U : Set α := ⋂₀ {A | A ∈ T0 f ∧ S ⊆ A}
      have hUT : U ∈ T0 f := (T0_closed f).sInter_mem _ (fun _ hA => hA.1)
        ⟨Set.univ, (T0_closed f).univ_mem, Set.subset_univ S⟩
      have hSU : S ⊆ U := Set.subset_sInter fun _ hA => hA.2
      have hUne : U.Nonempty := hS.mono hSU
      -- `f(U) ∈ S`，否则 `S ⊆ U'`，与 `U` 的最小性矛盾。
      have hmS : f ⟨U, hUne⟩ ∈ S := by
        by_contra hm
        have hSU' : S ⊆ U \ {f ⟨U, hUne⟩} := fun s hs => ⟨hSU hs, fun e => hm (e ▸ hs)⟩
        have hUU' : U ⊆ U \ {f ⟨U, hUne⟩} :=
          Set.sInter_subset_of_mem ⟨(T0_closed f).next_mem U hUne hUT, hSU'⟩
        exact (hUU' (hf ⟨U, hUne⟩)).2 rfl
      -- `R(f(U)) = U`：`R(f(U)) ⊆ U'` 不可能，由第二步，`U ⊆ R(f(U))`。
      have hUR : U ⊆ R f (f ⟨U, hUne⟩) := by
        rcases subset_next_or_subset f (R_mem f _) hUT hUne with h | h
        · exact ((h (mem_R f _)).2 rfl).elim
        · exact h
      -- `S` 的每个元素 `t` 满足 `R(t) ⊆ U = R(f(U))`，所以不排在 `f(U)` 前面。
      refine ⟨_, hmS, fun t ht hlt => ?_⟩
      exact hlt.2 ((R_subset f hUT (hSU ht)).trans hUR)
  · -- 等式：`X ∖ X_{≺x} = R(x)`，而 `f(R(x)) = x`。
    intro x hx
    have hsub : (⟨{y | R f x ⊂ R f y}ᶜ, hx⟩ : {A : Set α // A.Nonempty}) =
        ⟨R f x, x, mem_R f x⟩ := Subtype.ext (hcompl x)
    change f ⟨{y | R f x ⊂ R f y}ᶜ, hx⟩ = x
    rw [hsub]
    exact f_R f hf x

/-- 定理 3.1（正文的证明思路）：由选择公理取定 `α` 的全体非空子集上的选择函数 `f`，
再用定理 3.2（3.4 节的证明）得到良序。选择公理只用这一次。 -/
theorem wellOrdering_of_ac_1908 : AxiomOfChoice.{u} → WellOrderingTheorem.{u} := by
  intro hAC α
  obtain ⟨f, hf⟩ := hAC (fun A : {A : Set α // A.Nonempty} => A.1) (fun A => A.2)
  obtain ⟨r, hr, -⟩ := exists_wellOrder_of_choice_1908 f hf
  exact ⟨r, hr⟩

end Zermelo1908

end AC.Ch03
