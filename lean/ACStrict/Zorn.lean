import ACStrict.Basic

/-!
# Zorn 引理推出选择公理（定理 6.2 的反方向）

按书中的证明：偏序集取所有部分选择函数（以图像给出），按包含关系排序。
一条链的并是它的上界。Zorn 引理给出一个极大元，它在每个指标上都有定义，
否则可以再添一个有序对，与极大性矛盾。

用到的逻辑原理：

* 排中律，写成假设 `em`，用在"极大元在指标 `i` 处是否已有定义"这一步。
* `propext` 和 `Quot.sound`（后者经由函数外延性 `funext`）只出现在包含关系的
  反对称性中：互相包含的两个部分选择函数相等。它们对应集合的外延公理。
-/

namespace ACStrict

universe u

/-- 定理 6.2 中的偏序：`le` 是 `P` 上自反、传递、反对称的关系。 -/
structure IsPartialOrder {P : Type u} (le : P → P → Prop) : Prop where
  /-- 自反性。 -/
  refl : ∀ a, le a a
  /-- 传递性。 -/
  trans : ∀ a b c, le a b → le b c → le a c
  /-- 反对称性。 -/
  antisymm : ∀ a b, le a b → le b a → a = b

/-- 定义 6.1：子集 `C` 是偏序 `le` 中的链，即 `C` 中任意两个元素可以比较。 -/
def IsChain {P : Type u} (le : P → P → Prop) (C : P → Prop) : Prop :=
  ∀ a b, C a → C b → le a b ∨ le b a

/-- 定理 6.2：若偏序集的每条链都有上界，则它有极大元。 -/
def ZornLemma : Prop :=
  ∀ (P : Type u) (le : P → P → Prop), IsPartialOrder le →
    (∀ C : P → Prop, IsChain le C → ∃ u, ∀ a, C a → le a u) → ∃ m, ∀ a, le m a → a = m

/-- 定理 6.2 反方向的证明：集合族 `S` 的部分选择函数，以图像给出，在每个指标上至多取一个值，并且只取 `S i` 中的元素。 -/
abbrev PartialChoice {I α : Type u} (S : I → α → Prop) : Type u :=
  {F : I → α → Prop // (∀ i x y, F i x → F i y → x = y) ∧ ∀ i x, F i x → S i x}

/-- 定理 6.2 反方向的证明：部分选择函数之间的包含关系，`F` 的图像包含在 `G` 的图像中。 -/
def PartialChoice.le {I α : Type u} {S : I → α → Prop} (F G : PartialChoice S) : Prop :=
  ∀ i x, F.1 i x → G.1 i x

/-- 定理 6.2 反方向的证明：包含关系是部分选择函数上的偏序；反对称性用到外延性。 -/
theorem partialChoice_isPartialOrder {I α : Type u} {S : I → α → Prop} :
    IsPartialOrder (PartialChoice.le (S := S)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F i x hx
    exact hx
  · intro F G H hFG hGH i x hx
    exact hGH i x (hFG i x hx)
  · intro F G hFG hGF
    obtain ⟨f, hf⟩ := F
    obtain ⟨g, hg⟩ := G
    -- 集合的外延性：互相包含的两个图像相等。
    have hfg : f = g :=
      funext fun i => funext fun x => propext ⟨hFG i x, hGF i x⟩
    subst hfg
    rfl

/-- info: 'ACStrict.partialChoice_isPartialOrder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms partialChoice_isPartialOrder

/-- 定理 6.2 反方向的证明：部分选择函数组成的链有上界，即链中所有图像的并。 -/
theorem partialChoice_chain_bound {I α : Type u} {S : I → α → Prop}
    (C : PartialChoice S → Prop) (hC : IsChain PartialChoice.le C) :
    ∃ u, ∀ a, C a → PartialChoice.le a u := by
  refine ⟨⟨fun i x => ∃ F, C F ∧ F.1 i x, ?_, ?_⟩, ?_⟩
  · intro i x y ⟨F, hF, hFx⟩ ⟨G, hG, hGy⟩
    cases hC F G hF hG with
    | inl hFG => exact G.2.1 i x y (hFG i x hFx) hGy
    | inr hGF => exact F.2.1 i x y hFx (hGF i y hGy)
  · intro i x ⟨F, _, hFx⟩
    exact F.2.2 i x hFx
  · intro F hF i x hFx
    exact ⟨F, hF, hFx⟩

/-- info: 'ACStrict.partialChoice_chain_bound' does not depend on any axioms -/
#guard_msgs in #print axioms partialChoice_chain_bound

/-- 定理 6.2 反方向：设排中律成立，则 Zorn 引理推出选择公理。 -/
theorem ac_of_zorn (em : ∀ p : Prop, p ∨ ¬p) : ZornLemma.{u} → AxiomOfChoice.{u} := by
  intro hZ I α S hS
  obtain ⟨m, hm⟩ := hZ (PartialChoice S) PartialChoice.le partialChoice_isPartialOrder
    partialChoice_chain_bound
  refine ⟨m.1, ?_, m.2.2⟩
  intro i
  cases em (∃ x, m.1 i x) with
  | inl hex =>
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, hx, fun y hy => m.2.1 i y x hy hx⟩
  | inr hne =>
    -- `m` 在 `i` 处没有定义。取 `x₀ ∈ S i`，把 `(i, x₀)` 加入 `m`。
    obtain ⟨x₀, hx₀⟩ := hS i
    have hsv : ∀ j y z, (m.1 j y ∨ (j = i ∧ y = x₀)) → (m.1 j z ∨ (j = i ∧ z = x₀)) →
        y = z := by
      intro j y z hy hz
      cases hy with
      | inl hy =>
        cases hz with
        | inl hz => exact m.2.1 j y z hy hz
        | inr hz =>
          obtain ⟨hji, _⟩ := hz
          subst hji
          exact absurd ⟨y, hy⟩ hne
      | inr hy =>
        cases hz with
        | inl hz =>
          obtain ⟨hji, _⟩ := hy
          subst hji
          exact absurd ⟨z, hz⟩ hne
        | inr hz => exact hy.2.trans hz.2.symm
    have hsel : ∀ j y, (m.1 j y ∨ (j = i ∧ y = x₀)) → S j y := by
      intro j y hy
      cases hy with
      | inl hy => exact m.2.2 j y hy
      | inr hy =>
        obtain ⟨hji, hyx⟩ := hy
        subst hji
        subst hyx
        exact hx₀
    -- 由极大性，扩张后的部分选择函数等于 `m`，所以 `m` 在 `i` 处取 `x₀`，矛盾。
    have hGm := hm ⟨fun j y => m.1 j y ∨ (j = i ∧ y = x₀), hsv, hsel⟩ (fun _ _ hy => Or.inl hy)
    have hval := congrArg (fun G : PartialChoice S => G.1 i x₀) hGm
    have hmx : m.1 i x₀ := Eq.mp hval (Or.inr ⟨rfl, rfl⟩)
    exact absurd ⟨x₀, hmx⟩ hne

/-- info: 'ACStrict.ac_of_zorn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ac_of_zorn

end ACStrict
