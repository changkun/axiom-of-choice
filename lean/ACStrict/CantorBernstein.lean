import ACStrict.Cantor

/-!
# Cantor–Bernstein 定理（定理 0.5.8）

单射和双射以图像给出（`ACStrict.IsInjection`、`ACStrict.IsBijection`），集合写成谓词。
证明照书中的论证：`C₀ = X ∖ g[Y]`，`Cₙ₊₁ = g[f[Cₙ]]`，`C` 是它们的并；
`h` 在 `C` 上取 `f`，在 `C` 之外取 `g` 的逆。

排中律是定理的假设 `em`，用在两件事上：判断 `x ∈ C` 是否成立（说明 `h` 是函数的图像
和说明 `h` 是满射时各用一次），以及由 `x ∉ C₀` 得到 `x ∈ g[Y]`。
-/

namespace ACStrict

universe u v

/-- 定理 0.5.8 证明中的 `Cₙ`：`C₀ = X ∖ g[Y]`，`Cₙ₊₁ = g[f[Cₙ]]`。
`F`、`G` 是 `f`、`g` 的图像，由对 `n` 的递归定义。 -/
def cbStage {X : Type u} {Y : Type v} (F : X → Y → Prop) (G : Y → X → Prop) :
    Nat → X → Prop
  | 0 => fun x => ¬ ∃ y, G y x
  | n + 1 => fun x => ∃ x', cbStage F G n x' ∧ ∃ y, F x' y ∧ G y x

/-- 定理 0.5.8（Cantor–Bernstein 定理）：设排中律成立。如果有从 `X` 到 `Y` 的单射，
也有从 `Y` 到 `X` 的单射，那么有从 `X` 到 `Y` 的双射。 -/
theorem cantor_bernstein (em : ∀ p : Prop, p ∨ ¬p) {X : Type u} {Y : Type v}
    (hXY : ∃ F : X → Y → Prop, IsInjection F) (hYX : ∃ G : Y → X → Prop, IsInjection G) :
    ∃ H : X → Y → Prop, IsBijection H := by
  obtain ⟨F, hFf, hFi⟩ := hXY
  obtain ⟨G, hGf, hGi⟩ := hYX
  -- `C` 是各个 `Cₙ` 的并。
  let C : X → Prop := fun x => ∃ n, cbStage F G n x
  -- `h(x) = f(x)`（`x ∈ C`），`h(x) = g⁻¹(x)`（`x ∉ C`）。
  refine ⟨fun x y => (C x ∧ F x y) ∨ (¬ C x ∧ G y x), ⟨?_, ?_⟩, ?_⟩
  · -- `h` 是函数的图像。
    intro x
    cases em (C x) with
    | inl hC =>
      obtain ⟨y, hy, hyu⟩ := hFf x
      refine ⟨y, Or.inl ⟨hC, hy⟩, ?_⟩
      intro y' hy'
      cases hy' with
      | inl h => exact hyu y' h.2
      | inr h => exact absurd hC h.1
    | inr hC =>
      -- `x ∉ C₀`，所以 `x ∈ g[Y]`。
      have hg : ∃ y, G y x := by
        cases em (∃ y, G y x) with
        | inl h => exact h
        | inr h => exact (hC ⟨0, h⟩).elim
      obtain ⟨y, hy⟩ := hg
      refine ⟨y, Or.inr ⟨hC, hy⟩, ?_⟩
      intro y' hy'
      cases hy' with
      | inl h => exact absurd h.1 hC
      | inr h => exact hGi y' y x h.2 hy
  · -- `h` 是单射。
    intro x x' y hx hx'
    cases hx with
    | inl hx =>
      cases hx' with
      | inl hx' => exact hFi x x' y hx.2 hx'.2
      | inr hx' =>
        -- `x ∈ Cₙ`，`x' = g(f(x)) ∈ Cₙ₊₁`，与 `x' ∉ C` 矛盾。
        obtain ⟨n, hn⟩ := hx.1
        exact (hx'.1 ⟨n + 1, x, hn, y, hx.2, hx'.2⟩).elim
    | inr hx =>
      cases hx' with
      | inl hx' =>
        obtain ⟨n, hn⟩ := hx'.1
        exact (hx.1 ⟨n + 1, x', hn, y, hx'.2, hx.2⟩).elim
      | inr hx' =>
        -- `x = g(y) = x'`。
        obtain ⟨z, _, hzu⟩ := hGf y
        exact (hzu x hx.2).trans (hzu x' hx'.2).symm
  · -- `h` 是满射。
    intro y
    obtain ⟨x, hx, _⟩ := hGf y
    cases em (C x) with
    | inr hC => exact ⟨x, Or.inr ⟨hC, hx⟩⟩
    | inl hC =>
      obtain ⟨n, hn⟩ := hC
      cases n with
      | zero => exact (hn ⟨y, hx⟩).elim
      | succ m =>
        -- `g(y) ∈ Cₘ₊₁`：有 `x' ∈ Cₘ` 使 `g(y) = g(f(x'))`，所以 `y = f(x') = h(x')`。
        obtain ⟨x', hx', y', hFy', hGy'⟩ := hn
        have hyy : y' = y := hGi y' y x hGy' hx
        subst hyy
        exact ⟨x', Or.inl ⟨⟨m, hx'⟩, hFy'⟩⟩

/-- info: 'ACStrict.cantor_bernstein' does not depend on any axioms -/
#guard_msgs in #print axioms cantor_bernstein

end ACStrict
