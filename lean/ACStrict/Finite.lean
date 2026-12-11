import ACStrict.Basic

/-!
# 有限选择（定理 1.1）

有限多个非空集合的选择函数不需要选择公理。

* `IsFinite`：定义 0.5.2 的有限集，即与某个自然数 `n = {0, …, n-1}` 等势的集合。
  `n` 写成 `Fin n`，双射写成图像。
* `finite_choice_fin`：定理 1.1 证明中对 `n` 的归纳。指标是 `0, …, n-1`，归纳步在最后
  加入指标 `n`。`Fin n` 中的比较由计算判定，所以不用排中律。
* `finite_choice`：定理 1.1。由从 `Fin n` 到 `I` 的双射和上面的归纳得到选择函数，
  与书中的证明一样。不用排中律。
* `finite_choice_list`：定理 1.1 的另一种写法，有限的指标集写成列出它全部元素的列表。
  归纳步要判断一个指标是不是新加入的那个，这一步用排中律，它是定理的假设 `em`。
-/

namespace ACStrict

universe u

/-- 定义 0.5.2（有限集）：`I` 与某个自然数 `n` 等势。双射以图像 `G` 给出：
每个 `k : Fin n` 恰对应一个 `i`，每个 `i` 恰有一个 `k` 与它对应。 -/
def IsFinite (I : Type u) : Prop :=
  ∃ n : Nat, ∃ G : Fin n → I → Prop,
    (∀ k, ∃ i, G k i ∧ ∀ i', G k i' → i' = i) ∧
    ∀ i, ∃ k, G k i ∧ ∀ k', G k' i → k' = k

/-- 定理 1.1 证明中的归纳：`n` 个非空集合 `S 0, …, S (n-1)` 有选择函数，
它是一个函数 `f : Fin n → α`。 -/
theorem finite_choice_fin (n : Nat) {α : Type u} (S : Fin n → α → Prop)
    (h : ∀ k, ∃ x, S k x) : ∃ f : Fin n → α, ∀ k, S k (f k) := by
  induction n with
  | zero => exact ⟨fun k => k.elim0, fun k => k.elim0⟩
  | succ n ih =>
    -- 由归纳假设，前 `n` 个集合有选择函数 `g`。
    obtain ⟨g, hg⟩ := ih (fun k => S ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) (fun k => h _)
    -- 最后一个集合 `S n` 非空，取它的一个元素 `x`。
    obtain ⟨x, hx⟩ := h ⟨n, Nat.lt_succ_self n⟩
    -- `f = g ∪ {(n, x)}`：在前 `n` 个指标上等于 `g`，在 `n` 处取 `x`。
    refine ⟨fun k => if hk : k.val < n then g ⟨k.val, hk⟩ else x, ?_⟩
    intro k
    show S k (if hk : k.val < n then g ⟨k.val, hk⟩ else x)
    split
    · exact hg ⟨k.val, _⟩
    · next hk =>
      have hkn : k = ⟨n, Nat.lt_succ_self n⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ k.isLt) (Nat.le_of_not_lt hk))
      subst hkn
      exact hx

/-- info: 'ACStrict.finite_choice_fin' does not depend on any axioms -/
#guard_msgs in #print axioms finite_choice_fin

/-- 定理 1.1（有限选择）：`I` 是有限集，每个 `S i` 非空，则集合族 `S` 有选择函数。 -/
theorem finite_choice {I α : Type u} (hI : IsFinite I) (S : I → α → Prop)
    (h : ∀ i, ∃ x, S i x) : ∃ F, IsChoice S F := by
  -- 取 `n` 和从 `Fin n` 到 `I` 的双射 `G`，它就是书中的 `h`。
  obtain ⟨n, G, hG, hGinv⟩ := hI
  -- 集合族 `(A (h k))`：第 `k` 个集合由满足 `G k i` 和 `S i x` 的 `x` 组成。
  -- 由归纳得到它的选择函数 `u`。
  obtain ⟨u, hu⟩ := finite_choice_fin n (fun k x => ∃ i, G k i ∧ S i x) (fun k =>
    match hG k with
    | ⟨i, hi, _⟩ => match h i with
      | ⟨x, hx⟩ => ⟨x, i, hi, hx⟩)
  -- `F = u ∘ h⁻¹`，写成图像：`F i x` 当且仅当有 `k` 使 `G k i` 并且 `u k = x`。
  refine ⟨fun i x => ∃ k, G k i ∧ u k = x, ?_, ?_⟩
  · intro i
    obtain ⟨k, hk, hku⟩ := hGinv i
    refine ⟨u k, ⟨k, hk, rfl⟩, ?_⟩
    intro y ⟨k', hk', hy⟩
    subst hy
    have hkk : k' = k := hku k' hk'
    subst hkk
    rfl
  · intro i x ⟨k, hk, hx⟩
    subst hx
    obtain ⟨i', hi', hS⟩ := hu k
    obtain ⟨j, _, hj⟩ := hG k
    have hij : i = i' := (hj i hk).trans (hj i' hi').symm
    subst hij
    exact hS

/-- info: 'ACStrict.finite_choice' does not depend on any axioms -/
#guard_msgs in #print axioms finite_choice

/-- 定理 1.1（有限选择，列表形式）：设排中律成立。列表 `l` 列出 `I` 的全部元素
（可以重复），每个 `S i` 非空，则集合族 `S` 有选择函数。 -/
theorem finite_choice_list (em : ∀ p : Prop, p ∨ ¬p) {I α : Type u} (S : I → α → Prop)
    (l : List I) (hl : ∀ i, i ∈ l) (h : ∀ i, ∃ x, S i x) : ∃ F, IsChoice S F := by
  -- 对列表归纳，证明更一般的命题：`F` 在 `l` 中的每个指标上恰取一个值。
  have key : ∀ l : List I, ∃ F : I → α → Prop,
      (∀ i, i ∈ l → ∃ x, F i x ∧ ∀ y, F i y → y = x) ∧ ∀ i x, F i x → S i x := by
    intro l
    induction l with
    | nil =>
      refine ⟨fun _ _ => False, ?_, ?_⟩
      · intro i hi
        nomatch hi
      · intro i x hF
        exact hF.elim
    | cons a t ih =>
      obtain ⟨F, hFt, hFS⟩ := ih
      obtain ⟨x₀, hx₀⟩ := h a
      -- 在 `a` 处取 `x₀`，在其他指标处沿用 `F`。判断 `i` 是不是 `a` 要用排中律。
      refine ⟨fun i x => (i = a ∧ x = x₀) ∨ (¬ i = a ∧ F i x), ?_, ?_⟩
      · intro i hi
        cases em (i = a) with
        | inl hia =>
          refine ⟨x₀, Or.inl ⟨hia, rfl⟩, ?_⟩
          intro y hy
          cases hy with
          | inl h1 => exact h1.2
          | inr h2 => exact absurd hia h2.1
        | inr hia =>
          have hit : i ∈ t := by
            cases hi with
            | head => exact absurd rfl hia
            | tail _ h' => exact h'
          obtain ⟨x, hx, hxu⟩ := hFt i hit
          refine ⟨x, Or.inr ⟨hia, hx⟩, ?_⟩
          intro y hy
          cases hy with
          | inl h1 => exact absurd h1.1 hia
          | inr h2 => exact hxu y h2.2
      · intro i x hF
        cases hF with
        | inl h1 =>
          obtain ⟨hia, hx⟩ := h1
          subst hia
          subst hx
          exact hx₀
        | inr h2 => exact hFS i x h2.2
  obtain ⟨F, hF, hFS⟩ := key l
  exact ⟨F, fun i => hF i (hl i), hFS⟩

/-- info: 'ACStrict.finite_choice_list' does not depend on any axioms -/
#guard_msgs in #print axioms finite_choice_list

end ACStrict
