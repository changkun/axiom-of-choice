import AC.Ch06.Lemmas

/-!
# 良序定理推出 Zorn 引理（定理 6.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。良序定理是定理的显式假设，证明按书中的论证写。

书中的证明：取偏序集 `P` 上的一个良序，记它的严格部分为 `≺`。沿 `≺` 用超限递归
（引理 6.1）定义子集 `C`：`p ∈ C` 当且仅当每个满足 `q ≺ p` 的 `q ∈ C` 都有 `q < p`。
`C` 是一条链，设 `u` 是它的上界。若 `u ≤ v` 且 `v ≠ u`，则 `C` 中每个 `q` 满足
`q ≤ u < v`，所以 `v ∈ C`，从而 `v ≤ u`，矛盾。所以 `u` 是极大元。

反方向（Zorn 引理推出选择公理）在库 `ACStrict` 中，见 `ACStrict.ac_of_zorn`。
-/

namespace AC.Ch06

universe u

/-- 定理 6.2：设良序定理成立，则每条链都有上界的偏序集有极大元。 -/
theorem zorn_of_wellOrdering : WellOrderingTheorem.{u} → ZornLemma.{u} := by
  intro hW α _ hchain
  -- 取 `α` 上的一个良序 `r`，`r` 是严格序 `≺`。
  obtain ⟨r, hr⟩ := hW α
  have := hr
  -- 超限递归：`C p` 当且仅当每个满足 `q ≺ p` 且 `C q` 的 `q` 都有 `q < p`。
  obtain ⟨C, hC, -⟩ := transfinite_recursion (C := fun _ => Prop) (IsWellOrder.wf (r := r))
    (fun p (IH : ∀ q, r q p → Prop) => ∀ q (h : r q p), IH q h → q < p)
  have hCiff : ∀ p, C p ↔ ∀ q, r q p → C q → q < p := fun p => Iff.of_eq (hC p)
  -- `C` 是链：`C` 中两个不同的元素按 `≺` 可比较，`≺` 中靠后的一个严格大于靠前的一个。
  have hch : IsChain (· ≤ ·) {p | C p} := by
    intro p hp q hq hpq
    rcases trichotomous_of r p q with h | h | h
    · exact Or.inl ((hCiff q).1 hq p h hp).le
    · exact absurd h hpq
    · exact Or.inr ((hCiff p).1 hp q h hq).le
  -- 链 `C` 的上界 `u` 是极大元。
  obtain ⟨u, hu⟩ := hchain {p | C p} hch
  refine ⟨u, fun v huv => ?_⟩
  by_contra hvu
  have hlt : u < v := lt_of_le_of_ne huv (Ne.symm hvu)
  -- `C` 中每个 `q` 满足 `q ≤ u < v`，所以 `v ∈ C`。
  have hv : C v := (hCiff v).2 fun q _ hq => lt_of_le_of_lt (hu hq) hlt
  exact hvu (le_antisymm (hu hv) huv)

end AC.Ch06
