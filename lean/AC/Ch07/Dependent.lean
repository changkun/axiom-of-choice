import Mathlib.Order.Defs.Unbundled
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Basic
import AC.Defs

/-!
# 依赖选择公理（定理 7.3 至 7.5）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。每个定理把所用的原理写成显式假设，
证明按正文的论证写，注释标出假设用在哪一步。

* 定理 7.3：选择公理给出 `g`，使 `x R g(x)`；再由递归定理得到序列。
* 定理 7.4：依赖选择公理用于有限的部分选择函数组成的集合 `P`，`s R t` 说 `t` 比 `s`
  多一项。定义域为 `k` 的函数写成 `Fin k → α`。
* 定理 7.5：在没有极小元的子集上用依赖选择公理，得到递降序列。
-/

namespace AC.Ch07

universe u

/-- 定理 7.3：在 ZF 中，选择公理推出依赖选择公理。 -/
theorem dependentChoice_of_ac : AxiomOfChoice.{u} → DependentChoice.{u} := by
  intro hAC α R hne hR
  -- 选择公理只用在这一步：`N x = {y | x R y}` 非空，取选择函数 `g`，`x R g(x)`。
  obtain ⟨g, hg⟩ := hAC (fun x => {y | R x y}) hR
  -- 取 `a ∈ α`，由递归定理，`f 0 = a`，`f (n + 1) = g (f n)`。
  obtain ⟨a⟩ := hne
  let f : ℕ → α := fun n => Nat.rec a (fun _ x => g x) n
  exact ⟨f, fun n => hg (f n)⟩

/-- 定理 7.4 的证明中的集合 `P`：定义域是某个自然数 `k` 的函数 `s`，并且 `s(i) ∈ A i`。 -/
def PartialChoice {α : Type u} (A : ℕ → Set α) : Type u :=
  {s : (k : ℕ) × (Fin k → α) // ∀ i : Fin s.1, s.2 i ∈ A i}

/-- 定理 7.4：在 ZF 中，依赖选择公理推出可数选择公理。 -/
theorem countableChoice_of_dependentChoice : DependentChoice.{u} → CountableChoice.{u} := by
  intro hDC α A hA
  -- `s R t`：`t` 的定义域比 `s` 的多一，并且 `t` 延拓 `s`。
  let R : PartialChoice A → PartialChoice A → Prop := fun s t =>
    t.1.1 = s.1.1 + 1 ∧ ∀ (i : ℕ) (hs : i < s.1.1) (ht : i < t.1.1), t.1.2 ⟨i, ht⟩ = s.1.2 ⟨i, hs⟩
  -- 空函数属于 `P`。
  have hne : Nonempty (PartialChoice A) := ⟨⟨⟨0, Fin.elim0⟩, fun i => i.elim0⟩⟩
  -- 每个 `s` 都能延长一项：`A k` 非空，取其中的 `a`，这是存在量词消去。
  have hR : ∀ s, ∃ t, R s t := by
    rintro ⟨⟨k, s⟩, hs⟩
    obtain ⟨a, ha⟩ := hA k
    refine ⟨⟨⟨k + 1, Fin.lastCases a s⟩, fun i => ?_⟩, rfl, fun i hi _ => ?_⟩
    · induction i using Fin.lastCases with
      | last => simpa using ha
      | cast j => simpa using hs j
    · exact Fin.lastCases_castSucc (motive := fun _ => α) (last := a) (cast := s) ⟨i, hi⟩
  -- 依赖选择公理只用在这一步：有序列 `s j`，相邻两项满足 `R`。
  obtain ⟨s, hs⟩ := hDC R hne hR
  -- `dom (s j) = dom (s 0) + j`。
  have hdom : ∀ j, (s j).1.1 = (s 0).1.1 + j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [(hs j).1, ih, add_assoc]
  -- `s j ⊆ s (j + l)`：各项两两相容。
  have hsub : ∀ j l (i : ℕ) (h₁ : i < (s j).1.1) (h₂ : i < (s (j + l)).1.1),
      (s (j + l)).1.2 ⟨i, h₂⟩ = (s j).1.2 ⟨i, h₁⟩ := by
    intro j l
    induction l with
    | zero => intro i h₁ h₂; rfl
    | succ l ih =>
      intro i h₁ h₂
      have h₃ : i < (s (j + l)).1.1 := by rw [hdom]; rw [hdom] at h₁; omega
      rw [← ih i h₁ h₃]
      exact (hs (j + l)).2 i h₃ h₂
  -- `f = ⋃ s j`：`f i` 取 `s (i + 1)` 在 `i` 处的值，`i` 在它的定义域中。
  have hi : ∀ i, i < (s (i + 1)).1.1 := fun i => by rw [hdom]; omega
  exact ⟨fun i => (s (i + 1)).1.2 ⟨i, hi i⟩, fun i => (s (i + 1)).2 ⟨i, hi i⟩⟩

/-- 定理 7.5：设依赖选择公理成立，`(P, <)` 是严格偏序集，没有序列使每个 `n` 都满足
`x (n + 1) < x n`。则 `P` 的每个非空子集 `S` 都有极小元。 -/
theorem exists_minimal_of_dependentChoice (hDC : DependentChoice.{u}) {P : Type u}
    (lt : P → P → Prop) [IsStrictOrder P lt]
    (hP : ¬ ∃ x : ℕ → P, ∀ n, lt (x (n + 1)) (x n)) :
    ∀ S : Set P, S.Nonempty → ∃ m ∈ S, ∀ s ∈ S, ¬ lt s m := by
  intro S hS
  by_contra hno
  push Not at hno
  -- 假设 `S` 没有极小元：每个 `x ∈ S` 都有 `y ∈ S` 使 `y < x`。
  have hR : ∀ x : S, ∃ y : S, lt y.1 x.1 := fun x => by
    obtain ⟨y, hy, hyx⟩ := hno x.1 x.2
    exact ⟨⟨y, hy⟩, hyx⟩
  -- 依赖选择公理只用在这一步：在 `S` 上令 `x R y` 当且仅当 `y < x`，得到递降序列。
  obtain ⟨x, hx⟩ := hDC (fun x y : S => lt y.1 x.1) hS.to_subtype hR
  exact hP ⟨fun n => (x n).1, hx⟩

end AC.Ch07
