import AC.Ch06.Lemmas
import AC.Ch38.Countable

/-!
# 可数集上的良基关系与 bar 递归（引理 43.1、定义 43.2、定理 43.5）

* 引理 43.1：`wellFounded_of_isCountable`。可数是第 0.5 节的 `AC.Sec05.IsCountable`，良基关系按定义 5.6 写成
  结论：每个非空子集有极小元。正文取单射 `h : X → ℕ`，在满足条件的元素中取 `h` 值最小的一个；这里用定义 0.5.3
  的双射给出的满射 `g : ℕ → X`（`AC.Ch38.exists_enumeration`），取使 `g k` 满足条件的最小的 `k`（`Nat.find`），
  它就是 `h` 值最小的那个元素的编号。
* 定义 43.2：有限序列是 `List ℕ`，`|s|` 是 `s.length`，`s⌢u` 是 `s ++ [u]`，`ŝ` 是 `extendZero s`。
* 定理 43.5：`barRecursion_existsUnique`，照正文的步骤：`≺` 没有无穷递降序列，由引理 43.1 是良基关系，
  经 Mathlib 的 `WellFounded.wellFounded_iff_has_min` 换成 Lean 的 `WellFounded`，再沿 `≺` 递归：第 6 章的
  `AC.Ch06.transfinite_recursion` 只要求良基关系，比引理 6.1 一般，存在性来自 `WellFounded.fix`，唯一性由
  良基归纳得到；正文在定理 5.9 之后指出这种递归。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean
没有检查选择公理的使用。
-/

namespace AC.Ch43

universe u

open AC.Sec05

/-- 引理 43.1：`X` 可数，`R` 是 `X` 上的关系，不存在序列 `x` 使每个 `n` 都满足 `x (n+1) R x n`。则 `R` 是良基
关系：`X` 的每个非空子集 `S` 有 `R` 极小元。照正文：设 `S` 没有极小元，`x₀` 取 `S` 中编号最小的元素，
`x_{n+1}` 取满足 `y R x_n` 的 `y ∈ S` 中编号最小的一个，得到无穷递降序列。 -/
theorem wellFounded_of_isCountable {X : Type u} (hX : IsCountable X) (R : X → X → Prop)
    (hR : ¬ ∃ x : ℕ → X, ∀ n, R (x (n + 1)) (x n)) :
    ∀ S : Set X, S.Nonempty → ∃ m ∈ S, ∀ b ∈ S, ¬ R b m := by
  classical
  intro S hS
  by_contra hno
  -- 设 `S` 没有极小元：每个 `x ∈ S` 都有 `y ∈ S` 使 `y R x`。
  have hdesc : ∀ m ∈ S, ∃ b ∈ S, R b m := fun m hm => by
    by_contra h
    exact hno ⟨m, hm, fun b hb hbm => h ⟨b, hb, hbm⟩⟩
  -- 取定编号：`g : ℕ → X` 是满射。
  obtain ⟨x, hx⟩ := hS
  obtain ⟨g, hg⟩ := AC.Ch38.exists_enumeration hX ⟨x⟩
  -- 对 `x ∈ S`，`next x` 是满足 `y R x` 的 `y ∈ S` 中编号最小的一个。
  have hnext : ∀ x : S, ∃ k, g k ∈ S ∧ R (g k) x := fun x => by
    obtain ⟨b, hb, hbx⟩ := hdesc x.1 x.2
    obtain ⟨k, rfl⟩ := hg b
    exact ⟨k, hb, hbx⟩
  let next : S → S := fun x => ⟨g (Nat.find (hnext x)), (Nat.find_spec (hnext x)).1⟩
  -- `x₀` 是 `S` 中编号最小的元素。
  have hfirst : ∃ k, g k ∈ S := by
    obtain ⟨k, hk⟩ := hg x
    exact ⟨k, hk ▸ hx⟩
  let x₀ : S := ⟨g (Nat.find hfirst), Nat.find_spec hfirst⟩
  -- 由递归定理，`x 0 = x₀`，`x (n+1) = next (x n)`，这是无穷递降序列。
  let seq : ℕ → S := fun n => Nat.rec x₀ (fun _ y => next y) n
  exact hR ⟨fun n => (seq n).1, fun n => (Nat.find_spec (hnext (seq n))).2⟩

/-- 定义 43.2 所用（43.5 节）：在有限序列 `s` 后面补上无穷多个 `0` 得到的序列 `ŝ`。 -/
def extendZero (s : List ℕ) : ℕ → ℕ := fun n => s.getD n 0

/-- 定理 43.5 的假设（43.5 节）：`Y : ℕ^ℕ → ℕ` 连续，即对每个 `α` 有 `m`，凡是前 `m` 项与 `α` 相同的 `β` 都满足 `Y(β) = Y(α)`。 -/
def IsContinuousFunctional (Y : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ α : ℕ → ℕ, ∃ m, ∀ β : ℕ → ℕ, (∀ i < m, β i = α i) → Y β = Y α

/-- 定义 43.2：`F` 由 `Y`、`G`、`H` 经 bar 递归定义：`Y(ŝ) < |s|` 时 `F(s) = G(s)`，否则
`F(s) = H(λu. F(s⌢u), s)`。 -/
def IsBarRecursion (Y : (ℕ → ℕ) → ℕ) (G : List ℕ → ℕ) (H : (ℕ → ℕ) → List ℕ → ℕ)
    (F : List ℕ → ℕ) : Prop :=
  ∀ s, F s = if Y (extendZero s) < s.length then G s else H (fun u => F (s ++ [u])) s

/-- 定理 43.5 的证明中的关系 `≺`：`t ≺ s` 当且仅当 `s` 没有截止，并且 `t = s⌢u` 对某个 `u` 成立。 -/
def barPred (Y : (ℕ → ℕ) → ℕ) (t s : List ℕ) : Prop :=
  ¬ Y (extendZero s) < s.length ∧ ∃ u, t = s ++ [u]

/-- 定理 43.5 的证明所用：`l₁` 是 `l₂` 的前段，`i < |l₁|` 时两者的第 `i` 项相同。 -/
theorem getD_of_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  have hi₂ : i < l₂.length := lt_of_lt_of_le hi h.length_le
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi₂,
    Option.getD_some]
  exact h.getElem hi

/-- 定理 43.5 的证明：`Y` 连续时，没有序列 `s₀ ≻ s₁ ≻ ⋯`。各个 `s_k` 的并是 `α`，取连续性给出的 `m`，
再取 `k` 使 `|s_k| ≥ m` 并且 `|s_k| > Y(α)`，则 `Y(ŝ_k) = Y(α) < |s_k|`，`s_k` 截止，矛盾。 -/
theorem barPred_no_descending {Y : (ℕ → ℕ) → ℕ} (hY : IsContinuousFunctional Y) :
    ¬ ∃ s : ℕ → List ℕ, ∀ k, barPred Y (s (k + 1)) (s k) := by
  rintro ⟨s, hs⟩
  -- `s_{k+1} = s_k⌢u_k`，所以 `|s_k| ≥ k`，`s_k` 是 `s_{k+j}` 的前段。
  have hlen : ∀ k, k ≤ (s k).length := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      obtain ⟨u, hu⟩ := (hs k).2
      rw [hu, List.length_append, List.length_singleton]
      omega
  have hpre : ∀ k j, s k <+: s (k + j) := by
    intro k j
    induction j with
    | zero => exact List.prefix_refl _
    | succ j ih =>
      obtain ⟨u, hu⟩ := (hs (k + j)).2
      rw [← Nat.add_assoc, hu]
      exact ih.trans (List.prefix_append _ _)
  -- `α` 是各个 `s_k` 的并：`α(i)` 是 `s_{i+1}` 的第 `i` 项。
  let α : ℕ → ℕ := fun i => extendZero (s (i + 1)) i
  have hagree : ∀ k, ∀ i < (s k).length, extendZero (s k) i = α i := by
    intro k i hi
    have h₁ : s k <+: s (max k (i + 1)) := by
      have := hpre k (max k (i + 1) - k)
      rwa [Nat.add_sub_cancel' (le_max_left _ _)] at this
    have h₂ : s (i + 1) <+: s (max k (i + 1)) := by
      have := hpre (i + 1) (max k (i + 1) - (i + 1))
      rwa [Nat.add_sub_cancel' (le_max_right _ _)] at this
    have hi₂ : i < (s (i + 1)).length := lt_of_lt_of_le (Nat.lt_succ_self i) (hlen (i + 1))
    show (s k).getD i 0 = (s (i + 1)).getD i 0
    rw [getD_of_prefix h₁ hi, getD_of_prefix h₂ hi₂]
  -- 由连续性取 `m`，再取 `k = m + Y(α) + 1`。
  obtain ⟨m, hm⟩ := hY α
  let k := m + Y α + 1
  have hk : Y (extendZero (s k)) = Y α :=
    hm _ fun i hi => hagree k i (lt_of_lt_of_le hi (le_trans (by omega) (hlen k)))
  exact (hs k).1 (by rw [hk]; exact lt_of_lt_of_le (by omega) (hlen k))

/-- 定理 43.5 的证明所用：有限序列组成的集合 `ℕ^{<ℕ}` 可数（Mathlib 的编号 `Denumerable.eqv`）。 -/
theorem isCountable_list : IsCountable (List ℕ) := Or.inr ⟨Denumerable.eqv (List ℕ)⟩

/-- 定理 43.5（连续的 `Y` 的 bar 递归）：`Y` 连续，则对每个 `G`、`H` 恰有一个函数 `F` 由 `Y`、`G`、`H` 经
bar 递归定义。照正文的步骤：`≺` 没有无穷递降序列，`ℕ^{<ℕ}` 可数，由引理 43.1 它是良基关系，经
`WellFounded.wellFounded_iff_has_min` 换成 Lean 的 `WellFounded`；定义 43.2 的等式把 `F(s)` 写成 `F` 在满足
`t ≺ s` 的 `t` 上的值的函数，沿 `≺` 递归由第 6 章的 `AC.Ch06.transfinite_recursion` 恰有一个这样的 `F`：它只要求
良基关系，比引理 6.1 一般，存在性来自 `WellFounded.fix`，唯一性由良基归纳得到。 -/
theorem barRecursion_existsUnique {Y : (ℕ → ℕ) → ℕ} (hY : IsContinuousFunctional Y)
    (G : List ℕ → ℕ) (H : (ℕ → ℕ) → List ℕ → ℕ) : ∃! F, IsBarRecursion Y G H F := by
  -- `≺` 是良基关系。
  have hwf : WellFounded (barPred Y) := WellFounded.wellFounded_iff_has_min.2
    (wellFounded_of_isCountable isCountable_list (barPred Y) (barPred_no_descending hY))
  -- 定义 43.2 的等式右边只用到 `F` 在 `s⌢u ≺ s` 上的值。
  let step : ∀ s : List ℕ, (∀ t, barPred Y t s → ℕ) → ℕ := fun s rec =>
    if h : Y (extendZero s) < s.length then G s else H (fun u => rec (s ++ [u]) ⟨h, u, rfl⟩) s
  obtain ⟨F, hF, huniq⟩ := AC.Ch06.transfinite_recursion (C := fun _ => ℕ) hwf step
  refine ⟨F, fun s => ?_, fun F' hF' => huniq F' fun s => ?_⟩
  · rw [hF s]
    simp only [step]
    split_ifs <;> rfl
  · rw [hF' s]
    simp only [step]
    split_ifs <;> rfl

end AC.Ch43
