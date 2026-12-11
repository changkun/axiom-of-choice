import Mathlib.Algebra.Ring.Parity
import Mathlib.Basic.Denumerable
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.EquivFin

/-!
# 无穷博弈与策略（定义 14.1、14.2，引理 14.1、14.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

第 24 章沿用这里的说法和记号，本文件的定义因此对任意的招的集合 `M` 写出：

* 对局是 `ℕ → M` 的元素；有限序列是列表 `List M`，`restrict x n` 是 `x↾n`。
* 博弈 `G(A)` 由获胜集 `A : Set (ℕ → M)` 决定，不另设对象。
* `StrategyI M`、`StrategyII M`：I 和 II 的策略，定义域分别是长度为偶数、奇数的有限序列。
* `FollowsI`、`FollowsII`：对局服从策略；`IsWinningI`、`IsWinningII`：必胜策略；
  `IsDetermined`：有一方有必胜策略的博弈（第 24 章称为决定的）。
* `seqOf next`：第 `n` 项是 `next` 在前 `n` 项上的值的序列，前 `n` 项对 `n` 递归确定。
  `playI σ y` 是 `σ * y`，`playII x τ` 是 `x * τ`。
-/

namespace AC.Ch14

universe u

variable {M : Type u}

/-! ## 有限序列与按规则确定的序列 -/

/-- 定义 14.1 之前：序列 `x` 的前 `n` 项组成的有限序列 `x↾n`，即列表 `[x 0, …, x (n - 1)]`。 -/
def restrict (x : ℕ → M) (n : ℕ) : List M := (List.range n).map x

/-- 定义 14.1 之前：`x↾n` 的长度是 `n`。 -/
@[simp] theorem length_restrict (x : ℕ → M) (n : ℕ) : (restrict x n).length = n := by
  simp [restrict]

/-- 定义 14.1 之前：`x↾(n+1)` 是 `x↾n` 后面接上 `x n`。 -/
theorem restrict_succ (x : ℕ → M) (n : ℕ) : restrict x (n + 1) = restrict x n ++ [x n] := by
  simp [restrict, List.range_succ]

/-- 定义 14.1 之前：在前 `n` 项上相同的两个序列，前 `n` 项组成的有限序列相同。 -/
theorem restrict_congr {x x' : ℕ → M} {n : ℕ} (h : ∀ m, m < n → x m = x' m) :
    restrict x n = restrict x' n :=
  List.map_congr_left fun m hm => h m (List.mem_range.1 hm)

/-- 定义 14.2 之后：规则 `next` 给出的序列的前 `n` 项，对 `n` 递归确定：空序列，以后每次接上
`next` 在已有各项上的值。 -/
def prefixOf (next : List M → M) : ℕ → List M
  | 0 => []
  | n + 1 => prefixOf next n ++ [next (prefixOf next n)]

/-- 定义 14.2 之后：规则 `next` 给出的序列，第 `n` 项是 `next` 在前 `n` 项上的值。 -/
def seqOf (next : List M → M) (n : ℕ) : M := next (prefixOf next n)

/-- 定义 14.2 之后：`seqOf next` 的前 `n` 项就是 `prefixOf next n`。 -/
theorem restrict_seqOf (next : List M → M) (n : ℕ) :
    restrict (seqOf next) n = prefixOf next n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [restrict_succ, ih]; rfl

/-- 定义 14.2 之后（递归定理的存在部分）：`seqOf next` 的第 `n` 项是 `next` 在它的前 `n` 项上的值。 -/
theorem seqOf_eq (next : List M → M) (n : ℕ) :
    seqOf next n = next (restrict (seqOf next) n) := by
  rw [restrict_seqOf]; rfl

/-- 定义 14.2 之后（递归定理的唯一部分）：每一项都是 `next` 在此前各项上的值的序列，就是 `seqOf next`。 -/
theorem eq_seqOf {next : List M → M} {x : ℕ → M} (h : ∀ n, x n = next (restrict x n)) :
    x = seqOf next := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [h n, seqOf_eq]
    exact congrArg next (restrict_congr ih)

/-! ## 策略 -/

/-- 定义 14.2：轮到 I 出招时的局面，即长度为偶数的有限序列。 -/
abbrev PosI (M : Type u) : Type u := {p : List M // Even p.length}

/-- 定义 14.2：轮到 II 出招时的局面，即长度为奇数的有限序列。 -/
abbrev PosII (M : Type u) : Type u := {p : List M // Odd p.length}

/-- 定义 14.2：I 的策略，定义在长度为偶数的全体有限序列上、值属于 `M` 的函数。 -/
abbrev StrategyI (M : Type u) : Type u := PosI M → M

/-- 定义 14.2：II 的策略，定义在长度为奇数的全体有限序列上、值属于 `M` 的函数。 -/
abbrev StrategyII (M : Type u) : Type u := PosII M → M

/-- 定义 14.2：对局 `x` 的前 `2k` 项组成的局面，轮到 I 出招。 -/
def posI (x : ℕ → M) (k : ℕ) : PosI M :=
  ⟨restrict x (2 * k), by rw [length_restrict]; exact even_two_mul k⟩

/-- 定义 14.2：对局 `x` 的前 `2k + 1` 项组成的局面，轮到 II 出招。 -/
def posII (x : ℕ → M) (k : ℕ) : PosII M :=
  ⟨restrict x (2 * k + 1), by rw [length_restrict]; exact odd_two_mul_add_one k⟩

/-- 定义 14.2：对局 `x` 服从 I 的策略 `σ`：对每个 `k`，`x (2k) = σ (x↾2k)`。 -/
def FollowsI (σ : StrategyI M) (x : ℕ → M) : Prop := ∀ k, x (2 * k) = σ (posI x k)

/-- 定义 14.2：对局 `x` 服从 II 的策略 `τ`：对每个 `k`，`x (2k + 1) = τ (x↾(2k + 1))`。 -/
def FollowsII (τ : StrategyII M) (x : ℕ → M) : Prop := ∀ k, x (2 * k + 1) = τ (posII x k)

/-- 定义 14.2：`σ` 是 I 在博弈 `G(A)` 中的必胜策略：服从 `σ` 的每个对局都属于 `A`。 -/
def IsWinningI (A : Set (ℕ → M)) (σ : StrategyI M) : Prop := ∀ x, FollowsI σ x → x ∈ A

/-- 定义 14.2：`τ` 是 II 在博弈 `G(A)` 中的必胜策略：服从 `τ` 的每个对局都不属于 `A`。 -/
def IsWinningII (A : Set (ℕ → M)) (τ : StrategyII M) : Prop := ∀ x, FollowsII τ x → x ∉ A

/-- 引理 14.1 之后：博弈 `G(A)` 是决定的，即有一方有必胜策略（第 24 章的说法）。 -/
def IsDetermined (A : Set (ℕ → M)) : Prop :=
  (∃ σ : StrategyI M, IsWinningI A σ) ∨ ∃ τ : StrategyII M, IsWinningII A τ

/-! ## 引理 14.1 -/

/-- 引理 14.1：对每个 `A`，I 和 II 不能都在 `G(A)` 中有必胜策略。 -/
theorem not_both_winning (A : Set (ℕ → M)) :
    ¬ ((∃ σ : StrategyI M, IsWinningI A σ) ∧ ∃ τ : StrategyII M, IsWinningII A τ) := by
  rintro ⟨⟨σ, hσ⟩, τ, hτ⟩
  -- `n` 是偶数时 `z n = σ (z↾n)`，是奇数时 `z n = τ (z↾n)`。
  let next : List M → M := fun p =>
    if h : Even p.length then σ ⟨p, h⟩ else τ ⟨p, Nat.not_even_iff_odd.1 h⟩
  have h1 : FollowsI σ (seqOf next) := fun k => by
    rw [seqOf_eq]
    exact dite_eq_left (by rw [length_restrict]; exact even_two_mul k)
  have h2 : FollowsII τ (seqOf next) := fun k => by
    rw [seqOf_eq]
    exact dite_eq_right (by rw [length_restrict, Nat.not_even_iff_odd]; exact odd_two_mul_add_one k)
  -- 对局 `z = seqOf next` 同时服从 `σ` 和 `τ`，所以 `z ∈ A` 并且 `z ∉ A`。
  exact hτ _ h2 (hσ _ h1)

/-! ## 对局 `σ * y` 与 `x * τ` -/

/-- 定义 14.2 之后：I 服从 `σ`、II 依次出 `y 0, y 1, …` 时得到的对局 `σ * y`。 -/
def playI (σ : StrategyI M) (y : ℕ → M) : ℕ → M :=
  seqOf fun p => if h : Even p.length then σ ⟨p, h⟩ else y (p.length / 2)

/-- 定义 14.2 之后：I 依次出 `x 0, x 1, …`、II 服从 `τ` 时得到的对局 `x * τ`。 -/
def playII (x : ℕ → M) (τ : StrategyII M) : ℕ → M :=
  seqOf fun p => if h : Odd p.length then τ ⟨p, h⟩ else x (p.length / 2)

/-- 定义 14.2 之后：`(σ * y)(2k) = σ ((σ * y)↾2k)`。 -/
theorem playI_even (σ : StrategyI M) (y : ℕ → M) (k : ℕ) :
    playI σ y (2 * k) = σ (posI (playI σ y) k) := by
  rw [playI, seqOf_eq, dite_eq_left (by rw [length_restrict]; exact even_two_mul k)]; rfl

/-- 定义 14.2 之后：`(σ * y)(2k + 1) = y k`。 -/
theorem playI_odd (σ : StrategyI M) (y : ℕ → M) (k : ℕ) : playI σ y (2 * k + 1) = y k := by
  rw [playI, seqOf_eq, dite_eq_right (by rw [length_restrict, Nat.not_even_iff_odd]; exact odd_two_mul_add_one k),
    length_restrict]
  congr 1
  omega

/-- 定义 14.2 之后：`(x * τ)(2k) = x k`。 -/
theorem playII_even (x : ℕ → M) (τ : StrategyII M) (k : ℕ) : playII x τ (2 * k) = x k := by
  rw [playII, seqOf_eq, dite_eq_right (by rw [length_restrict, Nat.not_odd_iff_even]; exact even_two_mul k),
    length_restrict]
  congr 1
  omega

/-- 定义 14.2 之后：`(x * τ)(2k + 1) = τ ((x * τ)↾(2k + 1))`。 -/
theorem playII_odd (x : ℕ → M) (τ : StrategyII M) (k : ℕ) :
    playII x τ (2 * k + 1) = τ (posII (playII x τ) k) := by
  rw [playII, seqOf_eq, dite_eq_left (by rw [length_restrict]; exact odd_two_mul_add_one k)]; rfl

/-! ## 引理 14.2 第 2 条 -/

/-- 引理 14.2 第 2 条：`y ↦ σ * y` 是从 `M^ℕ` 到服从 `σ` 的全体对局组成的集合的双射。 -/
theorem bijOn_playI (σ : StrategyI M) : Set.BijOn (playI σ) Set.univ {x | FollowsI σ x} := by
  refine ⟨fun y _ => playI_even σ y, fun y _ y' _ h => funext fun k => ?_, fun x hx => ?_⟩
  · -- 第 `2k + 1` 项是 `y k`。
    rw [← playI_odd σ y k, ← playI_odd σ y' k, h]
  · -- 令 `y k = x (2k + 1)`，对 `n` 归纳得 `x↾n = (σ * y)↾n`，所以 `x = σ * y`。
    refine ⟨fun k => x (2 * k + 1), trivial, (eq_seqOf fun n => ?_).symm⟩
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [dite_eq_left (by rw [length_restrict]; exact even_two_mul k)]
      exact hx k
    · rw [dite_eq_right (by rw [length_restrict, Nat.not_even_iff_odd]; exact odd_two_mul_add_one k),
        length_restrict]
      congr 1
      omega

/-- 引理 14.2 第 2 条：`x ↦ x * τ` 是从 `M^ℕ` 到服从 `τ` 的全体对局组成的集合的双射。 -/
theorem bijOn_playII (τ : StrategyII M) :
    Set.BijOn (fun x => playII x τ) Set.univ {x | FollowsII τ x} := by
  refine ⟨fun x _ => playII_odd x τ, fun x _ x' _ h => funext fun k => ?_, fun z hz => ?_⟩
  · -- 第 `2k` 项是 `x k`。
    rw [← playII_even x τ k, ← playII_even x' τ k]
    exact congrFun h (2 * k)
  · -- 令 `x k = z (2k)`，对 `n` 归纳得 `z↾n = (x * τ)↾n`，所以 `z = x * τ`。
    refine ⟨fun k => z (2 * k), trivial, (eq_seqOf fun n => ?_).symm⟩
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [dite_eq_right (by rw [length_restrict, Nat.not_odd_iff_even]; exact even_two_mul k),
        length_restrict]
      congr 1
      omega
    · rw [dite_eq_left (by rw [length_restrict]; exact odd_two_mul_add_one k)]
      exact hz k

/-- 引理 14.2 第 2 条：服从 `σ` 的全体对局组成的集合与 `M^ℕ` 等势。 -/
theorem followsI_equiv (σ : StrategyI M) : Nonempty ({x | FollowsI σ x} ≃ (ℕ → M)) :=
  ⟨((bijOn_playI σ).equiv _).symm.trans (Equiv.Set.univ _)⟩

/-- 引理 14.2 第 2 条：服从 `τ` 的全体对局组成的集合与 `M^ℕ` 等势。 -/
theorem followsII_equiv (τ : StrategyII M) : Nonempty ({x | FollowsII τ x} ≃ (ℕ → M)) :=
  ⟨((bijOn_playII τ).equiv _).symm.trans (Equiv.Set.univ _)⟩

/-! ## 引理 14.2 第 1 条 -/

/-- 引理 14.2 第 1 条的证明所用：长度为偶数的 0-1 有限序列组成的集合 `E` 是无穷集，
因为每个偶数长度都有全由 `0`（即 `false`）组成的序列。 -/
theorem infinite_posI : Infinite (PosI Bool) :=
  Infinite.of_injective (fun k => (⟨List.replicate (2 * k) false, by simp⟩ : PosI Bool))
    fun a b h => by
      have := congrArg (fun p : PosI Bool => p.1.length) h
      simp only [List.length_replicate] at this
      omega

/-- 引理 14.2 第 1 条的证明所用：长度为奇数的 0-1 有限序列组成的集合 `O` 是无穷集。 -/
theorem infinite_posII : Infinite (PosII Bool) :=
  Infinite.of_injective (fun k => (⟨List.replicate (2 * k + 1) false, by simp⟩ : PosII Bool))
    fun a b h => by
      have := congrArg (fun p : PosII Bool => p.1.length) h
      simp only [List.length_replicate] at this
      omega

/-- 引理 14.2 第 1 条：`M = {0,1}` 时，I 和 II 的全体策略组成的集合的并与 `{0,1}^ℕ` 等势。
两种策略的定义域不同，两个集合不相交，它们的并写成和类型 `StrategyI Bool ⊕ StrategyII Bool`。 -/
theorem strategies_equiv : Nonempty ((StrategyI Bool ⊕ StrategyII Bool) ≃ (ℕ → Bool)) := by
  -- `E` 和 `O` 可数（Mathlib 给 `List Bool` 的编码是到 `ℕ` 的单射）并且无穷，所以都与 `ℕ` 等势。
  have := infinite_posI
  have := infinite_posII
  let e : PosI Bool ≃ ℕ := @Denumerable.eqv _ (Denumerable.ofEncodableOfInfinite _)
  let o : PosII Bool ≃ ℕ := @Denumerable.eqv _ (Denumerable.ofEncodableOfInfinite _)
  -- `σ ↦ σ ∘ e⁻¹` 和 `τ ↦ τ ∘ o⁻¹` 分别是从 `𝒮_I`、`𝒮_II` 到 `{0,1}^ℕ` 的双射。
  let fI : StrategyI Bool ≃ (ℕ → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  let fII : StrategyII Bool ≃ (ℕ → Bool) := Equiv.arrowCongr o (Equiv.refl Bool)
  -- 在序列前面添上一项：I 的策略添 `0`（`false`），II 的策略添 `1`（`true`）。
  let cons : Bool × (ℕ → Bool) ≃ (ℕ → Bool) :=
    { toFun := fun p n => Nat.casesOn n p.1 p.2
      invFun := fun f => (f 0, fun n => f (n + 1))
      left_inv := fun p => rfl
      right_inv := fun f => funext fun n => by cases n <;> rfl }
  exact ⟨(Equiv.sumCongr fI fII).trans ((Equiv.boolProdEquivSum _).symm.trans cons)⟩

end AC.Ch14
