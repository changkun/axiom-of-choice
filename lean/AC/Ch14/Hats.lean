import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import AC.Ch01

/-!
# 帽子猜谜问题与截面（定义 14.3、14.4，定理 14.2，命题 14.1、14.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 颜色 `0`、`1` 写成 `false`、`true`，戴法是 `ℕ → Bool` 的元素。
* `IsGuessing g`：一列函数 `g n` 是猜法（定义 14.3）；`wrongSet g x` 是戴法为 `x` 时猜错的
  囚犯组成的集合。
* `E0`：只差有限项（定义 14.4）；`IsTransversal s T`：`T` 是商集的截面（定义 1.3）。
* 定理 14.2 以截面为假设，按正文的证明；`hatPuzzleSolvable_of_ac` 由选择公理经定理 1.4
  （`AC.Ch01.transversal_of_ac`）得到截面。
* 命题 14.1 和命题 14.2 按正文的证明。
-/

namespace AC.Ch14

universe u

open Finset

/-! ## 定义 -/

/-- 定义 14.3：猜法，即一列函数 `g n : {0,1}^ℕ → {0,1}`，`x` 与 `x'` 只可能在第 `n` 项不同时
`g n x = g n x'`。 -/
def IsGuessing (g : ℕ → (ℕ → Bool) → Bool) : Prop :=
  ∀ n x x', (∀ m, m ≠ n → x m = x' m) → g n x = g n x'

/-- 定义 14.3：戴法为 `x` 时猜错的囚犯组成的集合，即使 `g n x ≠ x n` 的 `n`。 -/
def wrongSet (g : ℕ → (ℕ → Bool) → Bool) (x : ℕ → Bool) : Set ℕ := {n | g n x ≠ x n}

/-- 定义 14.3：帽子猜谜问题有解：有一个猜法，使得对每种戴法，猜错的囚犯只有有限个。 -/
def HatPuzzleSolvable : Prop :=
  ∃ g : ℕ → (ℕ → Bool) → Bool, IsGuessing g ∧ ∀ x, (wrongSet g x).Finite

/-- 定义 14.4：`x E₀ y`，即 `{n | x n ≠ y n}` 是有限集。 -/
def E0 (x y : ℕ → Bool) : Prop := {n | x n ≠ y n}.Finite

/-- 定义 14.4 之后：`E₀` 是等价关系。 -/
theorem e0_equivalence : Equivalence E0 where
  refl x := by simp [E0]
  symm {x y} h := by
    simpa only [E0, ne_comm] using h
  trans {x y z} hxy hyz := by
    -- `x` 与 `z` 不同的项，必定是 `x` 与 `y` 不同的项或者 `y` 与 `z` 不同的项。
    refine (hxy.union hyz).subset fun n hn => ?_
    by_cases h : x n = y n
    · exact Or.inr (fun h' => hn (h.trans h'))
    · exact Or.inl h

/-- 定理 14.2、命题 14.2：`T` 是商集 `X/∼` 的截面（定义 1.3），即 `T` 与每个等价类
`[x] = {y | x ∼ y}` 恰有一个公共元素。 -/
def IsTransversal {X : Type u} (s : X → X → Prop) (T : Set X) : Prop :=
  ∀ x, ∃! t, t ∈ T ∩ {y | s x y}

/-! ## 定理 14.2 -/

/-- 定理 14.2：设商集 `{0,1}^ℕ/E₀` 有截面 `T`。则有一个猜法 `g`，对每种戴法只有有限个囚犯猜错；
而且第 `n` 号的猜测只依赖编号大于 `n` 的囚犯的帽子。 -/
theorem exists_guessing_of_transversal {T : Set (ℕ → Bool)} (hT : IsTransversal E0 T) :
    ∃ g : ℕ → (ℕ → Bool) → Bool, IsGuessing g ∧ (∀ x, (wrongSet g x).Finite) ∧
      ∀ n x x', (∀ m, n < m → x m = x' m) → g n x = g n x' := by
  classical
  -- `x⁽ⁿ⁾`：第 `0` 到第 `n` 项都是 `0`，其后与 `x` 相同。
  let cut : ℕ → (ℕ → Bool) → ℕ → Bool := fun n x m => if m ≤ n then false else x m
  -- `g n x = r(x⁽ⁿ⁾)(n)`，写成公式：`T` 中与 `x⁽ⁿ⁾` 等价的元素在第 `n` 项是 `1`。
  let g : ℕ → (ℕ → Bool) → Bool := fun n x => decide (∃ t ∈ T, E0 (cut n x) t ∧ t n = true)
  -- `x⁽ⁿ⁾` 只依赖 `x` 的编号大于 `n` 的项，所以 `g n x` 也是。
  have hdep : ∀ n x x', (∀ m, n < m → x m = x' m) → g n x = g n x' := by
    intro n x x' h
    have hcut : cut n x = cut n x' := funext fun m => by
      simp only [cut]
      split_ifs with hm
      · rfl
      · exact h m (by omega)
    simp only [g, hcut]
  refine ⟨g, fun n x x' h => hdep n x x' fun m hm => h m (by omega), fun x => ?_, hdep⟩
  -- `r(x)`：`T ∩ [x]` 的唯一元素 `t`。
  obtain ⟨t, ⟨htT, hxt⟩, huniq⟩ := hT x
  -- `x⁽ⁿ⁾ E₀ x`，所以 `r(x⁽ⁿ⁾) = r(x)`，`g n x = r(x)(n)`。
  have hg : ∀ n, g n x = t n := by
    intro n
    have hcut : E0 (cut n x) x :=
      (Set.finite_Iic n).subset fun m hm => by
        simp only [Set.mem_ofPred_eq, cut] at hm
        simp only [Set.mem_Iic]
        by_contra hmn
        exact hm (ite_eq_right hmn)
    have key : ∀ t' ∈ T, E0 (cut n x) t' → t' = t := fun t' ht' h' =>
      huniq t' ⟨ht', e0_equivalence.trans (e0_equivalence.symm hcut) h'⟩
    cases htn : t n
    · refine decide_eq_false fun ⟨t', ht', h', ht'n⟩ => ?_
      rw [key t' ht' h', htn] at ht'n
      exact Bool.false_ne_true ht'n
    · exact decide_eq_true ⟨t, htT, e0_equivalence.trans hcut hxt, htn⟩
  -- 第 `n` 号猜错当且仅当 `r(x)(n) ≠ x(n)`；由 `r(x) E₀ x`，这样的 `n` 只有有限个。
  refine (e0_equivalence.symm hxt).subset fun n hn => ?_
  simp only [wrongSet, Set.mem_ofPred_eq, hg] at hn
  exact hn

/-- 定理 14.2 之后：设选择公理成立，则帽子猜谜问题有解。由定理 0.3.3，`E₀` 的等价类非空并且
两两不相交，由选择公理和定理 1.4（`AC.Ch01.transversal_of_ac`），它们组成的集合有截面。 -/
theorem hatPuzzleSolvable_of_ac (hAC : AxiomOfChoice.{0}) : HatPuzzleSolvable := by
  -- 商集：全体等价类组成的集合。
  let 𝒜 : Set (Set (ℕ → Bool)) := {c | ∃ x, c = {y | E0 x y}}
  have hne : ∀ c ∈ 𝒜, c.Nonempty := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, e0_equivalence.refl x⟩
  have hdisj : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → Disjoint A B := by
    rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ hne'
    refine Set.disjoint_left.2 fun y hy hy' => hne' ?_
    -- 有公共元素的两个等价类相同。
    ext z
    exact ⟨fun hz => e0_equivalence.trans hy' (e0_equivalence.trans (e0_equivalence.symm hy) hz),
      fun hz => e0_equivalence.trans hy (e0_equivalence.trans (e0_equivalence.symm hy') hz)⟩
  obtain ⟨T, hT⟩ := Ch01.transversal_of_ac hAC 𝒜 hne hdisj
  obtain ⟨g, hg, hfin, -⟩ := exists_guessing_of_transversal (T := T) fun x => hT _ ⟨x, rfl⟩
  exact ⟨g, hg, hfin⟩

/-! ## 命题 14.1 -/

/-- 命题 14.1：对每个猜法 `g` 和每个自然数 `k`，存在一种戴法 `x`，猜错的囚犯多于 `k` 个：
有一个多于 `k` 个元素的编号集合 `s`，其中每个人都猜错。 -/
theorem exists_many_wrong {g : ℕ → (ℕ → Bool) → Bool} (hg : IsGuessing g) (k : ℕ) :
    ∃ x : ℕ → Bool, ∃ s : Finset ℕ, k < s.card ∧ ∀ n ∈ s, g n x ≠ x n := by
  classical
  by_contra hcon
  push Not at hcon
  -- 只看第 `0` 到第 `2k` 号这 `N = 2k + 1` 个人，其余的人都戴颜色为 `0` 的帽子。
  set N := 2 * k + 1 with hN
  let ext : (Fin N → Bool) → ℕ → Bool := fun v m => if h : m < N then v ⟨m, h⟩ else false
  have hext : ∀ (v : Fin N → Bool) (i : Fin N), ext v i = v i := fun v i => by
    simp only [ext, dite_eq_left i.isLt]
  -- 第 `i` 号在戴法 `v` 下猜对。
  let right : (Fin N → Bool) → Fin N → Prop := fun v i => g i (ext v) = v i
  -- 第一步：第 `i` 号恰在一半的戴法下猜对。把 `v` 的第 `i` 项换成另一种颜色，`g i` 的值不变，
  -- 对错翻转。
  have hhalf : ∀ i : Fin N, 2 * (univ.filter fun v => right v i).card = 2 ^ N := by
    intro i
    let flip : (Fin N → Bool) → Fin N → Bool := fun v => Function.update v i (!v i)
    have hflip2 : ∀ v, flip (flip v) = v := fun v => by
      funext j
      by_cases hj : j = i
      · subst hj; simp [flip]
      · simp [flip, Function.update_of_ne hj]
    have hflip : ∀ v, right (flip v) i ↔ ¬ right v i := fun v => by
      have hgi : g i (ext (flip v)) = g i (ext v) := by
        refine hg i _ _ fun m hm => ?_
        simp only [ext]
        split_ifs with h
        · have : (⟨m, h⟩ : Fin N) ≠ i := fun h' => hm (congrArg Fin.val h')
          simp [flip, Function.update_of_ne this]
        · rfl
      simp only [right, hgi, flip, Function.update_self]
      cases g i (ext v) <;> cases v i <;> decide
    have hcard : (univ.filter fun v => right v i).card = (univ.filter fun v => ¬ right v i).card := by
      refine Finset.card_nbij' flip flip ?_ ?_ (fun v _ => hflip2 v) (fun v _ => hflip2 v)
      · intro v hv
        simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hv ⊢
        exact fun h => (hflip v).1 h hv
      · intro v hv
        simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hv ⊢
        exact (hflip v).2 hv
    have htot := Finset.card_filter_add_card_filter_not (s := univ) fun v => right v i
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
    omega
  -- 第二步：每种戴法下猜错的至多 `k` 人，所以这 `N` 人中至少 `k + 1` 人猜对。
  have hmany : ∀ v, k + 1 ≤ (univ.filter fun i => right v i).card := by
    intro v
    have hwrong : (univ.filter fun i => ¬ right v i).card ≤ k := by
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn, hgn⟩ := hcon (ext v) ((univ.filter fun i => ¬ right v i).map
        ⟨Fin.val, Fin.val_injective⟩) (by rwa [card_map])
      obtain ⟨i, hi, rfl⟩ := mem_map.1 hn
      simp only [mem_filter, mem_univ, true_and] at hi
      exact hi (by simpa only [right, Function.Embedding.coeFn_mk, hext] using hgn)
    have htot := Finset.card_filter_add_card_filter_not (s := univ) fun i => right v i
    rw [card_univ, Fintype.card_fin] at htot
    omega
  -- 第三步：数两遍猜对的 (戴法, 人) 对。
  have hsum : ∑ i : Fin N, (univ.filter fun v => right v i).card =
      ∑ v : Fin N → Bool, (univ.filter fun i => right v i).card := by
    simp only [card_filter]
    exact Finset.sum_comm
  have h1 : 2 * ∑ i : Fin N, (univ.filter fun v => right v i).card = N * 2 ^ N := by
    rw [mul_sum, sum_congr rfl fun i _ => hhalf i, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id]
  have h2 : (k + 1) * 2 ^ N ≤ ∑ v : Fin N → Bool, (univ.filter fun i => right v i).card := by
    calc (k + 1) * 2 ^ N = ∑ _v : Fin N → Bool, (k + 1) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_id, mul_comm]
      _ ≤ _ := sum_le_sum fun v _ => hmany v
  rw [hsum] at h1
  -- `(2k + 1) 2^N ≥ 2 (k + 1) 2^N`，矛盾。
  have hpos : 0 < 2 ^ N := by positivity
  nlinarith

/-! ## 命题 14.2 -/

/-- 命题 14.2：设集合 `X` 可以良序化，`s` 是 `X` 上的等价关系。则商集 `X/s` 有截面。 -/
theorem exists_transversal_of_wellOrder {X : Type u} (h : ∃ r : X → X → Prop, IsWellOrder X r)
    {s : X → X → Prop} (hs : Equivalence s) : ∃ T : Set X, IsTransversal s T := by
  obtain ⟨r, hr⟩ := h
  have hwf : WellFounded r := hr.wf
  -- `T` 由这样的 `x` 组成：`[x]` 中没有在 `r` 下比 `x` 小的元素。
  refine ⟨{x | ∀ y, s x y → ¬ r y x}, fun x => ?_⟩
  -- `[x]` 的最小元 `m` 属于 `T`。
  have hm : s x (hwf.min {y | s x y} ⟨x, hs.refl x⟩) := hwf.min_mem _ _
  refine ⟨hwf.min {y | s x y} ⟨x, hs.refl x⟩,
    ⟨fun y hy => hwf.not_lt_min _ (hs.trans hm hy), hm⟩, ?_⟩
  -- `T ∩ [x]` 的元素 `t` 就是 `[x]` 的最小元。
  rintro t ⟨htT, hxt⟩
  have h1 : ¬ r t (hwf.min {y | s x y} ⟨x, hs.refl x⟩) := hwf.not_lt_min _ hxt
  have h2 : ¬ r (hwf.min {y | s x y} ⟨x, hs.refl x⟩) t := htT _ (hs.trans (hs.symm hxt) hm)
  rcases trichotomous_of r t (hwf.min {y | s x y} ⟨x, hs.refl x⟩) with h | h | h
  · exact absurd h h1
  · exact h
  · exact absurd h h2

end AC.Ch14
