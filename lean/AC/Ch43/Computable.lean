import AC.Ch01
import AC.Ch28.Computable

/-!
# 对角集合族没有可计算的选择函数（例 43.1、定理 43.1）

程序和计算用第 28 章的写法：程序是 Mathlib 的 `Nat.Partrec.Code`，第 `e` 个程序是
`Denumerable.ofNat Code e`，它在输入 `n` 上的计算是部分值 `eval`。`AC.Ch28.HaltsWith e v` 说第 `e` 个程序
在输入 `e` 上停机并输出 `v`，即 `φ_e(e) = v`。可计算函数是 Mathlib 的 `Computable`。

* 例 43.1：`diagonalSet e` 是 `A_e = {0,1} \ {φ_e(e)}`；`diagonalSet_eq_pair` 是正文的约定；
  `leastChoice` 是取最小元的选择函数 `c`。
* 定理 43.1：`no_computable_choice`，照正文的对角线论证。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean
没有检查选择公理的使用。
-/

namespace AC.Ch43

open Nat.Partrec (Code)

/-- 例 43.1：`A_e = {0,1} \ {φ_e(e)}`，即 `0`、`1` 中不是第 `e` 个程序在输入 `e` 上的输出的那些数。 -/
def diagonalSet (e : ℕ) : Set ℕ := {n | (n = 0 ∨ n = 1) ∧ ¬ AC.Ch28.HaltsWith e n}

/-- 例 43.1 的约定：`φ_e(e)` 没有定义，或者它的值不是 `0` 和 `1` 时，`A_e = {0,1}`。 -/
theorem diagonalSet_eq_pair (e : ℕ) (h : ¬ ∃ v, (v = 0 ∨ v = 1) ∧ AC.Ch28.HaltsWith e v) :
    diagonalSet e = {0, 1} := by
  ext n
  simp only [diagonalSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun hn => hn.1, fun hn => ⟨hn, fun hv => h ⟨n, hn, hv⟩⟩⟩

/-- 例 43.1：`c(e)`，第 `e` 个程序在输入 `e` 上输出 `0` 时为 `1`，否则为 `0`。"是否输出 `0`"由 Lean 的
排中律判断，所以这个定义要标记为 noncomputable。 -/
noncomputable def leastChoice (e : ℕ) : ℕ := by
  classical
  exact if AC.Ch28.HaltsWith e 0 then 1 else 0

/-- 例 43.1：每个 `A_e` 非空，`c(e)` 是 `A_e` 的最小元，所以 `c` 是对角集合族的选择函数。
程序输出 `0` 时 `A_e = {1}`；否则 `0 ∈ A_e`。 -/
theorem leastChoice_isLeast (e : ℕ) : IsLeast (diagonalSet e) (leastChoice e) := by
  classical
  unfold leastChoice diagonalSet
  by_cases h0 : AC.Ch28.HaltsWith e 0
  · -- `φ_e(e) = 0`，输出是唯一的，所以 `φ_e(e) ≠ 1`，`A_e = {1}`。
    have h1 : ¬ AC.Ch28.HaltsWith e 1 := fun h1 => by
      have := Part.mem_unique h0 h1
      omega
    simp only [h0, ite_true]
    refine ⟨⟨Or.inr rfl, h1⟩, fun n hn => ?_⟩
    rcases hn.1 with rfl | rfl
    · exact absurd h0 hn.2
    · exact le_rfl
  · simp only [h0, ite_false]
    exact ⟨⟨Or.inl rfl, h0⟩, fun n _ => Nat.zero_le n⟩

/-- 例 43.1：对角集合族有选择函数，规则是取最小元：第 1 章的定理 1.2 第 1 条
（`AC.Ch01.choice_of_nat_subsets`）用于这个族。 -/
theorem diagonal_choice :
    ∃ c : ℕ → ℕ, ∀ e, c e ∈ diagonalSet e ∧ ∀ n ∈ diagonalSet e, c e ≤ n :=
  AC.Ch01.choice_of_nat_subsets diagonalSet fun e => ⟨_, (leastChoice_isLeast e).1⟩

/-- 定理 43.1：没有可计算函数 `f` 使每个 `e` 都满足 `f(e) ∈ A_e`。照正文：`f` 由某个第 `e₀` 个程序计算，
于是 `φ_{e₀}(e₀) = f(e₀)`，而 `f(e₀) ∈ A_{e₀}` 说的正是 `f(e₀)` 不是这个输出。 -/
theorem no_computable_choice : ¬ ∃ f : ℕ → ℕ, Computable f ∧ ∀ e, f e ∈ diagonalSet e := by
  rintro ⟨f, hf, hA⟩
  -- `f` 处处有定义，有程序 `c` 计算它；它的编号是 `e₀ = encode c`。
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hf.partrec)
  have he₀ : Denumerable.ofNat Code (Encodable.encode c) = c := Denumerable.ofNat_encode c
  -- `φ_{e₀}(e₀)` 有定义，等于 `f(e₀)`。
  have hhalt : AC.Ch28.HaltsWith (Encodable.encode c) (f (Encodable.encode c)) := by
    simp only [AC.Ch28.HaltsWith, he₀, hc]
    exact Part.mem_some _
  exact (hA (Encodable.encode c)).2 hhalt

end AC.Ch43
