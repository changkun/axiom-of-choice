import AC.Ch28.Weihrauch

/-!
# 第 28 章的 Lean 题（习题 28.8）的解答

习题 28.6 的 Lean 形式：`LLPO ≤_W LPO`。证明仿照定理 28.6 前一半的 `AC.Ch28.lpo_le_cN`，算法照习题 28.6
的提示：`K` 把 `p` 变成 `q`，`q(n) = 1` 当且仅当 `p(2n) = 0`；`LPO` 回答 `0` 时 `p` 的那个不为 `0` 的项在
偶数位上，`H` 写出 `1`，否则写出 `0`。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch28.Exercises

open AC.Ch28

/-- 习题 28.8 的解答：算法 `K`。读了 `p` 的前 `ℓ` 项后，若 `2n < ℓ` 就写出第 `n` 项：`p(2n) = 0` 时
写 `1`，否则写 `0`。 -/
def llpoK (σ : List ℕ) (n : ℕ) : Option ℕ :=
  if 2 * n < σ.length then some (if σ.getD (2 * n) 0 = 0 then 1 else 0) else none

/-- 习题 28.8 的解答：算法 `H`。读了第一个对以后，`LPO` 的回答（对的第二个分量）是 `0` 时写 `1`，
否则写 `0`。 -/
def llpoH (σ : List (ℕ × ℕ)) (_ : ℕ) : Option ℕ :=
  if 0 < σ.length then some (if σ.headI.2 = 0 then 1 else 0) else none

/-- 习题 28.8 的解答：`llpoK` 可计算。 -/
theorem llpoK_computable : Computable₂ llpoK := by
  have h2n : Primrec fun x : List ℕ × ℕ => 2 * x.2 :=
    Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  refine Primrec.to_comp ?_
  exact Primrec.ite (Primrec.nat_lt.comp h2n (Primrec.list_length.comp Primrec.fst))
    (Primrec.option_some.comp
      (Primrec.ite (Primrec.eq.comp ((Primrec.list_getD 0).comp Primrec.fst h2n) (Primrec.const 0))
        (Primrec.const 1) (Primrec.const 0)))
    (Primrec.const none)

/-- 习题 28.8 的解答：`llpoH` 可计算。 -/
theorem llpoH_computable : Computable₂ llpoH := by
  refine Primrec.to_comp ?_
  exact Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.list_length.comp Primrec.fst))
    (Primrec.option_some.comp
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp (Primrec.list_headI.comp Primrec.fst))
          (Primrec.const 0))
        (Primrec.const 1) (Primrec.const 0)))
    (Primrec.const none)

/-- 习题 28.8（习题 28.6 的 Lean 形式）：`LLPO ≤_W LPO`。 -/
theorem llpo_le_lpo : WeihrauchLE LLPO LPO := by
  classical
  refine ⟨llpoK, llpoH, llpoK_computable, llpoH_computable, fun p hp => ?_⟩
  -- `q(n) = 1` 当且仅当 `p(2n) = 0`。
  let q : ℕ → ℕ := fun n => if p (2 * n) = 0 then 1 else 0
  refine ⟨q, fun n => ⟨2 * n + 1, ?_, fun ℓ' h => ?_⟩, trivial, fun b hb => ?_⟩
  · simp [llpoK, q]
  · simp only [llpoK, length_pre]
    rw [ite_eq_right (by omega)]
  · refine ⟨fun _ => if b 0 = 0 then 1 else 0, fun n => ⟨1, ?_, fun ℓ' h => ?_⟩, ?_⟩
    · simp [llpoH, headI_pre _ Nat.one_pos]
    · obtain rfl : ℓ' = 0 := by omega
      simp [llpoH, pre]
    · rcases hb with ⟨⟨n, hn⟩, hb0⟩ | ⟨hall, hb1⟩
      · -- `p(2n) ≠ 0`，所以奇数位上全为 `0`，`1` 是解。
        have h2n : p (2 * n) ≠ 0 := fun h => by simp [q, h] at hn
        refine Or.inr ⟨fun m => ?_, fun _ => by simp [hb0 0]⟩
        by_contra hm
        have := hp _ _ h2n hm
        omega
      · -- 偶数位上全为 `0`，`0` 是解。
        refine Or.inl ⟨fun n => ?_, fun _ => by simp [hb1 0]⟩
        by_contra hn
        exact hall n (by simp [q, hn])

end AC.Ch28.Exercises
