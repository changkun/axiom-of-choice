import AC.Ch17.Socks

/-!
# 第 17 章的 Lean 题（习题 17.8）

习题 17.8 是习题 17.3 第 1 小题的 Lean 形式：在第二 Fraenkel 模型中，左脚袜子组成的集合
`L = {a_n : n ∈ ℕ}` 不属于 `U`。证明仿照定理 17.3 的第二步到第五步。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里
Lean 没有检查选择公理的使用。
-/

namespace AC.Ch17.Exercises

open AC.Ch17 AC.Ch17.Obj

/-- 习题 17.8（习题 17.3 第 1 小题）：左脚袜子组成的集合 `L = {a_n : n ∈ ℕ}` 不属于第二 Fraenkel 模型。 -/
theorem leftSocks_not_mem : ofAtoms {x : ℕ × Bool | x.2 = false} ∉ socksU := by
  intro hL
  -- 取 `L` 的有限支撑 `E`，再取 `k`，使第 `k` 双与 `E` 不相交。
  obtain ⟨E, hE⟩ := isSymmetric_finSupp_iff.1 (mem_U_iff.1 hL).1
  obtain ⟨k, hk⟩ := (hE.1.image Prod.fst).exists_notMem
  have hτ := swap_mem_fix (fun h => hk ⟨_, h, rfl⟩) (fun h => hk ⟨_, h, rfl⟩) (swap_mem_sockGroup k)
  -- 对调第 `k` 双的置换不动 `L`，却把 `a_k ∈ L` 换成 `b_k ∉ L`。
  have h := (smul_ofAtoms_eq_iff _ _).1 (smul_eq_of_isSupport hE hτ) (k, false)
  simp [Equiv.swap_apply_left] at h

end AC.Ch17.Exercises
