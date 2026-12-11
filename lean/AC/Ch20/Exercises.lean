import AC.Ch20.Dedekind
import AC.Ch20.Surjection

/-!
# 第 20 章的 Lean 题（习题 20.9）的解答

习题 20.4 的命题：存在从 `X` 到 `ℕ` 的满射时，`𝒫(X)` 是 Dedekind 无穷的。两个证明都不用选择原理
作假设。第一个用定理 20.5 第 3 条和定理 20.2，第二个直接写出单射 `n ↦ s⁻¹[{n}]`。
-/

namespace AC.Ch20.Exercises

universe u

open AC.Ch20

/-- 习题 20.9 第 1 题（习题 20.4）：存在从 `X` 到 `ℕ` 的满射 `s`，则 `𝒫(X)` 是 Dedekind 无穷的。
由定理 20.5 第 3 条，`|𝒫(ℕ)| ≤ |𝒫(X)|`；`n ↦ {n}` 是从 `ℕ` 到 `𝒫(ℕ)` 的单射；再用定理 20.2。 -/
theorem dedekindInfinite_set_of_surjective {X : Type u} (s : X → ℕ)
    (hs : Function.Surjective s) : AC.Ch02.DedekindInfinite (Set X) := by
  obtain ⟨g⟩ := powerset_embedding_of_surjLE (Or.inr ⟨s, hs⟩ : SurjLE ℕ X)
  exact (dedekindInfinite_iff_nat _).2
    ⟨(⟨fun n => {n}, fun _ _ h => Set.singleton_eq_singleton_iff.1 h⟩ : ℕ ↪ Set ℕ).trans g⟩

/-- 习题 20.9 第 2 题：同一个命题，直接证明。`n ↦ s⁻¹[{n}]` 是从 `ℕ` 到 `𝒫(X)` 的单射：
`s⁻¹[{n}]` 非空，取其中的 `x`，`s⁻¹[{n}] = s⁻¹[{m}]` 推出 `n = s(x) = m`。 -/
theorem dedekindInfinite_set_of_surjective' {X : Type u} (s : X → ℕ)
    (hs : Function.Surjective s) : AC.Ch02.DedekindInfinite (Set X) := by
  refine (dedekindInfinite_iff_nat _).2 ⟨⟨fun n => s ⁻¹' {n}, fun n m h => ?_⟩⟩
  obtain ⟨x, hx⟩ := hs n
  have hx' : x ∈ s ⁻¹' {m} := by
    rw [← show s ⁻¹' {n} = s ⁻¹' {m} from h]
    exact hx
  exact hx.symm.trans hx'

end AC.Ch20.Exercises
