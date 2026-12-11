import Mathlib.Order.Lattice.Nat
import AC.Ch12.Ultraproduct

/-!
# 第 12 章的 Lean 题（习题 12.8）的解答

习题 12.2 的 Lean 形式：每个 `M i` 的论域是 `ℕ` 的非空子集 `A i` 时，乘积非空，Łoś 定理成立，
不需要选择原理的假设。见证取最小的一个（`Nat.sInf_mem`），这是由规则确定的选取；
Łoś 定理由 `AC.Ch12.realize_formula_of_witness` 得到。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch12.Exercises

universe u v w

open Filter FirstOrder FirstOrder.Language

/-- 习题 12.8：每个 `A i` 是 `ℕ` 的非空子集时，`WitnessProperty` 成立。`W i` 非空时取 `W i`
中最小的数，否则取 `A i` 中最小的数。 -/
theorem witnessProperty_nat_subsets {I : Type u} (𝓤 : Ultrafilter I) (A : I → Set ℕ)
    (hA : ∀ i, (A i).Nonempty) : WitnessProperty 𝓤 fun i => A i := by
  intro W hW
  -- `T i` 是 `W i` 中的元素作为自然数组成的集合。
  let T : I → Set ℕ := fun i => {n | ∃ h : n ∈ A i, (⟨n, h⟩ : A i) ∈ W i}
  classical
  let g : ∀ i, A i := fun i =>
    if h : (T i).Nonempty then ⟨sInf (T i), (Nat.sInf_mem h).fst⟩
    else ⟨sInf (A i), Nat.sInf_mem (hA i)⟩
  refine ⟨g, mem_of_superset hW fun i hi => ?_⟩
  -- `W i` 非空时 `T i` 非空，`g i` 是 `T i` 的最小元，属于 `W i`。
  have hT : (T i).Nonempty := by
    obtain ⟨⟨n, hn⟩, hnW⟩ := hi
    exact ⟨n, hn, hnW⟩
  show g i ∈ W i
  simp only [g, hT, ↓reduceDIte]
  exact (Nat.sInf_mem hT).snd

/-- 习题 12.8（习题 12.2 的 Lean 形式）：每个 `M i` 的论域是 `ℕ` 的非空子集 `A i`。则乘积非空，
并且 Łoś 定理对超积成立，不需要选择原理的假设。 -/
theorem los_nat_subsets {L : Language.{v, w}} {I : Type u} (𝓤 : Ultrafilter I) (A : I → Set ℕ)
    (hA : ∀ i, (A i).Nonempty) [∀ i, L.Structure (A i)] :
    Nonempty (∀ i, A i) ∧
      ∀ {n : ℕ} (φ : L.Formula (Fin n)) (f : Fin n → ∀ i, A i),
        (φ.Realize fun k => (f k : (𝓤 : Filter I).Product fun i => A i)) ↔
          {i | φ.Realize fun k => f k i} ∈ 𝓤 :=
  -- 乘积非空：在每个 `i` 处取 `A i` 的最小元。
  ⟨⟨fun i => ⟨sInf (A i), Nat.sInf_mem (hA i)⟩⟩, fun φ f =>
    realize_formula_of_witness (witnessProperty_nat_subsets 𝓤 A hA) φ f⟩

end AC.Ch12.Exercises
