import AC.Ch38.Ultrafilter

/-!
# 超滤子引理推出没有 Baire 性质的集合（定理 39.1 第 3 条）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

`{0,1}^ℕ` 是带乘积拓扑的 `ℕ → Bool`，与第 22 章相同。`ℕ` 上的超滤子 `𝓤` 看成 `{0,1}^ℕ` 的子集，
即第 38 章的 `AC.Ch38.ultraSet 𝓤`（例 39.2）。定理 39.1 第 3 条的证明中关于非主超滤子的论证就是
命题 38.3 的证明，这里引用第 38 章的 `AC.Ch38.not_hasBaireProperty_ultrafilter`；非主超滤子由定理 12.2
（`AC.Ch12.exists_nonprincipal_nat`）从超滤子引理得到。
-/

namespace AC.Ch39

open AC.Sec06 (HasBaireProperty)

/-- 定理 39.1 第 3 条：超滤子引理推出 `{0,1}^ℕ` 有没有 Baire 性质的子集。由定理 12.2 取 `ℕ` 上的
非主超滤子，这是证明中唯一用到假设的一步；它没有 Baire 性质是命题 38.3。 -/
theorem exists_not_hasBaireProperty_of_ultrafilterLemma (hUL : UltrafilterLemma.{0}) :
    ∃ E : Set (ℕ → Bool), ¬ HasBaireProperty E := by
  obtain ⟨𝓤, h𝓤⟩ := Ch12.exists_nonprincipal_nat hUL
  exact ⟨Ch38.ultraSet 𝓤, Ch38.not_hasBaireProperty_ultrafilter 𝓤 h𝓤⟩

end AC.Ch39
