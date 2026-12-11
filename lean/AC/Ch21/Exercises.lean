import AC.Ch21.Sierpinski

/-!
# 第 21 章的 Lean 题（习题 21.8）的解答

习题 21.3 的 Lean 写法：`ℝ` 与 `𝒫(ℝ)` 之间、`𝒫(ℝ)` 与 `𝒫(𝒫(ℝ))` 之间都没有中间大小的集合时，
`𝒫(ℝ)` 可以良序化。证明仿照定理 21.5 的 `wellOrderable_of_noIntermediate`，只走两层：由
`ℝ × ℝ ≈ ℝ`，引理 21.3 的上界 `𝒫(𝒫(ℝ × ℝ))` 就是 `𝒫(𝒫(ℝ))`。
-/

namespace AC.Ch21.Exercises

open Ordinal

/-- 习题 21.8（习题 21.3）：如果 `ℝ` 与 `𝒫(ℝ)` 之间、`𝒫(ℝ)` 与 `𝒫(𝒫(ℝ))` 之间都没有中间大小的集合，
那么 `𝒫(ℝ)` 可以良序化。 -/
theorem wellOrderable_set_real (h0 : NoIntermediate ℝ) (h1 : NoIntermediate (Set ℝ)) :
    ∃ r : Set ℝ → Set ℝ → Prop, IsWellOrder (Set ℝ) r := by
  -- `H = ℵ(ℝ)` 不能单射进 `ℝ`。
  let H := (AC.Ch05.hartogs ℝ).ToType
  have hHR : IsEmpty (H ↪ ℝ) :=
    ⟨fun f => (AC.Ch05.hartogs_spec ℝ).2.1.false (ToType.mk.toEquiv.toEmbedding.trans f)⟩
  -- `ℝ × {0,1} ≈ ℝ`，由引理 21.2 第 1 条，`𝒫(ℝ) × {0,1} ≈ 𝒫(ℝ)`。
  have e0 := real_prod_fin_two_equiv
  have e1 := (set_prod_equiv e0).2
  -- 由 `ℝ × ℝ ≈ ℝ` 和引理 21.3，`|H| ≤ |𝒫(𝒫(ℝ))|`。
  obtain ⟨p⟩ := real_prod_equiv
  obtain ⟨w⟩ := hartogs_toType_embedding ℝ
  have hH2 : Nonempty (H ↪ Set (Set ℝ)) :=
    ⟨w.trans (Equiv.setCongr (Equiv.setCongr p)).toEmbedding⟩
  -- 先在 `𝒫(ℝ)` 处，再在 `ℝ` 处下降。
  rcases exists_embedding_of_noIntermediate e1 h1 hH2 with ⟨⟨f⟩⟩ | hH1
  · exact wellOrderable_of_embedding ((singletonEmbedding (Set ℝ)).trans f)
  rcases exists_embedding_of_noIntermediate e0 h0 hH1 with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact wellOrderable_of_embedding f
  · exact (hHR.false f).elim

end AC.Ch21.Exercises
