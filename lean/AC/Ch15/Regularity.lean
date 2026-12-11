import AC.Ch15.Relativization

/-!
# 去掉正则公理的 ZF（15.2 节、15.4 节）

`ZFMinus` 是 15.2 节的 `ZF⁻`：Foundation 的 `𝗭𝗙` 去掉正则公理。它由等号的公理、`𝗕𝗦𝗧` 中除正则公理以外的
六条公理（照 Foundation 的写法逐字写出）、分离模式 `𝗦𝗘𝗣` 和替换模式 `𝗥𝗘𝗣𝗟` 组成；`zf_eq_insert` 验证
`𝗭𝗙` 恰好是 `ZFMinus` 加上正则公理 `regularityAxiom`。

引理 15.3 和定理 15.3 的陈述在 `AC.Ch15.WellFounded` 中，只有陈述；推论 15.1 没有 Lean 声明。
`zf_relativize_of_zfMinus` 是定理 15.1 第 1 条用于 `T = ZF⁻`、`T' = ZF` 的情形：对任一不带参数的公式 `C`，
只要 `ZF⁻` 证明 `∃ x C(x)` 和 ZF 的每条公理的相对化，ZF 的每个定理的相对化都是 `ZF⁻` 的定理。`C` 取
`AC.Ch15.wfF` 时就是正文推论 15.1 之后的那句话，两个前提是 `ZF⁻` 证明 `∃ x (x ∈ WF)` 和定理 15.3。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace AC.Ch15

/-- 15.2 节：正则公理，与 Foundation 的 `𝗕𝗦𝗧` 中的 `foundation` 是同一个句子。 -/
def regularityAxiom : SetTheorySentence := “∀ x, !isNonempty x → ∃ y ∈ x, ∀ z ∈ x, z ∉ y”

/-- 15.2 节：等号的公理和 `𝗕𝗦𝗧` 中除正则公理以外的六条公理，句子与 Foundation 的 `BasicSetTheory` 相同。 -/
inductive BasicMinus : SetTheory
  | equality : ∀ φ ∈ 𝗘𝗤 ℒₛₑₜ, BasicMinus φ
  | empty_set : BasicMinus “∃ e, !isEmpty e”
  | extensionality : BasicMinus “∀ x y, x = y ↔ ∀ z, z ∈ x ↔ z ∈ y”
  | pairing : BasicMinus “∀ x y, ∃ z, ∀ w, w ∈ z ↔ w = x ∨ w = y”
  | union : BasicMinus “∀ x, ∃ y, ∀ z, z ∈ y ↔ ∃ w ∈ x, z ∈ w”
  | power_set : BasicMinus “∀ x, ∃ y, ∀ z, z ∈ y ↔ z ⊆ x”
  | infinity : BasicMinus “∃ I, (∀ e, !isEmpty e → e ∈ I) ∧
    (∀ x ∈ I, ∀ x', !isSucc x' x → x' ∈ I)”

/-- 15.2 节：`ZF⁻`，即去掉正则公理的 ZF。 -/
def ZFMinus : SetTheory := BasicMinus ∪ 𝗦𝗘𝗣 ∪ 𝗥𝗘𝗣𝗟

/-- 15.2 节：`ZF⁻` 包含等号的公理。 -/
instance eq_weakerThan_zfMinus : 𝗘𝗤 ℒₛₑₜ ⪯ ZFMinus :=
  Entailment.WeakerThan.ofSubset fun φ h => Or.inl (Or.inl (BasicMinus.equality φ h))

/-- 15.2 节：`𝗭𝗙` 恰好是 `ZF⁻` 加上正则公理。 -/
theorem zf_eq_insert : 𝗭𝗙 = insert regularityAxiom ZFMinus := by
  ext σ
  constructor
  · rintro ((h | h) | h)
    · cases h with
      | equality _ hφ => exact Or.inr (Or.inl (Or.inl (BasicMinus.equality _ hφ)))
      | empty_set => exact Or.inr (Or.inl (Or.inl BasicMinus.empty_set))
      | extensionality => exact Or.inr (Or.inl (Or.inl BasicMinus.extensionality))
      | pairing => exact Or.inr (Or.inl (Or.inl BasicMinus.pairing))
      | union => exact Or.inr (Or.inl (Or.inl BasicMinus.union))
      | power_set => exact Or.inr (Or.inl (Or.inl BasicMinus.power_set))
      | infinity => exact Or.inr (Or.inl (Or.inl BasicMinus.infinity))
      | foundation => exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr h)
  · rintro (rfl | (h | h) | h)
    · exact Or.inl (Or.inl BasicSetTheory.foundation)
    · cases h with
      | equality _ hφ => exact Or.inl (Or.inl (BasicSetTheory.equality _ hφ))
      | empty_set => exact Or.inl (Or.inl BasicSetTheory.empty_set)
      | extensionality => exact Or.inl (Or.inl BasicSetTheory.extensionality)
      | pairing => exact Or.inl (Or.inl BasicSetTheory.pairing)
      | union => exact Or.inl (Or.inl BasicSetTheory.union)
      | power_set => exact Or.inl (Or.inl BasicSetTheory.power_set)
      | infinity => exact Or.inl (Or.inl BasicSetTheory.infinity)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- 定理 15.1 第 1 条用于 `T = ZF⁻`、`T' = ZF`：设 `ZF⁻` 证明 `∃ x C(x)`，并对 ZF 的每条公理 `σ` 证明 `σ^C`。
则 ZF 的每个定理 `φ`，`ZF⁻` 都证明 `φ^C`。`C` 取 `wfF` 时，这就是推论 15.1 之后的那句话。 -/
theorem zf_relativize_of_zfMinus (C : SetTheorySemisentence 1)
    (hC : ZFMinus ⊢ (“∃ x, !C x” : SetTheorySentence))
    (hT : ∀ σ ∈ 𝗭𝗙, ZFMinus ⊢ relativize C σ) (φ : SetTheorySentence) (hφ : 𝗭𝗙 ⊢ φ) :
    ZFMinus ⊢ relativize C φ :=
  haveI : 𝗭𝗙 ⪯ (𝗭𝗙 ∪ 𝗘𝗤 ℒₛₑₜ : SetTheory) := Entailment.WeakerThan.ofSubset Set.subset_union_left
  provable_relativize ZFMinus 𝗭𝗙 C hC hT φ (Entailment.WeakerThan.pbl hφ)

end AC.Ch15
