import AC.Ch16.GCH
import Foundation.FirstOrder.SetTheory.Universe

/-!
# Gödel 的相对相容性定理（定理 16.7，推论 16.1）

`𝗭𝗙` 是 Foundation 的 ZF，`𝗭𝗙𝗖` 是 `𝗭𝗙` 加上 Foundation 的 `Axiom.choice`，即定理 1.4 形式的选择公理：
元素是两两不相交的非空集合的集合有截面。由定理 1.4 和它的反方向，这个形式与选择公理在 ZF 中互相推出，
所以 `𝗭𝗙𝗖` 与 ZFC 证明同样的句子。`T ⊢ σ` 是 Foundation 的可证性，`T ⊬ σ` 是它的否定，
`Entailment.Consistent T` 说 `T` 不证明每个句子。

* 定理 16.7 的"特别地"一句：`RelativeConsistencyGCH`，只有陈述。Foundation 在 Lean 中造出的模型
  证明 `𝗭𝗙` 相容（`zf_consistent`），所以在 Lean 中前提成立，这个命题说的就是 `𝗭𝗙𝗖` 加 `gch` 相容；
  Foundation 的模型满足 `𝗭𝗙𝗖`，它是否满足 `gch`，Lean 不能判定。
* 推论 16.1：关于选择公理的一句 `zf_not_refute_ac` 由 Foundation 的 `zfc_consistent` 证明，不经过 `𝐋`；
  关于 GCH 的一句 `zfc_not_refute_gch` 和关于 CH 的一句 `zfc_not_refute_ch` 以 `RelativeConsistencyGCH`
  为假设，照正文证明。后者还用 `zf_proves_gch_imp_ch`：`𝗭𝗙` 证明 `gch` 推出 `ch`，在 `𝗭𝗙` 的每个模型中
  验证（`models_ch_of_gch`），再用完备性定理（Foundation 的 `SetTheory.complete`）。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace AC.Ch16

/-- 定理 16.7"特别地"一句的陈述：如果 `𝗭𝗙` 相容，那么 `𝗭𝗙𝗖` 加上 `gch` 相容。只有陈述，没有证明。 -/
def RelativeConsistencyGCH : Prop :=
  Entailment.Consistent 𝗭𝗙 → Entailment.Consistent (insert gch 𝗭𝗙𝗖)

/-- 推论 16.1 关于选择公理的一句：假设 `𝗭𝗙` 相容，则 `𝗭𝗙` 不证明选择公理的否定。证明不经过可构造宇宙：
`𝗭𝗙` 证明 `∼AC` 时，`𝗭𝗙𝗖` 既证明 `AC` 又证明 `∼AC`，与 Foundation 的 `zfc_consistent` 矛盾。 -/
theorem zf_not_refute_ac (_ : Entailment.Consistent 𝗭𝗙) : 𝗭𝗙 ⊬ ∼Axiom.choice := by
  intro h
  have h1 : 𝗭𝗙𝗖 ⊢ ∼Axiom.choice := Entailment.Axiomatized.weakening Set.subset_union_left h
  have h2 : 𝗭𝗙𝗖 ⊢ Axiom.choice := Entailment.by_axm (Or.inr rfl)
  exact zfc_consistent.not_inc (Entailment.inconsistent_of_provable_of_unprovable h2 h1)

/-- 推论 16.1 关于 GCH 的一句：设定理 16.7 的"特别地"一句成立，并且 `𝗭𝗙` 相容。则 `𝗭𝗙𝗖` 不证明 `gch`
的否定：否则 `𝗭𝗙𝗖` 加 `gch` 既证明 `gch` 又证明它的否定。 -/
theorem zfc_not_refute_gch (h : RelativeConsistencyGCH) (hZF : Entailment.Consistent 𝗭𝗙) :
    𝗭𝗙𝗖 ⊬ ∼gch := by
  intro hn
  have h1 : insert gch 𝗭𝗙𝗖 ⊢ ∼gch := Entailment.Axiomatized.weakening (Set.subset_insert _ _) hn
  have h2 : insert gch 𝗭𝗙𝗖 ⊢ gch := Entailment.by_axm (Set.mem_insert _ _)
  exact (h hZF).not_inc (Entailment.inconsistent_of_provable_of_unprovable h2 h1)

/-- 推论 16.1 所用（定义 16.4 之后的说明）：`𝗭𝗙` 证明 `gch` 推出 `ch`。在 `𝗭𝗙` 的每个模型中验证
（`models_ch_of_gch`），再用完备性定理。 -/
theorem zf_proves_gch_imp_ch : 𝗭𝗙 ⊢ gch 🡒 ch :=
  SetTheory.complete _ _ fun (V : Type) _ _ _ => by
    rw [Semantics.Imp.models_imply]
    exact models_ch_of_gch

/-- 推论 16.1 关于 CH 的一句：设定理 16.7 的"特别地"一句成立，并且 `𝗭𝗙` 相容。则 `𝗭𝗙𝗖` 不证明 `ch`
的否定：由 `zf_proves_gch_imp_ch`，`𝗭𝗙𝗖` 证明 `gch` 推出 `ch`；`𝗭𝗙𝗖` 证明 `ch` 的否定时，取逆否命题，
它也证明 `gch` 的否定，与关于 GCH 的一句矛盾。 -/
theorem zfc_not_refute_ch (h : RelativeConsistencyGCH) (hZF : Entailment.Consistent 𝗭𝗙) :
    𝗭𝗙𝗖 ⊬ ∼ch := by
  intro hn
  have h1 : 𝗭𝗙𝗖 ⊢ (gch 🡒 ch) :=
    Entailment.Axiomatized.weakening Set.subset_union_left zf_proves_gch_imp_ch
  exact zfc_not_refute_gch h hZF (Entailment.contra h1 ⨀ hn)

end AC.Ch16
