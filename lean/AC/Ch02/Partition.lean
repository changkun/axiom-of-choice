import AC.Defs
import AC.Ch01

/-!
# 划分的块数不超过元素个数（第 2 章 2.4 节，定理 2.10）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

选择公理是显式假设 `hAC`，证明按正文经过定理 1.4（`AC.Ch01.transversal_of_ac`）。
`|Y| ≤ |X|` 写成 `Nonempty (Y ↪ X)`。
-/

namespace AC.Ch02

universe u v

/-- 定理 2.10 中的划分（第 0.3 节）：`𝒮` 的元素是 `X` 的非空子集，两个不同的元素没有
公共元素，并且 `⋃ 𝒮 = X`。 -/
def IsPartition {X : Type u} (𝒮 : Set (Set X)) : Prop :=
  (∀ S ∈ 𝒮, S.Nonempty) ∧ (∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ≠ T → Disjoint S T) ∧ ⋃₀ 𝒮 = Set.univ

/-- 定理 2.10 第 1 条：设选择公理成立，`𝒮` 是 `X` 的划分，则 `|𝒮| ≤ |X|`。 -/
theorem partition_embedding (hAC : AxiomOfChoice.{u}) {X : Type u} (𝒮 : Set (Set X))
    (h𝒮 : IsPartition 𝒮) : Nonempty (𝒮 ↪ X) := by
  -- 选择出现在这一步：由定理 1.4，`𝒮` 有截面 `T`。
  obtain ⟨T, hT⟩ := Ch01.transversal_of_ac hAC 𝒮 h𝒮.1 h𝒮.2.1
  -- 把 `S` 送到 `T ∩ S` 的唯一元素。在 ZF 中这由公式确定；
  -- Lean 中把它取成函数用 `Exists.choose`（即 `Classical.choice`）。
  let f : 𝒮 → X := fun S => (hT S.1 S.2).exists.choose
  have hf : ∀ S, f S ∈ T ∩ S.1 := fun S => (hT S.1 S.2).exists.choose_spec
  -- 不同的块不相交，它们的像不同。
  refine ⟨⟨f, fun S S' hSS' => ?_⟩⟩
  by_contra hne
  have hne' : S.1 ≠ S'.1 := fun h => hne (Subtype.ext h)
  exact Set.disjoint_left.1 (h𝒮.2.1 S.1 S.2 S'.1 S'.2 hne') (hf S).2 (hSS' ▸ (hf S').2)

/-- 定理 2.10 第 2 条：设选择公理成立，`f` 是从 `X` 到 `Y` 的满射，则 `|Y| ≤ |X|`。
原像 `f⁻¹[{y}]` 组成 `X` 的划分，再用第 1 条。 -/
theorem embedding_of_surjective (hAC : AxiomOfChoice.{u}) {X : Type u} {Y : Type v}
    (f : X → Y) (hf : Function.Surjective f) : Nonempty (Y ↪ X) := by
  let 𝒮 : Set (Set X) := Set.range fun y => f ⁻¹' {y}
  have h𝒮 : IsPartition 𝒮 := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := hf y
      exact ⟨x, hx⟩
    · rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ hne
      rw [Set.disjoint_left]
      rintro x hx hx'
      exact hne (by rw [show y = y' from (Set.mem_singleton_iff.1 hx).symm.trans hx'])
    · exact Set.eq_univ_of_forall fun x => Set.mem_sUnion.2 ⟨_, ⟨f x, rfl⟩, rfl⟩
  -- 由第 1 条，`|𝒮| ≤ |X|`；`y ↦ f⁻¹[{y}]` 是从 `Y` 到 `𝒮` 的单射。
  obtain ⟨g⟩ := partition_embedding hAC 𝒮 h𝒮
  refine ⟨⟨fun y => g ⟨f ⁻¹' {y}, y, rfl⟩, fun y y' hyy' => ?_⟩⟩
  have h : f ⁻¹' {y} = f ⁻¹' {y'} := congrArg Subtype.val (g.injective hyy')
  obtain ⟨x, hx⟩ := hf y
  have hx' : x ∈ f ⁻¹' {y'} := by rw [← h]; exact hx
  exact hx.symm.trans hx'

end AC.Ch02
