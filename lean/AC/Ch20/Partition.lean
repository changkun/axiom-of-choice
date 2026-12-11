import AC.Defs
import AC.Ch02.Partition
import ACStrict.CantorBernstein
import AC.Ch20.Surjection

/-!
# 划分原理与对偶 Cantor–Bernstein 定理（定义 20.2，定理 20.8、20.9）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

划分是第 2 章的 `AC.Ch02.IsPartition`：`𝒮 : Set (Set X)` 的元素非空、两两不相交、并集是 `X`；
它作为集合写成子类型 `𝒮`，即 `𝒮` 的元素组成的类型。`|X| < |Y|` 按第 0.5 节写成
`Nonempty (X ↪ Y) ∧ ¬ Nonempty (X ≃ Y)`。

* 定义 20.2：`PartitionPrinciple`、`DualCantorBernstein`，两个集合在同一层。"它在 ZF 中等价于每个划分
  都不比集合大"一句是 `partitionPrinciple_iff`，按正文定义 20.2 之前的一段。点所在的块唯一，
  把它取成 Lean 的函数用 `Exists.choose`。
* 定理 20.8：它是第 2 章的定理 2.10 第 1 条 `AC.Ch02.partition_embedding`，这里不另写声明。
* 定理 20.9：按正文。Cantor–Bernstein 定理用第 0.5 节在库 `ACStrict` 中的 `ACStrict.cantor_bernstein`，
  排中律取 Lean 的 `Classical.em`，它给出的双射是图像，变成 Lean 的函数用 `Exists.choose`。
-/

namespace AC.Ch20

universe u v

/-- 定义 20.2（划分原理）：对任意集合 `X`、`Y`，`|X| ≤* |Y|` 推出 `|X| ≤ |Y|`。 -/
def PartitionPrinciple : Prop := ∀ (X Y : Type u), SurjLE X Y → Nonempty (X ↪ Y)

/-- 定义 20.2（对偶 Cantor–Bernstein 定理）：对任意集合 `X`、`Y`，`|X| ≤* |Y|` 和 `|Y| ≤* |X|`
推出 `X ≈ Y`。 -/
def DualCantorBernstein : Prop :=
  ∀ (X Y : Type u), SurjLE X Y → SurjLE Y X → Nonempty (X ≃ Y)

/-- 20.4 节开头：`𝒮` 是 `X` 的划分，把每个点送到它所在的块，得到从 `X` 到 `𝒮` 的满射，
所以 `|𝒮| ≤* |X|`。点所在的块唯一，这里用 `Exists.choose` 取出它。 -/
theorem surjLE_of_isPartition {X : Type u} {𝒮 : Set (Set X)} (h : Ch02.IsPartition 𝒮) :
    SurjLE 𝒮 X := by
  have hex : ∀ x : X, ∃ S ∈ 𝒮, x ∈ S := fun x =>
    Set.mem_sUnion.1 (h.2.2 ▸ Set.mem_univ x)
  let b : X → 𝒮 := fun x => ⟨(hex x).choose, (hex x).choose_spec.1⟩
  refine Or.inr ⟨b, fun S => ?_⟩
  -- 块 `S` 非空，取 `x ∈ S`；`x` 所在的块与 `S` 相交，不同的块不相交，所以就是 `S`。
  obtain ⟨x, hx⟩ := h.1 S.1 S.2
  refine ⟨x, Subtype.ext ?_⟩
  by_contra hne
  exact Set.disjoint_left.1 (h.2.1 _ (hex x).choose_spec.1 _ S.2 hne) (hex x).choose_spec.2 hx

/-- 定义 20.2：划分原理在 ZF 中等价于，每个集合 `X` 的每个划分 `𝒮` 都满足 `|𝒮| ≤ |X|`。 -/
theorem partitionPrinciple_iff : PartitionPrinciple.{u} ↔
    ∀ (X : Type u) (𝒮 : Set (Set X)), Ch02.IsPartition 𝒮 → Nonempty (𝒮 ↪ X) := by
  constructor
  · -- 把每个点送到它所在的块，是满射，再用划分原理。
    exact fun hPP X 𝒮 h𝒮 => hPP 𝒮 X (surjLE_of_isPartition h𝒮)
  · intro h X Y hXY
    rcases hXY with hX | ⟨s, hs⟩
    · exact ⟨⟨fun x => (hX.false x).elim, fun x => (hX.false x).elim⟩⟩
    · -- 满射 `s` 的原像 `s⁻¹[{x}]` 组成 `Y` 的划分 `𝒮`，`x ↦ s⁻¹[{x}]` 是从 `X` 到 `𝒮` 的单射。
      let 𝒮 : Set (Set Y) := Set.range fun x => s ⁻¹' {x}
      have h𝒮 : Ch02.IsPartition 𝒮 := by
        refine ⟨?_, ?_, ?_⟩
        · rintro _ ⟨x, rfl⟩
          obtain ⟨y, hy⟩ := hs x
          exact ⟨y, hy⟩
        · rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ hne
          rw [Set.disjoint_left]
          rintro y hy hy'
          exact hne (by rw [show x = x' from (Set.mem_singleton_iff.1 hy).symm.trans hy'])
        · exact Set.eq_univ_of_forall fun y => Set.mem_sUnion.2 ⟨_, ⟨s y, rfl⟩, rfl⟩
      obtain ⟨g⟩ := h Y 𝒮 h𝒮
      refine ⟨⟨fun x => g ⟨s ⁻¹' {x}, x, rfl⟩, fun x x' hxx' => ?_⟩⟩
      have hpre : s ⁻¹' {x} = s ⁻¹' {x'} := congrArg Subtype.val (g.injective hxx')
      obtain ⟨y, hy⟩ := hs x
      have hy' : y ∈ s ⁻¹' {x'} := by rw [← hpre]; exact hy
      exact hy.symm.trans hy'

/-- 定理 0.5.8（Cantor–Bernstein 定理），供定理 20.9 使用：由库 `ACStrict` 中的
`ACStrict.cantor_bernstein`，单射和双射写成图像，排中律取 `Classical.em`；
双射的图像 `H` 变成 Lean 的函数时，`h x` 是唯一满足 `H x y` 的 `y`，用 `Exists.choose` 取出。 -/
theorem equiv_of_embeddings {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :
    Nonempty (X ≃ Y) := by
  obtain ⟨H, ⟨hfun, hinj⟩, hsurj⟩ := ACStrict.cantor_bernstein Classical.em
    ⟨fun x y => f x = y, fun x => ⟨f x, rfl, fun _ h => h.symm⟩,
      fun _ _ _ h h' => f.injective (h.trans h'.symm)⟩
    ⟨fun y x => g y = x, fun y => ⟨g y, rfl, fun _ h => h.symm⟩,
      fun _ _ _ h h' => g.injective (h.trans h'.symm)⟩
  let h : X → Y := fun x => (hfun x).choose
  have hh : ∀ x, H x (h x) := fun x => (hfun x).choose_spec.1
  refine ⟨Equiv.ofBijective h ⟨fun x x' hxx' => hinj x x' (h x) (hh x) (hxx' ▸ hh x'), fun y => ?_⟩⟩
  obtain ⟨x, hx⟩ := hsurj y
  exact ⟨x, ((hfun x).choose_spec.2 y hx).symm⟩

/-- 定理 20.9 第 1 条：划分原理推出对偶 Cantor–Bernstein 定理。由划分原理得到两个方向的单射，
再用定理 0.5.8。 -/
theorem dualCantorBernstein_of_partitionPrinciple :
    PartitionPrinciple.{u} → DualCantorBernstein.{u} := by
  intro hPP X Y hXY hYX
  obtain ⟨f⟩ := hPP X Y hXY
  obtain ⟨g⟩ := hPP Y X hYX
  exact equiv_of_embeddings f g

/-- 定理 20.9 第 2 条：对偶 Cantor–Bernstein 定理推出，没有一个集合 `X` 有划分 `𝒮` 使
`|X| < |𝒮|`。 -/
theorem no_larger_partition_of_dualCantorBernstein :
    DualCantorBernstein.{u} → ∀ (X : Type u) (𝒮 : Set (Set X)), Ch02.IsPartition 𝒮 →
      ¬ (Nonempty (X ↪ 𝒮) ∧ ¬ Nonempty (X ≃ 𝒮)) := by
  rintro hD X 𝒮 h𝒮 ⟨hle, hne⟩
  -- `|𝒮| ≤* |X|`；由 `|X| ≤ |𝒮|` 和定理 20.5 第 1 条，`|X| ≤* |𝒮|`。
  exact hne (hD X 𝒮 (surjLE_of_embedding hle) (surjLE_of_isPartition h𝒮))

end AC.Ch20
