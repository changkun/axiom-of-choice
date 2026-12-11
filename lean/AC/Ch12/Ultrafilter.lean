import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Cofinite
import AC.Defs
import AC.Ch07.Principles

/-!
# 主超滤子与非主超滤子（第 12 章 12.1 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

正文的超滤子是 Mathlib 的 `Ultrafilter X`：不含空集的滤子，并且对每个子集 `A`，`A` 与它的
补集恰有一个属于它，与第 7 章的定义 7.3 一致（`AC.Ch07.IsUltrafilterSets.toUltrafilter`
把定义 7.3 的超滤子换成 Mathlib 的超滤子，成员不变）。

* 定义 12.1：`IsPrincipal 𝓤` 说 `𝓤` 由某个元素 `a` 生成，即 `𝓤` 的成员恰是含 `a` 的子集；
  非主超滤子是 `¬ IsPrincipal 𝓤`。`principal_isUltrafilterSets` 是定义之后的验证，
  `isPrincipal_iff_eq_pure` 说明主超滤子就是 Mathlib 的 `pure a`。
* 定理 12.1 的三条照正文证明：第 1 条先证两个集合的情形，再对 `n` 归纳。
* 定理 12.2：超滤子引理是显式假设 `AC.UltrafilterLemma`，用于余有限集组成的滤子
  （Mathlib 的 `Filter.cofinite`），证明照正文。证明不用 Mathlib 自己把滤子扩充成超滤子的
  `Ultrafilter.of`，唯一的超滤子来自假设。
-/

namespace AC.Ch12

universe u

open Set Filter

variable {X : Type u}

/-! ### 定义 12.1 -/

/-- 定义 12.1：超滤子 `𝓤` 是主超滤子，即有 `a` 使 `𝓤` 恰由含 `a` 的子集组成。
不是主超滤子的超滤子是非主超滤子，写作 `¬ IsPrincipal 𝓤`。 -/
def IsPrincipal (𝓤 : Ultrafilter X) : Prop := ∃ a : X, ∀ A : Set X, A ∈ 𝓤 ↔ a ∈ A

/-- 定义 12.1：`{A ⊆ X : a ∈ A}` 是定义 7.3 意义下的超滤子。 -/
theorem principal_isUltrafilterSets (a : X) : Ch07.IsUltrafilterSets {A : Set X | a ∈ A} :=
  ⟨⟨mem_univ a, fun h => h, fun _ hA _ hB => ⟨hA, hB⟩, fun _ hA _ hAB => hAB hA⟩,
    fun A => (em (a ∈ A)).imp id id⟩

/-- 定义 12.1：主超滤子就是 Mathlib 的 `pure a`，即由 `a` 生成的超滤子。 -/
theorem isPrincipal_iff_eq_pure (𝓤 : Ultrafilter X) : IsPrincipal 𝓤 ↔ ∃ a, 𝓤 = pure a := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, Ultrafilter.ext fun A => (ha A).trans Ultrafilter.mem_pure.symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, fun A => Ultrafilter.mem_pure⟩

/-! ### 定理 12.1 -/

/-- 定理 12.1 第 1 条的证明，`n = 2` 的情形：`A₁ ∪ A₂ ∈ 𝓤` 推出 `A₁ ∈ 𝓤` 或 `A₂ ∈ 𝓤`。 -/
theorem mem_or_mem_of_union_mem (𝓤 : Ultrafilter X) {A₁ A₂ : Set X} (h : A₁ ∪ A₂ ∈ 𝓤) :
    A₁ ∈ 𝓤 ∨ A₂ ∈ 𝓤 := by
  by_contra hn
  push Not at hn
  -- `X \ A₁` 和 `X \ A₂` 都属于 `𝓤`，它们的交集 `X \ (A₁ ∪ A₂)` 也属于 `𝓤`。
  have h₁ : A₁ᶜ ∈ 𝓤 := Ultrafilter.compl_mem_iff_notMem.2 hn.1
  have h₂ : A₂ᶜ ∈ 𝓤 := Ultrafilter.compl_mem_iff_notMem.2 hn.2
  have h₃ : (A₁ ∪ A₂)ᶜ ∈ 𝓤 := by
    rw [compl_union]
    exact inter_mem h₁ h₂
  -- 它与 `A₁ ∪ A₂` 的交集是空集，于是 `∅ ∈ 𝓤`，矛盾。
  have h₄ : (A₁ ∪ A₂) ∩ (A₁ ∪ A₂)ᶜ ∈ 𝓤 := inter_mem h h₃
  rw [inter_compl_self] at h₄
  exact Ultrafilter.empty_notMem h₄

/-- 定理 12.1 第 1 条的证明：`A₀ ∪ ⋯ ∪ Aₙ` 是 `(A₀ ∪ ⋯ ∪ Aₙ₋₁) ∪ Aₙ`。 -/
theorem iUnion_fin_succ {n : ℕ} (B : Fin (n + 1) → Set X) :
    (⋃ k, B k) = (⋃ k, Fin.init B k) ∪ B (Fin.last n) := by
  ext x
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨k, hk⟩
    cases k using Fin.lastCases with
    | last => exact Or.inr hk
    | cast k => exact Or.inl ⟨k, hk⟩
  · rintro (⟨k, hk⟩ | hk)
    · exact ⟨k.castSucc, hk⟩
    · exact ⟨Fin.last n, hk⟩

/-- 定理 12.1 第 1 条：如果 `A₁ ∪ ⋯ ∪ Aₙ ∈ 𝓤`，那么某个 `Aₖ ∈ 𝓤`。下标从 `0` 起，
`A : Fin n → Set X`。 -/
theorem exists_mem_of_iUnion_mem (𝓤 : Ultrafilter X) :
    ∀ {n : ℕ} (A : Fin n → Set X), (⋃ k, A k) ∈ 𝓤 → ∃ k, A k ∈ 𝓤
  | 0, A, h => by
    -- 没有集合时并集是空集，它不属于 `𝓤`。
    rw [iUnion_of_empty] at h
    exact absurd h Ultrafilter.empty_notMem
  | n + 1, A, h => by
    -- 把 `A₀ ∪ ⋯ ∪ Aₙ` 写成 `(A₀ ∪ ⋯ ∪ Aₙ₋₁) ∪ Aₙ`，先用两个集合的情形，再用归纳假设。
    rw [iUnion_fin_succ] at h
    rcases mem_or_mem_of_union_mem 𝓤 h with h' | h'
    · obtain ⟨k, hk⟩ := exists_mem_of_iUnion_mem 𝓤 (Fin.init A) h'
      exact ⟨k.castSucc, hk⟩
    · exact ⟨Fin.last n, h'⟩

/-- 定理 12.1 第 2 条：如果 `𝓤` 含有一个有限集，那么 `𝓤` 是主超滤子。 -/
theorem isPrincipal_of_finite_mem (𝓤 : Ultrafilter X) {F : Set X} (hF : F.Finite)
    (h : F ∈ 𝓤) : IsPrincipal 𝓤 := by
  -- 把 `F` 写成 `{x₁} ∪ ⋯ ∪ {xₙ}`：取 `Fin n` 到 `F` 的双射 `e`。
  obtain ⟨n, ⟨e⟩⟩ := (Set.finite_coe_iff.2 hF).exists_equiv_fin
  have hF' : F = ⋃ k : Fin n, {(e.symm k : X)} := by
    ext x
    simp only [mem_iUnion, mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp⟩
    · rintro ⟨k, rfl⟩
      exact (e.symm k).2
  rw [hF'] at h
  -- 由第 1 条，某个 `{xₖ} ∈ 𝓤`，记 `a = xₖ`。
  obtain ⟨k, hk⟩ := exists_mem_of_iUnion_mem 𝓤 _ h
  refine ⟨e.symm k, fun A => ⟨fun hA => ?_, fun ha => ?_⟩⟩
  · -- `a ∉ A` 时 `A ∩ {a} = ∅`，所以 `A ∉ 𝓤`。
    by_contra ha
    have h₀ : A ∩ {(e.symm k : X)} ∈ 𝓤 := inter_mem hA hk
    rw [inter_singleton_eq_empty.2 ha] at h₀
    exact Ultrafilter.empty_notMem h₀
  · -- `a ∈ A` 时 `A` 包含 `{a}`，所以 `A ∈ 𝓤`。
    exact mem_of_superset hk (singleton_subset_iff.2 ha)

/-- 定理 12.1 第 2 条的"特别地"：有限集上的超滤子都是主超滤子（`X` 本身是 `𝓤` 中的有限集）。 -/
theorem isPrincipal_of_finite [Finite X] (𝓤 : Ultrafilter X) : IsPrincipal 𝓤 :=
  isPrincipal_of_finite_mem 𝓤 (Set.toFinite univ) univ_mem

/-- 定理 12.1 第 3 条：如果 `𝓤` 是非主超滤子，那么 `X` 的每个余有限子集都属于 `𝓤`。 -/
theorem mem_of_compl_finite (𝓤 : Ultrafilter X) (h𝓤 : ¬ IsPrincipal 𝓤) {A : Set X}
    (hA : Aᶜ.Finite) : A ∈ 𝓤 := by
  -- 否则有限集 `X \ A` 属于 `𝓤`，由第 2 条 `𝓤` 是主超滤子。
  by_contra hn
  exact h𝓤 (isPrincipal_of_finite_mem 𝓤 hA (Ultrafilter.compl_mem_iff_notMem.2 hn))

/-! ### 定理 12.2 -/

/-- 定理 12.2 的证明：无穷集上余有限集组成的滤子不含空集。`∅` 的补集是 `X`，不是有限集。 -/
theorem cofinite_neBot_of_infinite [Infinite X] : (cofinite : Filter X).NeBot := by
  refine ⟨fun h => ?_⟩
  have h₀ : (∅ : Set X) ∈ (cofinite : Filter X) := by
    rw [h]
    exact mem_bot
  rw [mem_cofinite, compl_empty] at h₀
  exact Set.infinite_univ h₀

/-- 定理 12.2：设 `X` 是无穷集，则 `X` 上存在非主超滤子。超滤子引理是显式假设。 -/
theorem exists_nonprincipal (hUL : UltrafilterLemma.{u}) (X : Type u) [Infinite X] :
    ∃ 𝓤 : Ultrafilter X, ¬ IsPrincipal 𝓤 := by
  -- 由超滤子引理，有超滤子 `𝓤` 包含全体余有限集。这是唯一用到假设的一步。
  obtain ⟨𝓤, h𝓤⟩ := hUL (cofinite : Filter X) cofinite_neBot_of_infinite
  refine ⟨𝓤, ?_⟩
  rintro ⟨a, ha⟩
  -- `X \ {a}` 是余有限集，属于 `𝓤`，所以 `{a} ∉ 𝓤`；而由 `a` 生成的主超滤子含 `{a}`。
  have h₁ : ({a}ᶜ : Set X) ∈ 𝓤 := h𝓤 (by rw [mem_cofinite, compl_compl]; exact finite_singleton a)
  exact ((ha _).1 h₁) rfl

/-- 定理 12.2 的"特别地"：`ℕ` 上存在非主超滤子。 -/
theorem exists_nonprincipal_nat (hUL : UltrafilterLemma.{0}) : ∃ 𝓤 : Ultrafilter ℕ, ¬ IsPrincipal 𝓤 :=
  exists_nonprincipal hUL ℕ

end AC.Ch12
