import Mathlib.Order.OrderIsoNat
import Mathlib.Order.Preorder.Finite
import AC.Ch02.Dedekind
import AC.Ch20.Dedekind
import AC.Ch22.Additive

/-!
# 有限集合上一致的几条性质（命题 38.4、38.5）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 命题 38.4：`X` 的子集是 `Set X` 的元素，`A ⊊ B` 是 `A ⊂ B`。`|A| < |B|` 按第 0.5 节写成
  `Nonempty (A ↪ B) ∧ ¬ Nonempty (A ≃ B)`，即 `|A| ≤ |B|` 并且 `A` 与 `B` 不等势。Dedekind 有限是第 2 章的
  `AC.Ch02.DedekindFinite`；`B` 作为 `X` 的子集的 Dedekind 有限由推论 20.1 第 2 条
  （`AC.Ch20.dedekindFinite_subset`）得到。证明按正文。
* 命题 38.5：`ν` 是 `Set ℕ → ℝ` 的函数，取值在 `[0, 1]` 中；不相交时可加是第 22 章的 `AC.Ch22.FinitelyAdditive`；
  双射 `π : ℕ ≃ ℕ` 下的像是 `π '' A`。证明按正文，用不到取值在 `[0, 1]` 中这一条。`ℕ` 的无穷子集与 `ℕ` 之间
  按从小到大的顺序的双射是定理 0.5.4 所引的 Mathlib 的 `Nat.Subtype.orderIsoOfNat`，两个双射拼成 `ℕ` 的双射
  用 Mathlib 的 `Equiv.subtypeCongr`；拼接时判断一个数属于哪个子集，这一步用 Lean 的经典逻辑。
-/

namespace AC.Ch38

universe u

open Set

/-! ## 命题 38.4 -/

/-- 命题 38.4（部分小于整体）：设 `X` 是集合。则下面两条等价：对 `X` 的任意两个子集 `A ⊊ B`，都有 `|A| < |B|`；
`X` 是 Dedekind 有限的。 -/
theorem lt_of_ssubset_iff_dedekindFinite (X : Type u) :
    (∀ A B : Set X, A ⊂ B → Nonempty (A ↪ B) ∧ ¬ Nonempty (A ≃ B)) ↔ AC.Ch02.DedekindFinite X := by
  constructor
  · -- (1) 推出 (2)：取 `B = X`。如果 `X` 与它的真子集 `A` 等势，与 `|A| < |X|` 矛盾。
    rintro h ⟨A, hA, ⟨e⟩⟩
    exact (h A univ (ssubset_univ_iff.2 hA)).2 ⟨e.symm.trans (Equiv.Set.univ X).symm⟩
  · -- (2) 推出 (1)：包含映射给出 `|A| ≤ |B|`。
    rintro h A B ⟨hAB, hBA⟩
    refine ⟨⟨⟨inclusion hAB, inclusion_injective hAB⟩⟩, ?_⟩
    rintro ⟨e⟩
    -- 由推论 20.1 第 2 条，`B` 是 Dedekind 有限的；`A` 作为 `B` 的子集是 `A'`，`A' ≠ B`。
    refine AC.Ch20.dedekindFinite_subset h B ⟨{b : B | (b : X) ∈ A}, fun hA' => ?_, ⟨?_⟩⟩
    · apply hBA
      intro x hxB
      have : (⟨x, hxB⟩ : B) ∈ {b : B | (b : X) ∈ A} := hA' ▸ mem_univ _
      exact this
    · -- `B ≈ A ≈ A'`，`B` 与它的真子集 `A'` 等势。
      exact e.symm.trans
        { toFun := fun a => ⟨⟨a, hAB a.2⟩, a.2⟩
          invFun := fun b => ⟨b.1.1, b.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

/-! ## 命题 38.5 -/

/-- 命题 38.5 的证明：设 `A`、`B ⊆ ℕ` 都是无穷集，补集也都是无穷集。则有双射 `π : ℕ → ℕ` 使 `π[A] = B`。
`ℕ` 的无穷子集按从小到大的顺序与 `ℕ` 有一个确定的双射（定理 0.5.4，Mathlib 的 `Nat.Subtype.orderIsoOfNat`），
所以有双射 `A → B` 和 `ℕ \ A → ℕ \ B`，合起来就是 `π`。 -/
theorem exists_perm_image_eq {A B : Set ℕ} (hA : A.Infinite) (hAc : Aᶜ.Infinite) (hB : B.Infinite)
    (hBc : Bᶜ.Infinite) : ∃ π : ℕ ≃ ℕ, π '' A = B := by
  classical
  have := hA.to_subtype
  have := hAc.to_subtype
  have := hB.to_subtype
  have := hBc.to_subtype
  let e₁ : A ≃ B := (Nat.Subtype.orderIsoOfNat A).toEquiv.symm.trans (Nat.Subtype.orderIsoOfNat B).toEquiv
  let e₂ : (Aᶜ : Set ℕ) ≃ (Bᶜ : Set ℕ) :=
    (Nat.Subtype.orderIsoOfNat Aᶜ).toEquiv.symm.trans (Nat.Subtype.orderIsoOfNat Bᶜ).toEquiv
  let π : ℕ ≃ ℕ := Equiv.subtypeCongr (p := (· ∈ A)) (q := (· ∈ B)) e₁ e₂
  have hπ : ∀ a (h : a ∈ A), π a = e₁ ⟨a, h⟩ := fun a h => by
    simp [π, Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos h]
  refine ⟨π, Subset.antisymm ?_ fun b hb => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    rw [hπ a ha]
    exact (e₁ ⟨a, ha⟩).2
  · refine ⟨e₁.symm ⟨b, hb⟩, (e₁.symm ⟨b, hb⟩).2, ?_⟩
    rw [hπ _ (e₁.symm ⟨b, hb⟩).2]
    simp

/-- 命题 38.5（在一切置换下不变的比例）：不存在函数 `ν : 𝒫(ℕ) → [0, 1]`，使 `ν(ℕ) = 1`，`A ∩ B = ∅` 时
`ν(A ∪ B) = ν(A) + ν(B)`，并且对 `ℕ` 到自身的每个双射 `π` 和每个 `A ⊆ ℕ` 都有 `ν(π[A]) = ν(A)`。 -/
theorem no_permutation_invariant_proportion :
    ¬ ∃ ν : Set ℕ → ℝ, (∀ A, ν A ∈ Icc (0 : ℝ) 1) ∧ ν univ = 1 ∧ AC.Ch22.FinitelyAdditive ν ∧
      ∀ (π : ℕ ≃ ℕ) (A : Set ℕ), ν (π '' A) = ν A := by
  rintro ⟨ν, -, h1, hadd, hπ⟩
  -- 无穷而补集也无穷的集合，`ν` 值都相同。
  have hsame : ∀ A B : Set ℕ, A.Infinite → Aᶜ.Infinite → B.Infinite → Bᶜ.Infinite → ν A = ν B := by
    intro A B hA hAc hB hBc
    obtain ⟨π, hπAB⟩ := exists_perm_image_eq hA hAc hB hBc
    rw [← hπAB, hπ]
  -- 偶数集 `E`，奇数集 `O`，`D₀ = {4k}`，`D₂ = {4k + 2}`。
  let E : Set ℕ := {n | n % 2 = 0}
  let O : Set ℕ := {n | n % 2 = 1}
  let D₀ : Set ℕ := {n | n % 4 = 0}
  let D₂ : Set ℕ := {n | n % 4 = 2}
  have inf : ∀ (S : Set ℕ) (f : ℕ → ℕ), (∀ a, a < f a ∧ f a ∈ S) → S.Infinite := fun S f hf =>
    Set.infinite_of_forall_exists_gt fun a => ⟨f a, (hf a).2, (hf a).1⟩
  have hE : E.Infinite := inf E (fun a => 2 * a + 2) fun a => ⟨by omega, by simp [E]⟩
  have hEc : Eᶜ.Infinite := inf Eᶜ (fun a => 2 * a + 1) fun a => ⟨by omega, by simp [E]⟩
  have hO : O.Infinite := inf O (fun a => 2 * a + 1) fun a => ⟨by omega, by simp [O]⟩
  have hOc : Oᶜ.Infinite := inf Oᶜ (fun a => 2 * a + 2) fun a => ⟨by omega, by simp [O]⟩
  have hD₀ : D₀.Infinite := inf D₀ (fun a => 4 * a + 4) fun a => ⟨by omega, by simp [D₀]⟩
  have hD₀c : D₀ᶜ.Infinite := inf D₀ᶜ (fun a => 4 * a + 1) fun a => ⟨by omega, by simp [D₀]⟩
  have hD₂ : D₂.Infinite := inf D₂ (fun a => 4 * a + 2) fun a => ⟨by omega, by simp [D₂]⟩
  have hD₂c : D₂ᶜ.Infinite := inf D₂ᶜ (fun a => 4 * a + 1) fun a => ⟨by omega, by simp [D₂]⟩
  -- 它们的 `ν` 值都等于 `a = ν(E)`。
  have hO' := hsame O E hO hOc hE hEc
  have hD₀' := hsame D₀ E hD₀ hD₀c hE hEc
  have hD₂' := hsame D₂ E hD₂ hD₂c hE hEc
  -- `E`、`O` 不相交，并集是 `ℕ`，所以 `2a = 1`。
  have hEO : ν univ = ν E + ν O := by
    have hu : E ∪ O = univ := eq_univ_of_forall fun n => by simp only [E, O, mem_union, mem_ofPred_eq]; omega
    rw [← hu]
    exact hadd E O (Set.disjoint_left.2 fun n h₁ h₂ => by simp only [E, O, mem_ofPred_eq] at h₁ h₂; omega)
  -- `D₀`、`D₂` 不相交，并集是 `E`，所以 `2a = a`。
  have hD : ν E = ν D₀ + ν D₂ := by
    have hu : D₀ ∪ D₂ = E := ext fun n => by simp only [E, D₀, D₂, mem_union, mem_ofPred_eq]; omega
    rw [← hu]
    exact hadd D₀ D₂ (Set.disjoint_left.2 fun n h₁ h₂ => by simp only [D₀, D₂, mem_ofPred_eq] at h₁ h₂; omega)
  rw [hD₀', hD₂'] at hD
  rw [h1, hO'] at hEO
  linarith

end AC.Ch38
