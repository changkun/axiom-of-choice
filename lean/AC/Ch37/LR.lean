import AC.Ch18.Forcing
import AC.Ch16.Definable
import AC.Ch24.LargeCardinals

/-!
# `L(ℝ)` 的理论不被力迫改变（定理 37.2，只有陈述）

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

与第 24 章一样，陈述写在 `ZFSet` 的最低一层 `ZFSet.{0}`；可数传递模型、力迫偏序、脱殊滤子和 `M[G]`
是第 15 章和第 18 章的定义。

* `IsWoodinIn N δ`：定义 23.5 在传递集 `N` 中。第 23 章的 `IsWoodin` 中的内模型和初等嵌入换成 `N` 的类，
  即 `N` 上可以定义的集合（第 16 章的 `IsDefinable`，可以带参数）；其余条件在 `N` 中计算，`V_{j(f)(κ)}`
  在 `N` 中是 `N` 中秩小于 `j(f)(κ)` 的元素。
* `InLRIn N z`、`LROf N`：`N` 的 `L(ℝ)`，照第 24 章的 `InLR` 写成：`z` 属于 `N` 的每个满足 ZF、包含 `N`
  的全部序数和实数的传递子集。
* `LRForcingInvariance`：定理 37.2 的陈述。`empty_mem_ext` 和 `empty_mem_LROf` 说明其中方括号的条件
  （两个结构非空）在 `∅ ∈ M` 时成立。
-/

namespace AC.Ch37

universe u

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped _root_.FirstOrder

/-- 定理 37.2 所用（定义 23.5 在 `N` 中）：在传递集 `N` 中 `δ` 是 Woodin 基数：`δ` 是 `N` 中的初始序数；
对 `N` 中每个从 `δ` 到 `δ` 的函数 `f`，有 `κ < δ` 使 `f[κ] ⊆ κ`，并且有 `N` 的内模型 `K` 和初等嵌入
`j : N → K`：`K` 和 `j` 的图像都是 `N` 上可以定义的集合，`K ⊆ N` 是传递集，包含 `N` 的全部序数，满足 ZF；
`crit(j) = κ`；`N` 中秩小于 `j(f)(κ)` 的元素，即 `N` 中的 `V_{j(f)(κ)}`，都属于 `K`。 -/
def IsWoodinIn (N δ : ZFSet.{u}) : Prop :=
  Ch18.IsInitialOrdinalIn N δ ∧ ∀ f ∈ N, ZFSet.IsFunc δ δ f → ∃ κ ∈ δ,
    (∀ ξ ∈ κ, ∀ η, ZFSet.pair ξ η ∈ f → η ∈ κ) ∧
    ∃ (K : ZFSet.{u}) (j : (N : Set ZFSet.{u}) ↪ₑ[Ch23.setLanguage] (K : Set ZFSet.{u})),
      K ⊆ N ∧ Ch16.IsDefinable N K ∧
      Ch16.IsDefinable N (ZFSet.range fun a : {a // a ∈ N} => ZFSet.pair a.1 (j ⟨a.1, a.2⟩)) ∧
      K.IsTransitive ∧ (∀ o ∈ N, o.IsOrdinal → o ∈ K) ∧
      (∀ [Nonempty (K : Set ZFSet.{u})], (K : Set ZFSet.{u})↓[ℒₛₑₜ] ⊧* 𝗭𝗙) ∧
      (∀ (o : ZFSet.{u}) (h : o ∈ N), o ∈ κ → (j ⟨o, h⟩ : ZFSet.{u}) = o) ∧
      (∀ h : κ ∈ N, (j ⟨κ, h⟩ : ZFSet.{u}) ≠ κ) ∧
      ∀ (hf : f ∈ N) (η : ZFSet.{u}), ZFSet.pair κ η ∈ (j ⟨f, hf⟩ : ZFSet.{u}) →
        ∀ x ∈ N, ZFSet.rank x < ZFSet.rank η → x ∈ K

/-- 定理 37.2 所用（第 24 章的 `InLR` 在 `N` 中）：`z` 属于 `N` 的 `L(ℝ)`：`z` 属于 `N` 的每个传递子集 `K`，
只要 `K` 满足 ZF、包含 `N` 的全部序数和 `N` 中的全部实数（`ℕ^ℕ` 的元素，写成第 24 章的 `seqCode x`）。 -/
def InLRIn (N z : ZFSet.{0}) : Prop :=
  ∀ K : ZFSet.{0}, K ⊆ N → K.IsTransitive → (∀ o ∈ N, o.IsOrdinal → o ∈ K) →
    (∀ [Nonempty (K : Set ZFSet.{0})], (K : Set ZFSet.{0})↓[ℒₛₑₜ] ⊧* 𝗭𝗙) →
    (∀ x : ℕ → ℕ, Ch24.seqCode x ∈ N → Ch24.seqCode x ∈ K) → z ∈ K

/-- 定理 37.2 所用：`N` 的 `L(ℝ)`，即满足 `InLRIn N` 的 `N` 的元素组成的集合。 -/
def LROf (N : ZFSet.{0}) : ZFSet.{0} := N.sep (InLRIn N)

/-- 定理 37.2（Woodin）的陈述：设 `M` 是 ZFC 的可数传递模型，在 `M` 中对每个序数都有比它大的 Woodin
基数，`ℙ ∈ M` 是力迫偏序（它的序也属于 `M`），`G` 是 `M` 上的脱殊滤子，`φ` 是集合论语言中的句子。则
`φ` 在 `M` 的 `L(ℝ)` 中成立，当且仅当 `φ` 在 `M[G]` 的 `L(ℝ)` 中成立。只有陈述，没有证明。 -/
def LRForcingInvariance : Prop :=
  ∀ (M : ZFSet.{0}) (ℙ : Ch18.ForcingPoset.{0}) (G : ZFSet.{0}),
    Ch15.IsCountableTransitiveModel 𝗭𝗙𝗖 M →
      (∀ α ∈ M, α.IsOrdinal → ∃ δ ∈ M, α ∈ δ ∧ IsWoodinIn M δ) →
      ℙ.carrier ∈ M → ℙ.le ∈ M → ℙ.IsGeneric M G → ∀ φ : SetTheorySentence,
        ∀ [Nonempty (LROf M : Set ZFSet.{0})] [Nonempty (LROf (ℙ.ext M G) : Set ZFSet.{0})],
          ((LROf M : Set ZFSet.{0})↓[ℒₛₑₜ] ⊧ φ ↔ (LROf (ℙ.ext M G) : Set ZFSet.{0})↓[ℒₛₑₜ] ⊧ φ)

/-- 定理 37.2 所用：`∅ ∈ M` 时 `∅ ∈ M[G]`：空集是 `M` 中的名称，它的值是空集。 -/
theorem empty_mem_ext (ℙ : Ch18.ForcingPoset.{u}) {M G : ZFSet.{u}} (h : (∅ : ZFSet.{u}) ∈ M) :
    (∅ : ZFSet.{u}) ∈ ℙ.ext M G := by
  have hname : ℙ.IsName ∅ :=
    Ch18.ForcingPoset.IsName.intro _ (fun z hz => absurd hz (ZFSet.notMem_empty z))
      fun σ p hσ => absurd hσ (ZFSet.notMem_empty _)
  have hval : Ch18.val G ∅ = (∅ : ZFSet.{u}) := by
    ext z
    rw [Ch18.mem_val]
    simp only [ZFSet.notMem_empty, and_false, false_and, exists_false]
  exact (ℙ.mem_ext).2 ⟨∅, h, hname, hval.symm⟩

/-- 定理 37.2 所用：`∅ ∈ N` 时 `∅` 属于 `N` 的 `L(ℝ)`：`∅` 是 `N` 中的序数，属于每个包含 `N` 的序数的集合。
所以 `LRForcingInvariance` 中方括号的条件在 `∅ ∈ M` 时成立。 -/
theorem empty_mem_LROf {N : ZFSet.{0}} (h : (∅ : ZFSet.{0}) ∈ N) : (∅ : ZFSet.{0}) ∈ LROf N :=
  ZFSet.mem_sep.2 ⟨h, fun _ _ _ hord _ _ => hord ∅ h ZFSet.isOrdinal_empty⟩

end AC.Ch37
