import Mathlib.Logic.Equiv.Set
import AC.Defs
import AC.Sec05
import AC.Ch02.Countable

/-!
# 可数选择公理（定理 7.1、7.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。可数选择公理是显式假设 `hCC`。

* 定理 7.1：按正文的证明。`E n` 是从 `n` 到 `X` 的全体单射，各个 `E n` 要放在同一个类型中，
  所以每个单射带上它的定义域 `n`，写成 `⟨n, e⟩ : (k : ℕ) × (Fin k ↪ X)`。可数选择公理给出
  一族单射 `g n`，它们的值域的并 `U` 由定理 0.5.6 可数，又不是有限集。
* 定理 7.2：与第 2 章的定理 2.1 是同一个定理，引用 `AC.Ch02.iUnion_isCountable`。
-/

namespace AC.Ch07

universe u

/-- 定理 7.1：设可数选择公理成立，`X` 是无穷集，则存在从 `ℕ` 到 `X` 的单射。 -/
theorem natEmbedding_of_countableChoice (hCC : CountableChoice.{u}) {X : Type u}
    (hX : ¬ Finite X) : Nonempty (ℕ ↪ X) := by
  -- `E n`：从 `n` 到 `X` 的全体单射，每个单射带上定义域 `n`。
  let E : ℕ → Set ((k : ℕ) × (Fin k ↪ X)) := fun n => Set.range (Sigma.mk n)
  -- 由定理 0.5.3，每个 `E n` 非空。
  have hE : ∀ n, (E n).Nonempty := fun n => by
    obtain ⟨e⟩ := Sec05.embedding_fin_of_infinite hX n
    exact ⟨⟨n, e⟩, e, rfl⟩
  -- 选择只出现在这一步：由可数选择公理，`(E n)` 有选择函数 `g`，`g n` 是从 `n` 到 `X` 的单射。
  obtain ⟨g, hg⟩ := hCC E hE
  -- `A n = g n [n]`，`h n : A n → ℕ` 是 `g n` 的逆函数，它是单射。
  let A : ℕ → Set X := fun n => Set.range (g n).2
  let h : ∀ n, A n → ℕ := fun n x =>
    ((Equiv.ofInjective (g n).2 (g n).2.injective).symm x : ℕ)
  have hh : ∀ n, Function.Injective (h n) := fun n =>
    Fin.val_injective.comp (Equiv.ofInjective (g n).2 (g n).2.injective).symm.injective
  -- 由定理 0.5.6，`U = ⋃ n, A n` 可数。
  have hU : Sec05.IsCountable (⋃ n, A n) := Sec05.isCountable_iUnion A h hh
  -- `U` 不是有限集：否则有双射 `e : U → m`，`e ∘ g (m + 1)` 是从 `m + 1` 到 `m` 的单射，
  -- 与定理 0.5.2 第 1 条矛盾。
  have hUinf : ¬ Finite (⋃ n, A n) := by
    intro hfin
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (⋃ n, A n)
    obtain ⟨g', hg'⟩ := hg (m + 1)
    have hmem : ∀ k, g' k ∈ ⋃ n, A n := fun k =>
      Set.mem_iUnion.2 ⟨m + 1, by
        show g' k ∈ Set.range (g (m + 1)).2
        rw [← hg']
        exact ⟨k, rfl⟩⟩
    exact Sec05.pigeonhole m ⟨fun k => e ⟨g' k, hmem k⟩, fun k l hkl =>
      g'.injective (congrArg Subtype.val (e.injective hkl))⟩
  -- 可数而不有限的集合与 `ℕ` 等势，从 `ℕ` 到 `U` 的双射就是所求的单射。
  obtain ⟨e⟩ := hU.resolve_left hUinf
  exact ⟨e.symm.toEmbedding.trans (Function.Embedding.subtype _)⟩

/-- 定理 7.2：设可数选择公理成立，`A n` 都可数，则 `⋃ n, A n` 可数。
这是第 2 章的定理 2.1，引用 `AC.Ch02.iUnion_isCountable`。 -/
theorem iUnion_isCountable (hCC : CountableChoice.{u}) {α : Type u} (A : ℕ → Set α)
    (hA : ∀ n, Sec05.IsCountable (A n)) : Sec05.IsCountable (⋃ n, A n) :=
  Ch02.iUnion_isCountable hCC A hA

end AC.Ch07
