import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.SetTheory.Cardinal.Aleph
import AC.Defs
import AC.Ch07.Principles
import AC.Ch12.Ultrafilter

/-!
# 模型论中的其他依赖（第 12 章 12.6 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。一阶逻辑与 `AC.Ch12.Ultraproduct` 一样用 Mathlib 的
`FirstOrder.Language`，`M ↪ₑ[L] N` 是从 `M` 到 `N` 的初等嵌入（定义 12.3）。

* 定理 12.6：引用 Mathlib 的 `FirstOrder.Language.exists_elementaryEmbedding_card_eq_of_ge`。
  它的第一步与正文的证明思路相同：用 `M` 的元素作常元的初等图式加上两两不同的新常元，由紧致性
  定理得到模型；然后再取一个基数合适的初等子结构。这个证明多处用 Lean 的选择公理作选取，
  其中有四处：紧致性定理的超积证明中，为每个有限子理论取一个模型，超滤子由 `Ultrafilter.of`
  取出；同一证明所用的 Łoś 定理 `Ultraproduct.sentence_realize` 由 `Classical.epsilon` 取见证；
  取初等子结构时，为每个成立的存在句取见证（`skolem₁Structure`），也由 `Classical.epsilon`
  完成。除取超滤子以外的三处所需的选择不能由超滤子引理推出（12.3、12.4、12.6 节），
  所以这里 Lean 不检查标注〔超滤子引理〕。
* 命题 12.4：语言 `LN` 有常元 `k n` 和一元关系符号 `P A`，`ℕ` 按字面解释。证明照正文，
  得到的超滤子按定义 7.3 验证后由 `AC.Ch07.IsUltrafilterSets.toUltrafilter` 换成 Mathlib 的超滤子。
* 定义 12.5、定理 12.7：`IsSaturatedFor κ M` 照定义 12.5 写出；定理 12.7 的陈述是
  `CountableUltraproductSaturated`，它的证明在 `AC.Ch12.Saturation` 中。
-/

namespace AC.Ch12

universe u v w x y

open Filter FirstOrder FirstOrder.Language Structure Cardinal

/-! ### 定理 12.6 -/

/-- 定理 12.6（向上的 Löwenheim–Skolem 定理）：设 `M` 是论域为无穷集的 `L` 结构，`X` 是集合。
则有 `L` 结构 `N`、从 `M` 到 `N` 的初等嵌入，以及从 `X` 到 `N` 的单射。引用 Mathlib 的
`exists_elementaryEmbedding_card_eq_of_ge`，取 `N` 的基数为 `|X|`、`|L|`、`|M|` 中最大的一个。 -/
theorem upward_lowenheimSkolem {L : Language.{v, w}} (M : Type x) [L.Structure M] [Infinite M]
    (X : Type y) :
    ∃ (N : Type (max v w x y)) (_ : L.Structure N), Nonempty (M ↪ₑ[L] N) ∧ Nonempty (X ↪ N) := by
  set κ : Cardinal.{max v w x y} :=
    max (max (lift.{max v w x y} #X) (lift.{max x y} L.card)) (lift.{max v w y} #M) with hκ
  obtain ⟨N, ⟨j⟩, hN⟩ := exists_elementaryEmbedding_card_eq_of_ge L M κ
    (by
      rw [hκ, lift_max, lift_max]
      refine le_max_of_le_left (le_max_of_le_right ?_)
      rw [lift_lift])
    (by
      rw [hκ, lift_max, lift_max]
      refine le_max_of_le_right ?_
      rw [lift_lift])
  refine ⟨N, inferInstance, ⟨j⟩, ?_⟩
  -- `|X| ≤ κ = |N|`。
  have : lift.{max v w x y} #X ≤ #N := by
    rw [hN, hκ]
    exact le_max_of_le_left (le_max_left _ _)
  rw [← lift_mk_le'.{y, max v w x y}, lift_id'.{y, max v w x y} #N]
  exact this

/-! ### 命题 12.4 -/

/-- 命题 12.4 之前的语言的函数符号：每个 `n ∈ ℕ` 一个常元 `k n`。 -/
inductive LNFunc : ℕ → Type
  | k : ℕ → LNFunc 0

/-- 命题 12.4 之前的语言的关系符号：每个 `A ⊆ ℕ` 一个一元关系符号 `P A`。 -/
inductive LNRel : ℕ → Type
  | P : Set ℕ → LNRel 1

/-- 命题 12.4 之前的语言：常元 `k n`（`n ∈ ℕ`）和一元关系符号 `P A`（`A ⊆ ℕ`）。 -/
def LN : Language.{0, 0} := ⟨LNFunc, LNRel⟩

/-- 命题 12.4 之前的结构 `M₀`：论域是 `ℕ`，`k n` 解释为 `n`，`P A` 解释为 `A`。 -/
instance : LN.Structure ℕ where
  funMap {_} f _ := match f with | .k m => m
  RelMap {_} R x := match R, x with | .P A, x => x 0 ∈ A

/-- 命题 12.4 的证明：形如 `∀ x ψ(x)` 的句子在 `M₀` 中成立，就在 `N` 中成立，于是 `ψ(b)` 成立。 -/
theorem realize_of_forall {N : Type*} [LN.Structure N] (j : ℕ ↪ₑ[LN] N)
    (ψ : LN.BoundedFormula Empty 1) (h : ∀ m : ℕ, ψ.Realize default ![m]) (b : N) :
    ψ.Realize default ![b] := by
  have h₀ : ℕ ⊨ (∀' ψ : LN.Sentence) := by
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all]
    intro m
    convert h m using 1
    ext i
    fin_cases i
    rfl
  have h₁ := (j.map_sentence _).1 h₀
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all] at h₁
  convert h₁ b using 1
  ext i
  fin_cases i
  rfl

/-- 命题 12.4：设 `j` 是从 `M₀` 到结构 `N` 的初等嵌入，`N` 的论域中有不在 `j` 的像中的元素。
则 `ℕ` 上有非主超滤子。 -/
theorem exists_nonprincipal_of_elementaryEmbedding {N : Type*} [LN.Structure N]
    (j : ℕ ↪ₑ[LN] N) (hb : ∃ b, b ∉ Set.range j) : ∃ 𝓤 : Ultrafilter ℕ, ¬ IsPrincipal 𝓤 := by
  -- 取不在像中的元素 `b`，令 `𝓤 = {A | N ⊨ P_A[b]}`。
  obtain ⟨b, hb⟩ := hb
  let P : Set ℕ → LN.Relations 1 := LNRel.P
  let x0 : LN.Term (Empty ⊕ Fin 1) := &0
  let 𝓤 : Set (Set ℕ) := {A | RelMap (P A) ![b]}
  -- `P_A(x)` 在 `M₀` 中对 `m` 成立当且仅当 `m ∈ A`。
  have hP : ∀ (A : Set ℕ) (m : ℕ), RelMap (P A) ![m] ↔ m ∈ A := fun _ _ => Iff.rfl
  -- 下面每个句子在 `M₀` 中成立，所以在 `N` 中成立；把 `x` 取为 `b`。
  have huniv : Set.univ ∈ 𝓤 := by
    show RelMap (P Set.univ) ![b]
    have := realize_of_forall j ((P Set.univ).boundedFormula₁ x0) (fun m => by
      simp only [BoundedFormula.realize_rel₁]
      exact (hP _ _).2 (Set.mem_univ _)) b
    simpa [BoundedFormula.realize_rel₁, x0] using this
  have hempty : ∅ ∉ 𝓤 := by
    have := realize_of_forall j ∼((P ∅).boundedFormula₁ x0) (fun m => by
      simp only [BoundedFormula.realize_not, BoundedFormula.realize_rel₁]
      exact fun h => (hP _ _).1 h) b
    simpa [BoundedFormula.realize_rel₁, x0, 𝓤] using this
  have hsup : ∀ A ∈ 𝓤, ∀ B, A ⊆ B → B ∈ 𝓤 := by
    intro A hA B hAB
    have := realize_of_forall j ((P A).boundedFormula₁ x0 ⟹ (P B).boundedFormula₁ x0)
      (fun m => by
        simp only [BoundedFormula.realize_imp, BoundedFormula.realize_rel₁]
        exact fun h => (hP _ _).2 (hAB ((hP _ _).1 h))) b
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_rel₁] at this
    exact this hA
  have hinter : ∀ A ∈ 𝓤, ∀ B ∈ 𝓤, A ∩ B ∈ 𝓤 := by
    intro A hA B hB
    have := realize_of_forall j
      ((P (A ∩ B)).boundedFormula₁ x0 ⇔ ((P A).boundedFormula₁ x0 ⊓ (P B).boundedFormula₁ x0))
      (fun m => by
        simp only [BoundedFormula.realize_iff, BoundedFormula.realize_inf,
          BoundedFormula.realize_rel₁]
        exact Iff.rfl) b
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_inf,
      BoundedFormula.realize_rel₁] at this
    exact this.2 ⟨hA, hB⟩
  have hcompl : ∀ A : Set ℕ, A ∈ 𝓤 ∨ Aᶜ ∈ 𝓤 := by
    intro A
    have := realize_of_forall j ((P Aᶜ).boundedFormula₁ x0 ⇔ ∼((P A).boundedFormula₁ x0))
      (fun m => by
        simp only [BoundedFormula.realize_iff, BoundedFormula.realize_not,
          BoundedFormula.realize_rel₁]
        exact Iff.rfl) b
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_not,
      BoundedFormula.realize_rel₁] at this
    by_cases hA : A ∈ 𝓤
    · exact Or.inl hA
    · exact Or.inr (this.2 hA)
  -- 所以 `𝓤` 是超滤子（定义 7.3）。
  have hU : Ch07.IsUltrafilterSets 𝓤 := ⟨⟨huniv, hempty, hinter, hsup⟩, hcompl⟩
  refine ⟨hU.toUltrafilter, ?_⟩
  -- `𝓤` 不是主超滤子：`∀ x (P_{n}(x) → x = k_n)` 在 `N` 中成立，`j(n)` 是 `k_n` 在 `N` 中的
  -- 解释，而 `b ≠ j(n)`，所以 `{n} ∉ 𝓤`。
  rintro ⟨n, hn⟩
  have hsingle : {n} ∈ 𝓤 := (hn {n}).2 rfl
  let kn : LN.Constants := LNFunc.k n
  have := realize_of_forall j ((P {n}).boundedFormula₁ x0 ⟹ (x0 =' kn.term))
    (fun m => by
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_rel₁,
        BoundedFormula.realize_bdEqual, Term.realize_constants]
      intro h
      exact (hP _ _).1 h) b
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_rel₁,
    BoundedFormula.realize_bdEqual, Term.realize_constants] at this
  have hbn : b = (kn : N) := by simpa [x0] using this hsingle
  apply hb
  refine ⟨n, ?_⟩
  rw [hbn, ← j.map_constants kn]
  rfl

/-! ### 定义 12.5 与定理 12.7 -/

/-- 定义 12.5（κ 饱和）：对 `M` 的每个基数小于 `κ` 的子集 `B`，给语言加入 `B` 中元素的名字
（`L[[B]]`），如果只含自由变元 `x` 的公式组成的集合 `p` 的每个有限子集都有 `M` 中的元素
同时满足，那么有 `M` 中的元素同时满足 `p` 的全部公式。 -/
def IsSaturatedFor {L : Language.{v, w}} (κ : Cardinal.{x}) (M : Type x) [L.Structure M] : Prop :=
  ∀ B : Set M, #B < κ → ∀ p : Set (L[[B]].Formula (Fin 1)),
    (∀ p₀ : Finset (L[[B]].Formula (Fin 1)), ↑p₀ ⊆ p → ∃ m : M, ∀ φ ∈ p₀, φ.Realize ![m]) →
      ∃ m : M, ∀ φ ∈ p, φ.Realize ![m]

/-- 定义 12.5（饱和模型）：论域为无穷集的结构 `M` 是 `|M|` 饱和的。 -/
def IsSaturatedModel (L : Language.{v, w}) (M : Type x) [L.Structure M] : Prop :=
  Infinite M ∧ IsSaturatedFor (L := L) #M M

/-- 定理 12.7（可数指标超积的饱和性）：设 `L` 是可数语言，`𝓤` 是 `ℕ` 上的非主超滤子，
`(M n)` 是一列 `L` 结构，乘积非空。则超积是 `ℵ₁` 饱和的。可数选择公理是显式假设；
证明是 `AC.Ch12.countableUltraproductSaturated`。 -/
def CountableUltraproductSaturated : Prop :=
  CountableChoice.{u} → ∀ (L : Language.{v, w}) [Countable L.Symbols] (𝓤 : Ultrafilter ℕ),
    ¬ IsPrincipal 𝓤 → ∀ (M : ℕ → Type u) [∀ n, L.Structure (M n)], Nonempty (∀ n, M n) →
      IsSaturatedFor (L := L) (aleph 1) ((𝓤 : Filter ℕ).Product M)

end AC.Ch12
