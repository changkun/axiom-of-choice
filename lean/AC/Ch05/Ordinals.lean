import Foundation.FirstOrder.SetTheory.ZF.ZF
import Foundation.FirstOrder.SetTheory.Ordinal

/-!
# 序数的基本性质与超限归纳（定理 5.3、5.4、5.6）

这三个定理说的是传递集和属于关系，陈述建立在数理逻辑库 Foundation 上，写法与第 0.2 至 0.4 节
相同：每个定理写成 `𝗭𝗙 ⊢ σ`，`σ` 是集合论语言 `ℒₛₑₜ` 中的句子。证明先在 `𝗭𝗙` 的任意一个模型 `V`
中验证 `σ` 成立，再由 Foundation 的完备性定理 `SetTheory.complete` 得到可证。

句子中的"序数"按定义 5.4 写成公式 `IsOrd.dfn`：传递集，属于关系在它上面反自反、传递，任意两个元素
满足三者之一，每个非空子集有最小元。Foundation 自己的序数 `IsOrdinal` 只要求传递并且任意两个元素
满足三者之一；`isOrd_iff_isOrdinal` 证明在 `𝗭𝗙` 中两者一致，模型中的论证由此引用 Foundation 关于
`IsOrdinal` 的引理。`0`、`S(α)` 和 `⋃A` 写成 Foundation 的公式 `isEmpty`、`succ.dfn`、`sUnion.dfn`。

Foundation 建立在 Mathlib 上。Lean 这一层的论证用到 Lean 内置的选择公理 `Classical.choice`，所以每个
声明的公理报告都含它，这里 Lean 没有检查选择公理的使用；`𝗭𝗙` 的公理中没有选择公理，陈述本身说的是
ZF 中的可证性。
-/

namespace AC.Ch05

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-! ### 定义 5.4 -/

section notions

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- 定义 5.4：`x` 是序数，即 `x` 是传递集，并且属于关系是 `x` 上的良序：反自反、传递，任意两个元素满足 `y ∈ z`、`y = z`、`z ∈ y` 之一，`x` 的每个非空子集 `S` 有最小元 `m`。 -/
def IsOrd (x : V) : Prop :=
  (∀ y ∈ x, y ⊆ x) ∧ (∀ y ∈ x, y ∉ y) ∧ (∀ y ∈ x, ∀ z ∈ x, ∀ w ∈ x, y ∈ z → z ∈ w → y ∈ w) ∧
    (∀ y ∈ x, ∀ z ∈ x, y ∈ z ∨ y = z ∨ z ∈ y) ∧
    ∀ S, S ⊆ x → (∃ z, z ∈ S) → ∃ m ∈ S, ∀ s ∈ S, m = s ∨ m ∈ s

/-- 定义 5.4：`IsOrd` 写成 `ℒₛₑₜ` 的公式。 -/
def IsOrd.dfn : SetTheorySemisentence 1 :=
  “x. (∀ y ∈ x, y ⊆ x) ∧ (∀ y ∈ x, ¬y ∈ y) ∧
    (∀ y ∈ x, ∀ z ∈ x, ∀ w ∈ x, y ∈ z → z ∈ w → y ∈ w) ∧
    (∀ y ∈ x, ∀ z ∈ x, y ∈ z ∨ y = z ∨ z ∈ y) ∧
    ∀ S, S ⊆ x → (∃ z, z ∈ S) → ∃ m ∈ S, ∀ s ∈ S, m = s ∨ m ∈ s”

/-- 定义 5.4：在 `𝗭𝗙` 的每个模型中，公式 `IsOrd.dfn` 定义谓词 `IsOrd`。 -/
instance IsOrd.defined : ℒₛₑₜ-predicate[V] IsOrd via IsOrd.dfn :=
  ⟨fun v => by simp [IsOrd, IsOrd.dfn]⟩

end notions

/-! ### 在 `𝗭𝗙` 的模型中的论证 -/

section model

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- 定义 5.4 在模型中与 Foundation 的 `IsOrdinal` 一致：反自反性来自正则公理（`mem_irrefl`），传递性来自元素的传递性，最小元由正则公理取出。 -/
private lemma isOrd_iff {x : V} : IsOrd x ↔ IsOrdinal x := by
  constructor
  · rintro ⟨htr, -, -, htri, -⟩
    exact isOrdinal_iff.2 ⟨⟨htr⟩, htri⟩
  · intro hx
    refine ⟨hx.transitive, fun y _ => mem_irrefl y, fun y _ z _ w hw hyz hzw => ?_,
      hx.trichotomy, fun S hS hne => ?_⟩
    · have : IsOrdinal w := hx.of_mem hw
      exact this.transitive z hzw y hyz
    · -- 由正则公理，`S` 有元素 `m` 与 `S` 没有公共元素，由三者之一，`m` 是最小元。
      have : IsNonempty S := ⟨hne⟩
      obtain ⟨m, hmS, hm⟩ := foundation S
      refine ⟨m, hmS, fun s hs => ?_⟩
      rcases hx.trichotomy m (hS m hmS) s (hS s hs) with h | h | h
      · exact Or.inr h
      · exact Or.inl h
      · exact (hm s hs h).elim

/-- 定理 5.6 第 1 条在模型中：对可定义的性质 `P` 沿序数归纳，引用 Foundation 的 `transfinite_induction`，它取最小的反例，与正文的证明相同。 -/
private lemma ord_induction' (P : V → Prop) (hP : ℒₛₑₜ-predicate P)
    (ih : ∀ a, IsOrd a → (∀ b ∈ a, P b) → P a) : ∀ a, IsOrd a → P a := by
  have key := transfinite_induction P hP fun α hα =>
    ih α.val (isOrd_iff.2 α.ordinal) fun b hb => by
      have : IsOrdinal b := α.ordinal.of_mem hb
      exact hα (IsOrdinal.toOrdinal b) (Ordinal.lt_def.2 hb)
  intro a ha
  have : IsOrdinal a := isOrd_iff.1 ha
  exact key (IsOrdinal.toOrdinal a)

/-- 定理 5.6 第 2 条在模型中：由第 1 条，序数是 `0`、后继序数 `S(b)`（这时 `b ∈ S(b)` 满足 `P`）或极限序数，三种情形都由假设得到。 -/
private lemma ord_induction_cases' (P : V → Prop) (hP : ℒₛₑₜ-predicate P) (h0 : P ∅)
    (hs : ∀ a, IsOrd a → P a → P (succ a))
    (hl : ∀ a, IsOrd a → ∀ x ∈ a, (∀ b, ¬IsOrd b ∨ ¬a = succ b) → (∀ b ∈ a, P b) → P a) :
    ∀ a, IsOrd a → P a := by
  refine ord_induction' P hP fun a ha ih => ?_
  rcases eq_empty_or_isNonempty a with rfl | ⟨x, hx⟩
  · exact h0
  by_cases hsucc : ∃ b, IsOrd b ∧ a = succ b
  · obtain ⟨b, hb, rfl⟩ := hsucc
    exact hs b hb (ih b (mem_succ_self b))
  · push Not at hsucc
    exact hl a ha x hx (fun b => not_and_or.1 fun h => hsucc b h.1 h.2) ih

end model

/-! ### 定义 5.4 与 Foundation 的序数 -/

/-- 定义 5.4：`𝗭𝗙` 证明，一个集合满足定义 5.4，当且仅当它是 Foundation 的序数（传递，并且任意两个元素满足三者之一）。 -/
theorem isOrd_iff_isOrdinal :
    𝗭𝗙 ⊢ (“∀ x, !IsOrd.dfn x ↔ !IsOrdinal.dfn x” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  exact fun x => isOrd_iff

/-! ### 定理 5.3 -/

/-- 定理 5.3 第 1 条：`𝗭𝗙` 证明序数 `α` 的元素都是序数，并且 `α` 的元素恰好是小于 `α` 的序数。 -/
theorem ordinal_mem_isOrd :
    𝗭𝗙 ⊢ (“∀ a, !IsOrd.dfn a → (∀ x ∈ a, !IsOrd.dfn x) ∧ ∀ x, x ∈ a ↔ (!IsOrd.dfn x ∧ x ∈ a)” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro a ha x hx
  have : IsOrdinal a := isOrd_iff.1 ha
  exact isOrd_iff.2 (this.of_mem hx)

/-- 定理 5.3 第 2 条：`𝗭𝗙` 证明对序数 `α`、`β`，`α ∉ α`；`α ∈ β`、`α = β`、`β ∈ α` 至少一个成立，并且任意两个不同时成立。 -/
theorem ordinal_trichotomy :
    𝗭𝗙 ⊢ (“∀ a b, !IsOrd.dfn a → !IsOrd.dfn b → ¬a ∈ a ∧ (a ∈ b ∨ a = b ∨ b ∈ a) ∧
      ¬(a ∈ b ∧ a = b) ∧ ¬(a ∈ b ∧ b ∈ a) ∧ ¬(a = b ∧ b ∈ a)” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro a b ha hb
  have : IsOrdinal a := isOrd_iff.1 ha
  have : IsOrdinal b := isOrd_iff.1 hb
  -- "至多一个"用正则公理：没有集合属于自己（`mem_irrefl`），没有两个集合互相属于（`mem_asymm`）。
  refine ⟨mem_irrefl a, IsOrdinal.mem_trichotomy a b, ?_, ?_, ?_⟩
  · exact not_and_or.1 fun ⟨h, e⟩ => mem_irrefl a (e ▸ h)
  · exact not_and_or.1 fun ⟨h, h'⟩ => mem_asymm h h'
  · exact not_and_or.1 fun ⟨e, h⟩ => mem_irrefl a (e ▸ h)

/-- 定理 5.3 第 3 条：`𝗭𝗙` 证明对序数 `α`、`β`，`α ≤ β`（即 `α ∈ β` 或 `α = β`）当且仅当 `α ⊆ β`。 -/
theorem ordinal_le_iff_subset :
    𝗭𝗙 ⊢ (“∀ a b, !IsOrd.dfn a → !IsOrd.dfn b → ((a ∈ b ∨ a = b) ↔ a ⊆ b)” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro a b ha hb
  have : IsOrdinal a := isOrd_iff.1 ha
  have : IsOrdinal b := isOrd_iff.1 hb
  rw [IsOrdinal.subset_iff, or_comm]

/-- 定理 5.3 第 4 条：`𝗭𝗙` 证明，对由序数组成的集合 `A`：`A` 非空时有最小元；`A` 是传递集时 `A` 是序数；`⋃A` 是序数，大于等于 `A` 的每个元素，并且不大于每个这样的序数。 -/
theorem ordinal_set_least_sUnion :
    𝗭𝗙 ⊢ (“∀ A, (∀ a ∈ A, !IsOrd.dfn a) →
      ((∃ a, a ∈ A) → ∃ m ∈ A, ∀ b ∈ A, m ∈ b ∨ m = b) ∧
      ((∀ a ∈ A, a ⊆ A) → !IsOrd.dfn A) ∧
      ∀ u, !sUnion.dfn u A → !IsOrd.dfn u ∧ (∀ a ∈ A, a ∈ u ∨ a = u) ∧
        ∀ b, !IsOrd.dfn b → (∀ a ∈ A, a ∈ b ∨ a = b) → u ∈ b ∨ u = b” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro A hA
  have hA' : ∀ a ∈ A, IsOrdinal a := fun a h => isOrd_iff.1 (hA a h)
  have hU : IsOrdinal (⋃ˢ A) := IsOrdinal.sUnion hA'
  refine ⟨fun x hx => ?_, fun htr => ?_, isOrd_iff.2 hU, fun a haA => ?_, fun b hb hAb => ?_⟩
  · -- 由正则公理，`A` 有元素 `m` 与 `A` 没有公共元素，由第 2 条，`m` 不大于 `A` 的每个元素。
    have : IsNonempty A := ⟨x, hx⟩
    obtain ⟨m, hmA, hm⟩ := foundation A
    refine ⟨m, hmA, fun b hbA => ?_⟩
    have : IsOrdinal m := hA' m hmA
    have : IsOrdinal b := hA' b hbA
    rcases IsOrdinal.mem_trichotomy m b with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hm b hbA h).elim
  · exact isOrd_iff.2 (IsOrdinal.of_transitive_of_isOrdinal ⟨htr⟩ hA')
  · -- 由第 3 条，`α ⊆ ⋃A` 就是 `α ≤ ⋃A`。
    have : IsOrdinal a := hA' a haA
    rw [or_comm, ← IsOrdinal.subset_iff]
    exact subset_sUnion_of_mem haA
  · -- `A` 的元素都是 `β` 的子集，所以 `⋃A ⊆ β`。
    have : IsOrdinal b := isOrd_iff.1 hb
    rw [or_comm, ← IsOrdinal.subset_iff]
    intro z hz
    obtain ⟨a, haA, hza⟩ := mem_sUnion_iff.1 hz
    have : IsOrdinal a := hA' a haA
    have hab : a ⊆ b := IsOrdinal.subset_iff.2 (hAb a haA).symm
    exact hab z hza

/-- 定理 5.3 第 5 条：`𝗭𝗙` 证明对序数 `α`，`S(α) = α ∪ {α}` 是序数，`α ∈ S(α)`，并且 `S(α)` 不大于每个大于 `α` 的序数。 -/
theorem ordinal_succ :
    𝗭𝗙 ⊢ (“∀ a, !IsOrd.dfn a → ∀ s, !succ.dfn s a → !IsOrd.dfn s ∧ a ∈ s ∧
      ∀ b, !IsOrd.dfn b → a ∈ b → s ∈ b ∨ s = b” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro a ha
  have : IsOrdinal a := isOrd_iff.1 ha
  refine ⟨isOrd_iff.2 inferInstance, fun b hb hab => ?_⟩
  -- `α ∈ β` 推出 `α ⊆ β`，所以 `S(α) ⊆ β`。
  have : IsOrdinal b := isOrd_iff.1 hb
  rw [or_comm, ← IsOrdinal.subset_iff]
  exact Ordinal.subset_succ_iff.2 hab

/-! ### 定理 5.4 -/

/-- 定理 5.4：`𝗭𝗙` 证明没有集合恰好以全体序数为元素。 -/
theorem no_set_of_all_ordinals :
    𝗭𝗙 ⊢ (“¬∃ O, ∀ x, x ∈ O ↔ !IsOrd.dfn x” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro O
  by_contra! h
  -- 由定理 5.3 第 1 条 `O` 是由序数组成的传递集，由第 4 条 `O` 是序数，于是 `O ∈ O`。
  have hO : ∀ x ∈ O, IsOrdinal x := fun x hx => isOrd_iff.1 ((h x).1 hx)
  have hOrd : IsOrdinal O := IsOrdinal.of_transitive_of_isOrdinal
    ⟨fun x hx y hy => (h y).2 (isOrd_iff.2 ((hO x hx).of_mem hy))⟩ hO
  exact mem_irrefl O ((h O).2 (isOrd_iff.2 hOrd))

/-! ### 定理 5.6 -/

/-- 定理 5.6 第 1 条：对每个公式 `φ(x)`，参数加全称量词，`𝗭𝗙` 证明：如果对每个序数 `α`，`φ` 对小于 `α` 的序数成立推出 `φ(α)`，那么 `φ` 对每个序数成立。 -/
theorem ord_induction (φ : SetTheorySemiproposition 1) :
    𝗭𝗙 ⊢ (“(∀ a, !IsOrd.dfn a → (∀ b ∈ a, !φ b) → !φ a) → ∀ a, !IsOrd.dfn a → !φ a” :
      SetTheoryProposition).univCl := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro f ih
  -- `φ` 在参数取 `f` 时定义的谓词可以用于分离模式。
  refine ord_induction' (fun x => Semiformula.Eval ![x] f φ)
    ⟨⟨Rew.rewriteMap f ▹ φ, fun w => ?_⟩⟩ ih
  simp [Semiformula.eval_rewriteMap, ← Matrix.fun_eq_vec_one]

/-- 定理 5.6 第 2 条：对每个公式 `φ(x)`，参数加全称量词，`𝗭𝗙` 证明：如果 `φ(0)`；对每个序数 `α`，`φ(α)` 推出 `φ(S(α))`；对每个极限序数 `λ`（非空、不是任何序数的后继的序数），`φ` 对 `λ` 的元素成立推出 `φ(λ)`；那么 `φ` 对每个序数成立。 -/
theorem ord_induction_cases (φ : SetTheorySemiproposition 1) :
    𝗭𝗙 ⊢ (“(∀ e, !isEmpty e → !φ e) → (∀ a, !IsOrd.dfn a → !φ a → ∀ s, !succ.dfn s a → !φ s) →
      (∀ l, !IsOrd.dfn l → (∃ x, x ∈ l) → ¬(∃ b, !IsOrd.dfn b ∧ !succ.dfn l b) →
        (∀ b ∈ l, !φ b) → !φ l) → ∀ a, !IsOrd.dfn a → !φ a” :
      SetTheoryProposition).univCl := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro f h0 hs hl
  refine ord_induction_cases' (fun x => Semiformula.Eval ![x] f φ)
    ⟨⟨Rew.rewriteMap f ▹ φ, fun w => ?_⟩⟩ h0 hs hl
  simp [Semiformula.eval_rewriteMap, ← Matrix.fun_eq_vec_one]

end AC.Ch05
