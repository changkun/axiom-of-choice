import AC.Ch18.Cohen

/-!
# 独立性（定理 18.8，推论 18.3 中关于 CH 的一句）

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

定理 18.8 中的几个命题写成 Foundation 的集合论句子。实数是 `ω` 的子集（18.5 节），`|x| ≤ |y|`、等势和有限
是第 16 章的公式 `cardLe.dfn`、`equinum.dfn`、`isFinite.dfn`，连续统假设是第 16 章的句子 `ch`。可证性是 Foundation 的 `𝗭𝗙 ⊢ σ`，相容是
`Entailment.Consistent`。Foundation 在 Lean 中证明了 `𝗭𝗙` 相容（`zf_consistent`），所以正文的前提
"ZF 相容"在 Lean 中成立；定理 18.8 第二句和推论 18.3 第二句因此写成不带这个前提的不可证性。
这些命题都只有陈述，没有证明。
-/

namespace AC.Ch18

universe u

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-! ### 句子 -/

/-- 定理 18.8 所用：句子"有一个无穷的实数集，它没有可数无穷子集"。实数集是 `𝒫(ω)` 的子集 `A`；`A` 有
可数无穷子集，当且仅当有从 `ω` 到 `A` 的单射。 -/
def infiniteRealsWithoutCountable : SetTheorySentence :=
  “∃ w p A, !isω w ∧ !power.dfn p w ∧ A ⊆ p ∧ ¬!Ch16.isFinite.dfn A ∧ ¬!Ch16.cardLe.dfn w A”

/-- 定理 18.8 所用：`AC_ω(ℝ)`（定义 7.1）写成句子：对从 `ω` 到 `𝒫(𝒫(ω))` 的每个函数 `F`，如果每个
`F(n)` 非空，就有从 `ω` 到 `𝒫(ω)` 的函数 `c` 使 `c(n) ∈ F(n)`。 -/
def acOmegaReals : SetTheorySentence :=
  f“∀ w p q F, !isω w → !power.dfn p w → !power.dfn q p → F ∈ !function.dfn q w →
    (∀ n ∈ w, ∀ X, !kpair.dfn n X ∈ F → ∃ x, x ∈ X) →
    ∃ c, c ∈ !function.dfn p w ∧ ∀ n ∈ w, ∀ X x, !kpair.dfn n X ∈ F → !kpair.dfn n x ∈ c → x ∈ X”

/-- 定理 18.8 所用：句子"`ℝ` 可以良序化"：`𝒫(ω)` 上有一个良序 `r`，即自反、反对称、传递、任意两个元素
可比较的关系，并且 `𝒫(ω)` 的每个非空子集有最小元。 -/
def realsWellOrderable : SetTheorySentence :=
  f“∀ w p, !isω w → !power.dfn p w → ∃ r,
    (∀ x ∈ p, ∀ y ∈ p, !kpair.dfn x y ∈ r ∨ !kpair.dfn y x ∈ r) ∧
    (∀ x ∈ p, ∀ y ∈ p, !kpair.dfn x y ∈ r → !kpair.dfn y x ∈ r → x = y) ∧
    (∀ x ∈ p, ∀ y ∈ p, ∀ z ∈ p, !kpair.dfn x y ∈ r → !kpair.dfn y z ∈ r → !kpair.dfn x z ∈ r) ∧
    ∀ s, s ⊆ p → (∃ x, x ∈ s) → ∃ m ∈ s, ∀ x ∈ s, !kpair.dfn m x ∈ r”

/-- 定理 18.8 所用：句子"每个无穷集都有可数无穷子集"，即对每个无穷集 `x` 有从 `ω` 到 `x` 的单射。 -/
def infiniteHasCountable : SetTheorySentence :=
  “∀ x, ¬!Ch16.isFinite.dfn x → ∃ w, !isω w ∧ !Ch16.cardLe.dfn w x”

section model

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- 定理 18.8 所用：句子 `infiniteRealsWithoutCountable` 在 ZF 的模型中成立，当且仅当 `𝒫(ω)` 有一个无穷
子集 `A`，没有从 `ω` 到 `A` 的单射。 -/
theorem models_infiniteRealsWithoutCountable_iff :
    V↓[ℒₛₑₜ] ⊧ infiniteRealsWithoutCountable ↔
      ∃ A : V, A ⊆ ℘ (ω : V) ∧ ¬Ch16.IsFin A ∧ ¬Ch16.CardLe (ω : V) A := by
  simp [infiniteRealsWithoutCountable, models_iff]

/-- 定理 18.8 所用：句子 `acOmegaReals` 在 ZF 的模型中成立，当且仅当对每个从 `ω` 到 `𝒫(𝒫(ω))` 的函数
`F`，只要每个 `F(n)` 非空，就有从 `ω` 到 `𝒫(ω)` 的函数 `c` 使 `c(n) ∈ F(n)`。 -/
theorem models_acOmegaReals_iff :
    V↓[ℒₛₑₜ] ⊧ acOmegaReals ↔
      ∀ F ∈ (℘ (℘ (ω : V))) ^ (ω : V), (∀ n ∈ (ω : V), ∀ X, ⟨n, X⟩ₖ ∈ F → ∃ x, x ∈ X) →
        ∃ c ∈ (℘ (ω : V)) ^ (ω : V), ∀ n ∈ (ω : V), ∀ X x, ⟨n, X⟩ₖ ∈ F → ⟨n, x⟩ₖ ∈ c → x ∈ X := by
  simp only [acOmegaReals, models_iff]
  simp
  constructor
  · intro h F hF hne
    exact h _ _ _ F rfl rfl rfl hF hne
  · rintro h _ _ _ F rfl rfl rfl hF hne
    exact h F hF hne

/-- 定理 18.8 所用：句子 `realsWellOrderable` 在 ZF 的模型中成立，当且仅当 `𝒫(ω)` 上有一个良序。 -/
theorem models_realsWellOrderable_iff :
    V↓[ℒₛₑₜ] ⊧ realsWellOrderable ↔
      ∃ r : V, (∀ x ∈ ℘ (ω : V), ∀ y ∈ ℘ (ω : V), ⟨x, y⟩ₖ ∈ r ∨ ⟨y, x⟩ₖ ∈ r) ∧
        (∀ x ∈ ℘ (ω : V), ∀ y ∈ ℘ (ω : V), ⟨x, y⟩ₖ ∈ r → ⟨y, x⟩ₖ ∈ r → x = y) ∧
        (∀ x ∈ ℘ (ω : V), ∀ y ∈ ℘ (ω : V), ∀ z ∈ ℘ (ω : V),
          ⟨x, y⟩ₖ ∈ r → ⟨y, z⟩ₖ ∈ r → ⟨x, z⟩ₖ ∈ r) ∧
        ∀ s ⊆ ℘ (ω : V), (∃ x, x ∈ s) → ∃ m ∈ s, ∀ x ∈ s, ⟨m, x⟩ₖ ∈ r := by
  simp [realsWellOrderable, models_iff]

/-- 定理 18.8 所用：句子 `infiniteHasCountable` 在 ZF 的模型中成立，当且仅当每个无穷集 `x` 都有从 `ω` 到 `x`
的单射。 -/
theorem models_infiniteHasCountable_iff :
    V↓[ℒₛₑₜ] ⊧ infiniteHasCountable ↔ ∀ x : V, ¬Ch16.IsFin x → Ch16.CardLe (ω : V) x := by
  simp [infiniteHasCountable, models_iff]

end model

/-! ### 定理 18.8 和推论 18.3 -/

/-- 定理 18.8 第一句：如果 ZF 相容，那么 ZF 加上"有一个无穷的实数集，它没有可数无穷子集"也相容。只有陈述，
没有证明。 -/
def RelConsistencyCohen : Prop :=
  Entailment.Consistent 𝗭𝗙 → Entailment.Consistent (insert infiniteRealsWithoutCountable 𝗭𝗙)

/-- 定理 18.8 第二句：ZF 不能证明 `AC_ω(ℝ)`；正文的前提"ZF 相容"在 Lean 中是定理 `zf_consistent`。只有
陈述，没有证明。 -/
def NotProvesACOmegaReals : Prop := ¬𝗭𝗙 ⊢ acOmegaReals

/-- 定理 18.8 第二句：ZF 不能证明"`ℝ` 可以良序化"。只有陈述，没有证明。 -/
def NotProvesRealsWellOrderable : Prop := ¬𝗭𝗙 ⊢ realsWellOrderable

/-- 定理 18.8 第二句：ZF 不能证明"每个无穷集都有可数无穷子集"。只有陈述，没有证明。 -/
def NotProvesInfiniteHasCountable : Prop := ¬𝗭𝗙 ⊢ infiniteHasCountable

/-- 定理 18.8 第二句：ZF 不能证明选择公理。选择公理是 Foundation 的 `Axiom.choice`，即定理 1.4 的形式；
`𝗭𝗙𝗖` 就是 `𝗭𝗙` 加上它。只有陈述，没有证明。 -/
def NotProvesChoice : Prop := ¬𝗭𝗙 ⊢ Axiom.choice

/-- 推论 18.3 第二句中关于 `CH` 的部分：ZFC 不能证明 `CH`；前提"ZF 相容"在 Lean 中是定理。只有陈述，
没有证明。 -/
def NotProvesCH : Prop := ¬𝗭𝗙𝗖 ⊢ Ch16.ch

end AC.Ch18
