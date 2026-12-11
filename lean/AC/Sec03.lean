import Foundation.FirstOrder.SetTheory.ZF.ZF

/-!
# 第 0.3 节 关系、函数与序

本节的四个定理都是 ZF 的定理。与第 0.2 节一样，陈述建立在数理逻辑库 Foundation 上：每个声明都说
`𝗭𝗙` 证明集合论语言 `ℒₛₑₜ` 中的一个句子，这个句子就是正文的陈述写成的句子。

有序对 `(a, b)` 是 Foundation 的 Kuratowski 有序对 `kpair a b = {{a}, {a, b}}`，句子中用它的定义公式
`kpair.dfn` 表示。关系是一个集合 `R`，`x R y` 写成 `(x, y) ∈ R`；偏序集 `(P, ≤)` 写成两个集合 `P`
和 `R`。定理用到的概念（等价关系、等价类、商集、划分、偏序、线序、最大元、最小元、极大元、极小元）
各定义两次：一次是模型中集合的谓词，一次是 `ℒₛₑₜ` 的公式。`… via …` 的实例证明在 `𝗭𝗙` 的每个模型中
公式定义的就是谓词；句子用的是公式。定理 0.3.1 的有序对、定理 0.3.3 的等价类和商集、第 4 条的关系 `E`
在句子中写成"有集合 `c`，它的元素恰好是……"，由外延公理这样的集合只有一个。

证明都分两步：先在 `𝗭𝗙` 的任意一个模型 `V` 中按正文的论证验证句子成立，再由 Foundation 的完备性定理
`SetTheory.complete` 得到可证。模型中的论证用到 Foundation 的引理：`mem_ext`（外延公理）、
`separation_exists`（分离模式），以及 Foundation 由配对公理、并集公理、幂集公理和分离模式造出的
单元集、无序对、幂集 `℘` 和笛卡尔积 `×ˢ`。

Foundation 的 `𝗭𝗙` 与定义 0.2.1 在写法上的差别，见正文第 0.2 节的"Lean 形式化"一节。
Foundation 建立在 Mathlib 上。Lean 这一层的论证（例如 Foundation 对完备性定理的证明）用到
Lean 内置的选择公理 `Classical.choice`，所以每个声明的公理报告都含它，这里 Lean 没有检查
选择公理的使用；`𝗭𝗙` 的公理中没有选择公理，陈述本身说的是 ZF 中的可证性。
-/

namespace AC.Sec03

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-! ### 概念：谓词与公式 -/

section notions

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- 等价关系（第 0.3 节"等价关系与商集"）：`R` 的元素都是 `A` 的两个元素组成的有序对，`R` 在 `A` 上自反，并且对称、传递。 -/
def IsEquivRelOn (R A : V) : Prop :=
  (∀ p ∈ R, ∃ x ∈ A, ∃ y ∈ A, p = ⟨x, y⟩ₖ) ∧ (∀ x ∈ A, ⟨x, x⟩ₖ ∈ R) ∧
    (∀ x y, ⟨x, y⟩ₖ ∈ R → ⟨y, x⟩ₖ ∈ R) ∧
    (∀ x y z, ⟨x, y⟩ₖ ∈ R → ⟨y, z⟩ₖ ∈ R → ⟨x, z⟩ₖ ∈ R)

/-- 等价关系（第 0.3 节"等价关系与商集"）写成 `ℒₛₑₜ` 的公式。 -/
def IsEquivRelOn.dfn : SetTheorySemisentence 2 :=
  “R A. (∀ p ∈ R, ∃ x ∈ A, ∃ y ∈ A, !kpair.dfn p x y) ∧
    (∀ x ∈ A, ∃ p, !kpair.dfn p x x ∧ p ∈ R) ∧
    (∀ x y, (∃ p, !kpair.dfn p x y ∧ p ∈ R) → ∃ q, !kpair.dfn q y x ∧ q ∈ R) ∧
    (∀ x y z, (∃ p, !kpair.dfn p x y ∧ p ∈ R) → (∃ q, !kpair.dfn q y z ∧ q ∈ R) →
      ∃ r, !kpair.dfn r x z ∧ r ∈ R)”

/-- 等价关系（第 0.3 节"等价关系与商集"）：在 `𝗭𝗙` 的每个模型中，公式定义的就是谓词。 -/
instance IsEquivRelOn.defined : ℒₛₑₜ-relation[V] IsEquivRelOn via IsEquivRelOn.dfn :=
  ⟨fun v => by simp [IsEquivRelOn, IsEquivRelOn.dfn]⟩

/-- 等价类（第 0.3 节"等价关系与商集"）：`c` 是 `[x] = {z ∈ A : x R z}`，即 `c` 的元素恰好是满足 `x R z` 的 `z ∈ A`。 -/
def IsEqvClass (c A R x : V) : Prop := ∀ z, z ∈ c ↔ z ∈ A ∧ ⟨x, z⟩ₖ ∈ R

/-- 等价类（第 0.3 节"等价关系与商集"）写成 `ℒₛₑₜ` 的公式。 -/
def IsEqvClass.dfn : SetTheorySemisentence 4 :=
  “c A R x. ∀ z, z ∈ c ↔ z ∈ A ∧ ∃ p, !kpair.dfn p x z ∧ p ∈ R”

/-- 等价类（第 0.3 节"等价关系与商集"）：在 `𝗭𝗙` 的每个模型中，公式定义的就是谓词。 -/
instance IsEqvClass.defined : ℒₛₑₜ-relation₄[V] IsEqvClass via IsEqvClass.dfn :=
  ⟨fun v => by simp [IsEqvClass, IsEqvClass.dfn]⟩

/-- 等价类（第 0.3 节"等价关系与商集"）：谓词可由公式定义，分离模式因此可以用它。 -/
instance IsEqvClass.definable : ℒₛₑₜ-relation₄[V] IsEqvClass := IsEqvClass.defined.to_definable

/-- 商集（第 0.3 节"等价关系与商集"）：`Q` 是 `A/R = {[x] : x ∈ A}`，即 `Q` 的元素恰好是 `A` 的元素的等价类。 -/
def IsQuotientSet (Q A R : V) : Prop := ∀ c, c ∈ Q ↔ ∃ x ∈ A, IsEqvClass c A R x

/-- 商集（第 0.3 节"等价关系与商集"）写成 `ℒₛₑₜ` 的公式。 -/
def IsQuotientSet.dfn : SetTheorySemisentence 3 :=
  “Q A R. ∀ c, c ∈ Q ↔ ∃ x ∈ A, !IsEqvClass.dfn c A R x”

/-- 商集（第 0.3 节"等价关系与商集"）：在 `𝗭𝗙` 的每个模型中，公式定义的就是谓词。 -/
instance IsQuotientSet.defined : ℒₛₑₜ-relation₃[V] IsQuotientSet via IsQuotientSet.dfn :=
  ⟨fun v => by simp [IsQuotientSet, IsQuotientSet.dfn]⟩

/-- 划分（第 0.3 节"等价关系与商集"）：`F` 的元素都是 `A` 的非空子集，两个不同的元素没有公共元素，并且 `⋃ F = A`。 -/
def IsPartitionOf (F A : V) : Prop :=
  (∀ C ∈ F, C ⊆ A ∧ ∃ z, z ∈ C) ∧ (∀ C ∈ F, ∀ D ∈ F, C ≠ D → ¬∃ z, z ∈ C ∧ z ∈ D) ∧
    ⋃ˢ F = A

/-- 划分（第 0.3 节"等价关系与商集"）写成 `ℒₛₑₜ` 的公式，`!sUnion.dfn A F` 说 `A = ⋃ F`。 -/
def IsPartitionOf.dfn : SetTheorySemisentence 2 :=
  “F A. (∀ C ∈ F, (∀ z ∈ C, z ∈ A) ∧ ∃ z, z ∈ C) ∧
    (∀ C ∈ F, ∀ D ∈ F, C ≠ D → ¬∃ z, z ∈ C ∧ z ∈ D) ∧ !sUnion.dfn A F”

/-- 划分（第 0.3 节"等价关系与商集"）：在 `𝗭𝗙` 的每个模型中，公式定义的就是谓词。 -/
instance IsPartitionOf.defined : ℒₛₑₜ-relation[V] IsPartitionOf via IsPartitionOf.dfn :=
  ⟨fun v => by simp [IsPartitionOf, IsPartitionOf.dfn, subset_def, imp_iff_not_or, eq_comm]⟩

/-- 定理 0.3.3 第 4 条的关系 `E`：它的元素恰好是满足 `x, y ∈ A`、并且 `F` 有一个元素同时含有 `x` 和 `y` 的有序对 `(x, y)`。 -/
def IsPartitionRel (E F A : V) : Prop :=
  ∀ p, p ∈ E ↔ ∃ x ∈ A, ∃ y ∈ A, p = ⟨x, y⟩ₖ ∧ ∃ C ∈ F, x ∈ C ∧ y ∈ C

/-- 定理 0.3.3 第 4 条的关系 `E` 写成 `ℒₛₑₜ` 的公式。 -/
def IsPartitionRel.dfn : SetTheorySemisentence 3 :=
  “E F A. ∀ p, p ∈ E ↔ ∃ x ∈ A, ∃ y ∈ A, !kpair.dfn p x y ∧ ∃ C ∈ F, x ∈ C ∧ y ∈ C”

/-- 定理 0.3.3 第 4 条的关系 `E`：在 `𝗭𝗙` 的每个模型中，公式定义的就是谓词。 -/
instance IsPartitionRel.defined : ℒₛₑₜ-relation₃[V] IsPartitionRel via IsPartitionRel.dfn :=
  ⟨fun v => by simp [IsPartitionRel, IsPartitionRel.dfn]⟩

/-- 偏序（第 0.3 节"偏序、线序与良序"）：`R` 的元素都是 `P` 的两个元素组成的有序对，`R` 在 `P` 上自反，并且反对称、传递。 -/
def IsPartialOrderOn (R P : V) : Prop :=
  (∀ p ∈ R, ∃ x ∈ P, ∃ y ∈ P, p = ⟨x, y⟩ₖ) ∧ (∀ x ∈ P, ⟨x, x⟩ₖ ∈ R) ∧
    (∀ x y, ⟨x, y⟩ₖ ∈ R → ⟨y, x⟩ₖ ∈ R → x = y) ∧
    (∀ x y z, ⟨x, y⟩ₖ ∈ R → ⟨y, z⟩ₖ ∈ R → ⟨x, z⟩ₖ ∈ R)

/-- 偏序（第 0.3 节"偏序、线序与良序"）写成 `ℒₛₑₜ` 的公式。 -/
def IsPartialOrderOn.dfn : SetTheorySemisentence 2 :=
  “R P. (∀ p ∈ R, ∃ x ∈ P, ∃ y ∈ P, !kpair.dfn p x y) ∧
    (∀ x ∈ P, ∃ p, !kpair.dfn p x x ∧ p ∈ R) ∧
    (∀ x y, (∃ p, !kpair.dfn p x y ∧ p ∈ R) → (∃ q, !kpair.dfn q y x ∧ q ∈ R) → x = y) ∧
    (∀ x y z, (∃ p, !kpair.dfn p x y ∧ p ∈ R) → (∃ q, !kpair.dfn q y z ∧ q ∈ R) →
      ∃ r, !kpair.dfn r x z ∧ r ∈ R)”

/-- 偏序（第 0.3 节"偏序、线序与良序"）：在 `𝗭𝗙` 的每个模型中，公式定义的就是谓词。 -/
instance IsPartialOrderOn.defined : ℒₛₑₜ-relation[V] IsPartialOrderOn via IsPartialOrderOn.dfn :=
  ⟨fun v => by simp [IsPartialOrderOn, IsPartialOrderOn.dfn]⟩

/-- 线序（第 0.3 节"偏序、线序与良序"）：`R` 是 `P` 上的偏序，并且 `P` 的任意两个元素都可比较。 -/
def IsLinearOrderOn (R P : V) : Prop :=
  IsPartialOrderOn R P ∧ ∀ x ∈ P, ∀ y ∈ P, ⟨x, y⟩ₖ ∈ R ∨ ⟨y, x⟩ₖ ∈ R

/-- 线序（第 0.3 节"偏序、线序与良序"）写成 `ℒₛₑₜ` 的公式。 -/
def IsLinearOrderOn.dfn : SetTheorySemisentence 2 :=
  “R P. !IsPartialOrderOn.dfn R P ∧
    ∀ x ∈ P, ∀ y ∈ P, (∃ p, !kpair.dfn p x y ∧ p ∈ R) ∨ ∃ q, !kpair.dfn q y x ∧ q ∈ R”

/-- 线序（第 0.3 节"偏序、线序与良序"）：在 `𝗭𝗙` 的每个模型中，公式定义的就是谓词。 -/
instance IsLinearOrderOn.defined : ℒₛₑₜ-relation[V] IsLinearOrderOn via IsLinearOrderOn.dfn :=
  ⟨fun v => by simp [IsLinearOrderOn, IsLinearOrderOn.dfn]⟩

/-- 最大元（第 0.3 节"偏序、线序与良序"）：`a ∈ P`，并且对每个 `x ∈ P` 有 `x R a`。 -/
def IsGreatestElem (a P R : V) : Prop := a ∈ P ∧ ∀ x ∈ P, ⟨x, a⟩ₖ ∈ R

/-- 最大元（第 0.3 节"偏序、线序与良序"）写成 `ℒₛₑₜ` 的公式。 -/
def IsGreatestElem.dfn : SetTheorySemisentence 3 :=
  “a P R. a ∈ P ∧ ∀ x ∈ P, ∃ p, !kpair.dfn p x a ∧ p ∈ R”

/-- 最大元（第 0.3 节"偏序、线序与良序"）：在 `𝗭𝗙` 的每个模型中，公式定义的就是谓词。 -/
instance IsGreatestElem.defined : ℒₛₑₜ-relation₃[V] IsGreatestElem via IsGreatestElem.dfn :=
  ⟨fun v => by simp [IsGreatestElem, IsGreatestElem.dfn]⟩

/-- 最小元（第 0.3 节"偏序、线序与良序"）：`a ∈ P`，并且对每个 `x ∈ P` 有 `a R x`。 -/
def IsLeastElem (a P R : V) : Prop := a ∈ P ∧ ∀ x ∈ P, ⟨a, x⟩ₖ ∈ R

/-- 最小元（第 0.3 节"偏序、线序与良序"）写成 `ℒₛₑₜ` 的公式。 -/
def IsLeastElem.dfn : SetTheorySemisentence 3 :=
  “a P R. a ∈ P ∧ ∀ x ∈ P, ∃ p, !kpair.dfn p a x ∧ p ∈ R”

/-- 最小元（第 0.3 节"偏序、线序与良序"）：在 `𝗭𝗙` 的每个模型中，公式定义的就是谓词。 -/
instance IsLeastElem.defined : ℒₛₑₜ-relation₃[V] IsLeastElem via IsLeastElem.dfn :=
  ⟨fun v => by simp [IsLeastElem, IsLeastElem.dfn]⟩

/-- 极大元（第 0.3 节"极大元、链与上界"）：`m ∈ P`，并且对 `x ∈ P`，`m R x` 推出 `x = m`。 -/
def IsMaximalElem (m P R : V) : Prop := m ∈ P ∧ ∀ x ∈ P, ⟨m, x⟩ₖ ∈ R → x = m

/-- 极大元（第 0.3 节"极大元、链与上界"）写成 `ℒₛₑₜ` 的公式。 -/
def IsMaximalElem.dfn : SetTheorySemisentence 3 :=
  “m P R. m ∈ P ∧ ∀ x ∈ P, (∃ p, !kpair.dfn p m x ∧ p ∈ R) → x = m”

/-- 极大元（第 0.3 节"极大元、链与上界"）：在 `𝗭𝗙` 的每个模型中，公式定义的就是谓词。 -/
instance IsMaximalElem.defined : ℒₛₑₜ-relation₃[V] IsMaximalElem via IsMaximalElem.dfn :=
  ⟨fun v => by simp [IsMaximalElem, IsMaximalElem.dfn]⟩

/-- 极小元（第 0.3 节"极大元、链与上界"）：`m ∈ P`，并且对 `x ∈ P`，`x R m` 推出 `x = m`。 -/
def IsMinimalElem (m P R : V) : Prop := m ∈ P ∧ ∀ x ∈ P, ⟨x, m⟩ₖ ∈ R → x = m

/-- 极小元（第 0.3 节"极大元、链与上界"）写成 `ℒₛₑₜ` 的公式。 -/
def IsMinimalElem.dfn : SetTheorySemisentence 3 :=
  “m P R. m ∈ P ∧ ∀ x ∈ P, (∃ p, !kpair.dfn p x m ∧ p ∈ R) → x = m”

/-- 极小元（第 0.3 节"极大元、链与上界"）：在 `𝗭𝗙` 的每个模型中，公式定义的就是谓词。 -/
instance IsMinimalElem.defined : ℒₛₑₜ-relation₃[V] IsMinimalElem via IsMinimalElem.dfn :=
  ⟨fun v => by simp [IsMinimalElem, IsMinimalElem.dfn]⟩

end notions

/-! ### 在模型中的论证 -/

section model

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- 定理 0.3.2 的唯一性：在 `𝗭𝗙` 的模型中，元素由 `P` 描述的集合如果有一个，就恰有一个（定理 0.2.1 的论证）。 -/
private lemma existsUnique_of_mem_iff {P : V → Prop} {s : V} (hs : ∀ z, z ∈ s ↔ P z) :
    ∃! s : V, ∀ z, z ∈ s ↔ P z :=
  ⟨s, hs, fun _ ht => mem_ext fun z => (ht z).trans (hs z).symm⟩

/-! #### 定理 0.3.1 -/

/-- 定理 0.3.1 的论证用到的定义 0.3.1：`(a, b)` 的元素恰好是 `{a}` 和 `{a, b}`。 -/
private lemma mem_kpair {a b z : V} : z ∈ (⟨a, b⟩ₖ : V) ↔ z = {a} ∨ z = {a, b} := by
  simp [kpair]

/-- 定理 0.3.1 的论证（在模型中）：`{a}` 属于 `(c, d)` 给出 `a = c`；再分 `a = b` 和 `a ≠ b` 两种情形得到 `b = d`。 -/
private lemma pair_eq_iff' {a b c d : V} : (⟨a, b⟩ₖ : V) = ⟨c, d⟩ₖ ↔ a = c ∧ b = d := by
  constructor
  swap
  · rintro ⟨rfl, rfl⟩; rfl
  intro h
  -- 先证 `a = c`：`{a}` 是 `(c, d)` 的元素，所以等于 `{c}` 或 `{c, d}`，两种情形下 `c ∈ {a}`。
  have hac : a = c := by
    have h1 : ({a} : V) ∈ (⟨c, d⟩ₖ : V) := h ▸ mem_kpair.2 (Or.inl rfl)
    have hc : c ∈ ({a} : V) := by
      rcases mem_kpair.1 h1 with h1 | h1 <;> rw [h1] <;> simp
    exact (mem_singleton_iff.1 hc).symm
  subst hac
  refine ⟨rfl, ?_⟩
  by_cases hab : a = b
  · -- `a = b`：`(a, d) = (a, a) = {{a}}`，于是 `{a, d}` 等于 `{a}`，`d = a`。
    subst hab
    have h2 : ({a, d} : V) ∈ (⟨a, a⟩ₖ : V) := h ▸ mem_kpair.2 (Or.inr rfl)
    have hd : d ∈ ({a, d} : V) := by simp
    rcases mem_kpair.1 h2 with h2 | h2 <;> rw [h2] at hd <;> simpa [eq_comm] using hd
  · -- `a ≠ b`：`{a, b}` 是 `(a, d)` 的元素，不等于 `{a}`，所以等于 `{a, d}`，`b` 只能是 `d`。
    have h2 : ({a, b} : V) ∈ (⟨a, d⟩ₖ : V) := h ▸ mem_kpair.2 (Or.inr rfl)
    rcases mem_kpair.1 h2 with h2 | h2
    · have : b ∈ ({a} : V) := h2 ▸ (by simp)
      exact absurd (mem_singleton_iff.1 this).symm hab
    · have : b ∈ ({a, d} : V) := h2 ▸ (by simp)
      rcases mem_insert.1 this with h3 | h3
      · exact absurd h3.symm hab
      · exact mem_singleton_iff.1 h3

/-! #### 定理 0.3.3 -/

/-- 定理 0.3.3 用到的等价类 `[x]`：由分离模式从 `A` 中分出。 -/
private lemma eqvClass_exists (A R x : V) : ∃ c : V, IsEqvClass c A R x :=
  separation_exists A (fun z => ⟨x, z⟩ₖ ∈ R) (by definability)

/-- 定理 0.3.3 用到的事实：等价类是 `A` 的子集。 -/
private lemma IsEqvClass.mem {c A R x z : V} (hc : IsEqvClass c A R x) (hz : z ∈ c) : z ∈ A :=
  ((hc z).1 hz).1

/-- 定理 0.3.3 用到的事实：两个都是 `[x]` 的集合由外延公理相等。 -/
private lemma IsEqvClass.eq {c d A R x : V} (hc : IsEqvClass c A R x)
    (hd : IsEqvClass d A R x) : c = d :=
  mem_ext fun z => (hc z).trans (hd z).symm

/-- 定理 0.3.3 第 1 条的论证（在模型中）：由自反性，`x ∈ [x]`。 -/
private lemma mem_eqvClass_self' {A R x c : V} (hR : IsEquivRelOn R A) (hx : x ∈ A)
    (hc : IsEqvClass c A R x) : x ∈ c :=
  (hc x).2 ⟨hx, hR.2.1 x hx⟩

/-- 定理 0.3.3 第 2 条的论证（在模型中）：从左到右用第 1 条，从右到左用传递性，一次直接用，一次在对称性之后用。 -/
private lemma eqvClass_eq_iff' {A R x y c d : V} (hR : IsEquivRelOn R A) (hy : y ∈ A)
    (hc : IsEqvClass c A R x) (hd : IsEqvClass d A R y) : c = d ↔ ⟨x, y⟩ₖ ∈ R := by
  constructor
  · rintro rfl
    exact ((hc y).1 (mem_eqvClass_self' hR hy hd)).2
  · intro hxy
    have hyx : ⟨y, x⟩ₖ ∈ R := hR.2.2.1 x y hxy
    refine mem_ext fun z => (hc z).trans (Iff.trans ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
      (hd z).symm)
    · exact hR.2.2.2 x y z hxy h.2
    · exact hR.2.2.2 y x z hyx h.2

/-- 定理 0.3.3 第 3 条前一句的论证（在模型中）：公共元素 `z` 给出 `x R z` 和 `y R z`，由对称性和传递性 `x R y`，再用第 2 条。 -/
private lemma eqvClass_eq_or_disjoint' {A R x y c d : V} (hR : IsEquivRelOn R A) (hy : y ∈ A)
    (hc : IsEqvClass c A R x) (hd : IsEqvClass d A R y) : c = d ∨ ¬∃ z, z ∈ c ∧ z ∈ d := by
  refine or_iff_not_imp_right.2 fun h => ?_
  obtain ⟨z, hzc, hzd⟩ := not_not.1 h
  have hxz := ((hc z).1 hzc).2
  have hzy := hR.2.2.1 y z ((hd z).1 hzd).2
  exact (eqvClass_eq_iff' hR hy hc hd).2 (hR.2.2.2 x z y hxz hzy)

/-- 定理 0.3.3 第 3 条用到的商集 `A/R`：由分离模式从 `℘ A` 中分出，因为每个等价类都是 `A` 的子集。 -/
private lemma quotientSet_exists (A R : V) : ∃ Q : V, IsQuotientSet Q A R := by
  obtain ⟨Q, hQ⟩ :=
    separation_exists (℘ A) (fun c => ∃ x ∈ A, IsEqvClass c A R x) (by definability)
  refine ⟨Q, fun c => (hQ c).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
  obtain ⟨x, -, hc⟩ := h
  exact mem_power_iff.2 fun z hz => hc.mem hz

/-- 定理 0.3.3 第 3 条后一句的论证（在模型中）：等价类是 `A` 的子集，由第 1 条非空，由前一句两两相等或没有公共元素，它们的并集是 `A`。 -/
private lemma quotientSet_isPartition' {A R Q : V} (hR : IsEquivRelOn R A)
    (hQ : IsQuotientSet Q A R) : IsPartitionOf Q A := by
  refine ⟨fun C hC => ?_, fun C hC D hD hne => ?_, ?_⟩
  · obtain ⟨x, hx, hxC⟩ := (hQ C).1 hC
    exact ⟨fun z hz => hxC.mem hz, x, mem_eqvClass_self' hR hx hxC⟩
  · obtain ⟨x, -, hxC⟩ := (hQ C).1 hC
    obtain ⟨y, hy, hyD⟩ := (hQ D).1 hD
    exact (eqvClass_eq_or_disjoint' hR hy hxC hyD).resolve_left hne
  · refine mem_ext fun z => mem_sUnion_iff.trans ⟨?_, fun hz => ?_⟩
    · rintro ⟨C, hC, hzC⟩
      obtain ⟨x, -, hxC⟩ := (hQ C).1 hC
      exact hxC.mem hzC
    · obtain ⟨c, hc⟩ := eqvClass_exists A R z
      exact ⟨c, (hQ c).2 ⟨z, hz, hc⟩, mem_eqvClass_self' hR hz hc⟩

/-- 定理 0.3.3 第 4 条用到的事实：划分的两个元素有公共元素时相等。 -/
private lemma IsPartitionOf.eq_of_mem {F A C D z : V} (hF : IsPartitionOf F A) (hC : C ∈ F)
    (hD : D ∈ F) (hzC : z ∈ C) (hzD : z ∈ D) : C = D :=
  Classical.byContradiction fun hne => hF.2.1 C hC D hD hne ⟨z, hzC, hzD⟩

/-- 定理 0.3.3 第 4 条用到的事实：`A` 的每个元素属于划分的某个元素。 -/
private lemma IsPartitionOf.exists_mem {F A x : V} (hF : IsPartitionOf F A) (hx : x ∈ A) :
    ∃ C ∈ F, x ∈ C :=
  mem_sUnion_iff.1 (hF.2.2 ▸ hx)

/-- 定理 0.3.3 第 4 条的关系 `E`：由分离模式从 `A × A` 中分出。 -/
private lemma partitionRel_exists (F A : V) : ∃ E : V, IsPartitionRel E F A := by
  obtain ⟨E, hE⟩ := separation_exists (A ×ˢ A)
    (fun p => ∃ x ∈ A, ∃ y ∈ A, p = ⟨x, y⟩ₖ ∧ ∃ C ∈ F, x ∈ C ∧ y ∈ C) (by definability)
  refine ⟨E, fun p => (hE p).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
  obtain ⟨x, hx, y, hy, rfl, -⟩ := h
  exact kpair_mem_iff.2 ⟨hx, hy⟩

/-- 定理 0.3.3 第 4 条用到的事实：`x E y` 当且仅当 `x, y ∈ A` 并且 `F` 有一个元素同时含有两者。 -/
private lemma IsPartitionRel.kpair_mem {E F A x y : V} (hE : IsPartitionRel E F A) :
    ⟨x, y⟩ₖ ∈ E ↔ x ∈ A ∧ y ∈ A ∧ ∃ C ∈ F, x ∈ C ∧ y ∈ C := by
  rw [hE]
  constructor
  · rintro ⟨x', hx', y', hy', h, hC⟩
    obtain ⟨rfl, rfl⟩ := pair_eq_iff'.1 h
    exact ⟨hx', hy', hC⟩
  · rintro ⟨hx, hy, hC⟩
    exact ⟨x, hx, y, hy, rfl, hC⟩

/-- 定理 0.3.3 第 4 条前一半的论证（在模型中）：`E` 自反、对称，传递是因为见证 `x E y` 和 `y E z` 的两个元素有公共元素 `y`。 -/
private lemma partitionRel_isEquivRelOn {E F A : V} (hF : IsPartitionOf F A)
    (hE : IsPartitionRel E F A) : IsEquivRelOn E A := by
  refine ⟨fun p hp => ?_, fun x hx => ?_, fun x y hxy => ?_, fun x y z hxy hyz => ?_⟩
  · obtain ⟨x, hx, y, hy, rfl, -⟩ := (hE p).1 hp
    exact ⟨x, hx, y, hy, rfl⟩
  · obtain ⟨C, hC, hxC⟩ := hF.exists_mem hx
    exact hE.kpair_mem.2 ⟨hx, hx, C, hC, hxC, hxC⟩
  · obtain ⟨hx, hy, C, hC, hxC, hyC⟩ := hE.kpair_mem.1 hxy
    exact hE.kpair_mem.2 ⟨hy, hx, C, hC, hyC, hxC⟩
  · obtain ⟨hx, -, C, hC, hxC, hyC⟩ := hE.kpair_mem.1 hxy
    obtain ⟨-, hz, D, hD, hyD, hzD⟩ := hE.kpair_mem.1 hyz
    obtain rfl := hF.eq_of_mem hC hD hyC hyD
    exact hE.kpair_mem.2 ⟨hx, hz, C, hC, hxC, hzD⟩

/-- 定理 0.3.3 第 4 条的论证（在模型中）：对 `C ∈ F` 和 `x ∈ C`，`C` 就是 `E` 的等价类 `[x]`。 -/
private lemma partitionRel_eqvClass {E F A C x : V} (hF : IsPartitionOf F A)
    (hE : IsPartitionRel E F A) (hC : C ∈ F) (hxC : x ∈ C) : IsEqvClass C A E x := by
  intro y
  rw [hE.kpair_mem]
  have hCA := (hF.1 C hC).1
  constructor
  · intro hyC
    exact ⟨hCA y hyC, hCA x hxC, hCA y hyC, C, hC, hxC, hyC⟩
  · rintro ⟨-, -, -, D, hD, hxD, hyD⟩
    rw [hF.eq_of_mem hC hD hxC hxD]
    exact hyD

/-- 定理 0.3.3 第 4 条后一半的论证（在模型中）：每个等价类 `[x]` 等于 `F` 中含 `x` 的元素；`F` 的每个元素非空，是它的任一元素的等价类。 -/
private lemma partitionRel_isQuotientSet {E F A : V} (hF : IsPartitionOf F A)
    (hE : IsPartitionRel E F A) : IsQuotientSet F A E := by
  intro C
  constructor
  · intro hC
    obtain ⟨x, hxC⟩ := (hF.1 C hC).2
    exact ⟨x, (hF.1 C hC).1 x hxC, partitionRel_eqvClass hF hE hC hxC⟩
  · rintro ⟨x, hx, hc⟩
    obtain ⟨D, hD, hxD⟩ := hF.exists_mem hx
    rw [hc.eq (partitionRel_eqvClass hF hE hD hxD)]
    exact hD

/-! #### 定理 0.3.4 -/

/-- 定理 0.3.4 第 1 条的论证（在模型中）：两个最大元 `a`、`b` 满足 `a R b` 和 `b R a`，由反对称性相等。 -/
private lemma greatest_unique' {P R a b : V} (hR : IsPartialOrderOn R P)
    (ha : IsGreatestElem a P R) (hb : IsGreatestElem b P R) : a = b :=
  hR.2.2.1 a b (hb.2 a ha.1) (ha.2 b hb.1)

/-- 定理 0.3.4 第 2 条的论证（在模型中）：`a R x` 和 `x R a` 由反对称性给出 `x = a`；极大元 `m` 满足 `m R a`，由 `m` 的极大性 `a = m`。 -/
private lemma greatest_maximal' {P R a : V} (hR : IsPartialOrderOn R P)
    (ha : IsGreatestElem a P R) : IsMaximalElem a P R ∧ ∀ m, IsMaximalElem m P R → m = a :=
  ⟨⟨ha.1, fun x hx hax => hR.2.2.1 x a (ha.2 x hx) hax⟩,
    fun m hm => (hm.2 a ha.1 (ha.2 m hm.1)).symm⟩

/-- 定理 0.3.4 第 3 条的论证（在模型中）：`x R m` 或 `m R x`，后者由极大性给出 `x = m`，再由自反性 `x R m`。 -/
private lemma maximal_greatest' {P R m : V} (hR : IsLinearOrderOn R P)
    (hm : IsMaximalElem m P R) : IsGreatestElem m P R := by
  refine ⟨hm.1, fun x hx => ?_⟩
  rcases hR.2 x hx m hm.1 with h | h
  · exact h
  · rw [hm.2 x hx h]
    exact hR.1.2.1 m hm.1

/-- 定理 0.3.4 最后一句用到的反过来的关系 `{(y, x) : (x, y) ∈ R}`：由分离模式从 `P × P` 中分出，仍是 `P` 上的关系。 -/
private lemma reverse_exists {P R : V} (hR : ∀ p ∈ R, ∃ x ∈ P, ∃ y ∈ P, p = ⟨x, y⟩ₖ) :
    ∃ S : V, (∀ p ∈ S, ∃ x ∈ P, ∃ y ∈ P, p = ⟨x, y⟩ₖ) ∧ ∀ x y, ⟨x, y⟩ₖ ∈ S ↔ ⟨y, x⟩ₖ ∈ R := by
  obtain ⟨S, hS⟩ := separation_exists (P ×ˢ P)
    (fun p => ∃ x y, p = ⟨x, y⟩ₖ ∧ ⟨y, x⟩ₖ ∈ R) (by definability)
  refine ⟨S, fun p hp => mem_prod_iff.1 ((hS p).1 hp).1, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨-, x', y', he, h⟩ := (hS _).1 h
    obtain ⟨rfl, rfl⟩ := pair_eq_iff'.1 he
    exact h
  · obtain ⟨y', hy, x', hx, he⟩ := hR _ h
    obtain ⟨rfl, rfl⟩ := pair_eq_iff'.1 he
    exact (hS _).2 ⟨kpair_mem_iff.2 ⟨hx, hy⟩, x, y, rfl, h⟩

/-- 定理 0.3.4 最后一句用到的事实：偏序反过来仍是 `P` 上的偏序。 -/
private lemma IsPartialOrderOn.reverse {P R S : V} (hR : IsPartialOrderOn R P)
    (hSP : ∀ p ∈ S, ∃ x ∈ P, ∃ y ∈ P, p = ⟨x, y⟩ₖ) (hS : ∀ x y, ⟨x, y⟩ₖ ∈ S ↔ ⟨y, x⟩ₖ ∈ R) :
    IsPartialOrderOn S P := by
  refine ⟨hSP, fun x hx => (hS x x).2 (hR.2.1 x hx), fun x y hxy hyx => ?_,
    fun x y z hxy hyz => ?_⟩
  · exact hR.2.2.1 x y ((hS y x).1 hyx) ((hS x y).1 hxy)
  · exact (hS x z).2 (hR.2.2.2 z y x ((hS y z).1 hyz) ((hS x y).1 hxy))

/-- 定理 0.3.4 最后一句对第 1 条的论证（在模型中）：最小元是反过来的偏序的最大元，用第 1 条。 -/
private lemma least_unique' {P R a b : V} (hR : IsPartialOrderOn R P)
    (ha : IsLeastElem a P R) (hb : IsLeastElem b P R) : a = b := by
  obtain ⟨S, hSP, hS⟩ := reverse_exists hR.1
  exact greatest_unique' (hR.reverse hSP hS) ⟨ha.1, fun x hx => (hS x a).2 (ha.2 x hx)⟩
    ⟨hb.1, fun x hx => (hS x b).2 (hb.2 x hx)⟩

/-- 定理 0.3.4 最后一句对第 2 条的论证（在模型中）：最小元和极小元是反过来的偏序的最大元和极大元，用第 2 条。 -/
private lemma least_minimal' {P R a : V} (hR : IsPartialOrderOn R P)
    (ha : IsLeastElem a P R) : IsMinimalElem a P R ∧ ∀ m, IsMinimalElem m P R → m = a := by
  obtain ⟨S, hSP, hS⟩ := reverse_exists hR.1
  obtain ⟨hmax, huniq⟩ := greatest_maximal' (hR.reverse hSP hS)
    ⟨ha.1, fun x hx => (hS x a).2 (ha.2 x hx)⟩
  exact ⟨⟨hmax.1, fun x hx hxa => hmax.2 x hx ((hS a x).2 hxa)⟩,
    fun m hm => huniq m ⟨hm.1, fun x hx hmx => hm.2 x hx ((hS m x).1 hmx)⟩⟩

/-- 定理 0.3.4 最后一句对第 3 条的论证（在模型中）：线序反过来仍是线序，它的极大元是原来的极小元，用第 3 条。 -/
private lemma minimal_least' {P R m : V} (hR : IsLinearOrderOn R P)
    (hm : IsMinimalElem m P R) : IsLeastElem m P R := by
  obtain ⟨S, hSP, hS⟩ := reverse_exists hR.1.1
  have hSl : IsLinearOrderOn S P := ⟨hR.1.reverse hSP hS, fun x hx y hy =>
    (hR.2 y hy x hx).imp (hS x y).2 (hS y x).2⟩
  have hg := maximal_greatest' hSl ⟨hm.1, fun x hx hmx => hm.2 x hx ((hS m x).1 hmx)⟩
  exact ⟨hg.1, fun x hx => (hS x m).1 (hg.2 x hx)⟩

end model

/-! ### 定理 0.3.1 -/

/-- 定理 0.3.1：`𝗭𝗙` 证明对每个 `a`、`b`、`c`、`d`，有序对 `p = (a, b)` 和 `q = (c, d)` 存在，并且 `p = q` 当且仅当 `a = c` 并且 `b = d`。 -/
theorem pair_eq_iff :
    𝗭𝗙 ⊢ (“∀ a b c d, ∃ p q, !kpair.dfn p a b ∧ !kpair.dfn q c d ∧ (p = q ↔ a = c ∧ b = d)” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl, -kpair_iff]
  exact fun _ _ _ _ => pair_eq_iff'

/-! ### 定理 0.3.2 -/

/-- 定理 0.3.2：`𝗭𝗙` 证明对每个 `A`、`B` 恰有一个集合，它的元素恰好是满足 `a ∈ A`、`b ∈ B` 的有序对 `(a, b)`。 -/
theorem exists_unique_prod :
    𝗭𝗙 ⊢ (“∀ A B, ∃! P, ∀ z, z ∈ P ↔ ∃ a ∈ A, ∃ b ∈ B, !kpair.dfn z a b” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  -- Foundation 的 `A ×ˢ B` 就是用分离模式和正文的公式从 `℘ ℘ (A ∪ B)` 中分出的集合。
  exact fun A B => existsUnique_of_mem_iff fun _ => mem_prod_iff (X := A) (Y := B)

/-! ### 定理 0.3.3 -/

/-- 定理 0.3.3 第 1 条：`𝗭𝗙` 证明对 `A` 上的等价关系 `R` 和 `x ∈ A`，等价类 `[x]` 存在并且含有 `x`。 -/
theorem mem_eqvClass_self :
    𝗭𝗙 ⊢ (“∀ A R, !IsEquivRelOn.dfn R A → ∀ x ∈ A, ∃ c, !IsEqvClass.dfn c A R x ∧ x ∈ c” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro A R hR x hx
  obtain ⟨c, hc⟩ := eqvClass_exists A R x
  exact ⟨c, hc, mem_eqvClass_self' hR hx hc⟩

/-- 定理 0.3.3 第 2 条：`𝗭𝗙` 证明对 `A` 上的等价关系 `R` 和 `x, y ∈ A`，等价类 `[x]`、`[y]` 存在，并且 `[x] = [y]` 当且仅当 `x R y`。 -/
theorem eqvClass_eq_iff :
    𝗭𝗙 ⊢ (“∀ A R, !IsEquivRelOn.dfn R A → ∀ x ∈ A, ∀ y ∈ A, ∃ c d, !IsEqvClass.dfn c A R x ∧
      !IsEqvClass.dfn d A R y ∧ (c = d ↔ ∃ p, !kpair.dfn p x y ∧ p ∈ R)” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro A R hR x hx y hy
  obtain ⟨c, hc⟩ := eqvClass_exists A R x
  obtain ⟨d, hd⟩ := eqvClass_exists A R y
  exact ⟨c, hc, d, hd, eqvClass_eq_iff' hR hy hc hd⟩

/-- 定理 0.3.3 第 3 条前一句：`𝗭𝗙` 证明对 `A` 上的等价关系 `R` 和 `x, y ∈ A`，等价类 `[x]`、`[y]` 存在，并且相等或者没有公共元素。 -/
theorem eqvClass_eq_or_disjoint :
    𝗭𝗙 ⊢ (“∀ A R, !IsEquivRelOn.dfn R A → ∀ x ∈ A, ∀ y ∈ A, ∃ c d, !IsEqvClass.dfn c A R x ∧
      !IsEqvClass.dfn d A R y ∧ (c = d ∨ ¬∃ z, z ∈ c ∧ z ∈ d)” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro A R hR x hx y hy
  obtain ⟨c, hc⟩ := eqvClass_exists A R x
  obtain ⟨d, hd⟩ := eqvClass_exists A R y
  exact ⟨c, hc, d, hd, (eqvClass_eq_or_disjoint' hR hy hc hd).imp_right
    fun h z => not_and_or.1 fun hz => h ⟨z, hz⟩⟩

/-- 定理 0.3.3 第 3 条后一句：`𝗭𝗙` 证明对 `A` 上的等价关系 `R`，商集 `A/R` 存在，并且是 `A` 的划分。 -/
theorem quotientSet_isPartition :
    𝗭𝗙 ⊢ (“∀ A R, !IsEquivRelOn.dfn R A → ∃ Q, !IsQuotientSet.dfn Q A R ∧ !IsPartitionOf.dfn Q A” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro A R hR
  obtain ⟨Q, hQ⟩ := quotientSet_exists A R
  exact ⟨Q, hQ, quotientSet_isPartition' hR hQ⟩

/-- 定理 0.3.3 第 4 条：`𝗭𝗙` 证明对 `A` 的划分 `F`，第 4 条的关系 `E` 存在，它是 `A` 上的等价关系，并且 `F` 是商集 `A/E`。 -/
theorem partition_isQuotientSet :
    𝗭𝗙 ⊢ (“∀ A F, !IsPartitionOf.dfn F A → ∃ E, !IsPartitionRel.dfn E F A ∧
      !IsEquivRelOn.dfn E A ∧ !IsQuotientSet.dfn F A E” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro A F hF
  obtain ⟨E, hE⟩ := partitionRel_exists F A
  exact ⟨E, hE, partitionRel_isEquivRelOn hF hE, partitionRel_isQuotientSet hF hE⟩

/-! ### 定理 0.3.4 -/

/-- 定理 0.3.4 第 1 条：`𝗭𝗙` 证明 `P` 上的偏序 `R` 至多有一个最大元。 -/
theorem greatest_unique :
    𝗭𝗙 ⊢ (“∀ P R, !IsPartialOrderOn.dfn R P → ∀ a b, !IsGreatestElem.dfn a P R →
      !IsGreatestElem.dfn b P R → a = b” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  exact fun _ _ hR _ _ ha hb => greatest_unique' hR ha hb

/-- 定理 0.3.4 第 2 条：`𝗭𝗙` 证明 `P` 上的偏序 `R` 的最大元 `a` 是极大元，并且每个极大元都等于 `a`。 -/
theorem greatest_maximal :
    𝗭𝗙 ⊢ (“∀ P R, !IsPartialOrderOn.dfn R P → ∀ a, !IsGreatestElem.dfn a P R →
      !IsMaximalElem.dfn a P R ∧ ∀ m, !IsMaximalElem.dfn m P R → m = a” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  exact fun _ _ hR _ ha => greatest_maximal' hR ha

/-- 定理 0.3.4 第 3 条：`𝗭𝗙` 证明 `P` 上的线序 `R` 的每个极大元都是最大元。 -/
theorem maximal_greatest :
    𝗭𝗙 ⊢ (“∀ P R, !IsLinearOrderOn.dfn R P → ∀ m, !IsMaximalElem.dfn m P R →
      !IsGreatestElem.dfn m P R” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  exact fun _ _ hR _ hm => maximal_greatest' hR hm

/-- 定理 0.3.4 最后一句对第 1 条：`𝗭𝗙` 证明 `P` 上的偏序 `R` 至多有一个最小元。 -/
theorem least_unique :
    𝗭𝗙 ⊢ (“∀ P R, !IsPartialOrderOn.dfn R P → ∀ a b, !IsLeastElem.dfn a P R →
      !IsLeastElem.dfn b P R → a = b” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  exact fun _ _ hR _ _ ha hb => least_unique' hR ha hb

/-- 定理 0.3.4 最后一句对第 2 条：`𝗭𝗙` 证明 `P` 上的偏序 `R` 的最小元 `a` 是极小元，并且每个极小元都等于 `a`。 -/
theorem least_minimal :
    𝗭𝗙 ⊢ (“∀ P R, !IsPartialOrderOn.dfn R P → ∀ a, !IsLeastElem.dfn a P R →
      !IsMinimalElem.dfn a P R ∧ ∀ m, !IsMinimalElem.dfn m P R → m = a” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  exact fun _ _ hR _ ha => least_minimal' hR ha

/-- 定理 0.3.4 最后一句对第 3 条：`𝗭𝗙` 证明 `P` 上的线序 `R` 的每个极小元都是最小元。 -/
theorem minimal_least :
    𝗭𝗙 ⊢ (“∀ P R, !IsLinearOrderOn.dfn R P → ∀ m, !IsMinimalElem.dfn m P R →
      !IsLeastElem.dfn m P R” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  exact fun _ _ hR _ hm => minimal_least' hR hm

end AC.Sec03
