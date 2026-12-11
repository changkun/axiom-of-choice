import Foundation.FirstOrder.SetTheory.ZF.ZF
import Foundation.FirstOrder.SetTheory.NaturalNumberRec
import AC.Sec03

/-!
# 第 0.4 节 数系的构造

本节的六个定理都是 ZF 的定理。与第 0.2 节一样，陈述建立在数理逻辑库 Foundation 上：每个定理写成
`𝗭𝗙 ⊢ σ`，`σ` 是集合论语言 `ℒₛₑₜ` 中的句子，说的就是正文的陈述。证明先在 `𝗭𝗙` 的任意一个模型
`V` 中按正文的论证验证 `σ` 成立，再由 Foundation 的完备性定理 `SetTheory.complete` 得到可证。

句子中的 `ℕ` 写成"每个是最小归纳集的 `N`"，即 `N` 是归纳集，并且是每个归纳集的子集；由定理 0.4.1，
这样的集合恰有一个。"归纳集"是 Foundation 的公式 `IsInductive.dfn`：每个没有元素的集合属于它，
它的每个元素的每个后继也属于它。同样，`0` 写成"每个没有元素的 `e`"（`isEmpty`），`S(n)` 写成
"每个元素恰好是 `n` 和 `n` 的元素的 `n'`"（`succ.dfn`）。有序对是 Foundation 的 Kuratowski 有序对
`kpair.dfn`，即定义 0.3.1 的有序对。线序、最大元和最小元用 `AC.Sec03` 中按第 0.3 节写出的定义
`IsLinearOrderOn`、`IsGreatestElem`、`IsLeastElem`。本节新用到的概念（最小归纳集、`ℕ` 上的 `≤`、
良序、从 `X` 到 `Y` 的函数、分割）各写两遍：模型中的谓词和 `ℒₛₑₜ` 的公式，实例 `… via …`
在 `𝗭𝗙` 的每个模型中证明公式定义这个谓词。

定理 0.4.6 对任意一个集合 `Q` 上的线序 `R` 的分割陈述和证明，代替有理数和它的顺序：Foundation
没有在 ZF 中构造有理数，正文的证明只用到有理数的顺序是线序。

Foundation 建立在 Mathlib 上。Lean 这一层的论证（例如 Foundation 对完备性定理的证明）用到 Lean
内置的选择公理 `Classical.choice`，所以每个声明的公理报告都含它，这里 Lean 没有检查选择公理的使用；
`𝗭𝗙` 的公理中没有选择公理，陈述本身说的是 ZF 中的可证性。
-/

namespace AC.Sec04

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open AC.Sec03

/-! ### 概念：模型中的谓词和 `ℒₛₑₜ` 的公式 -/

section notions

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- 定理 0.4.1：`N` 是最小的归纳集，即 `N` 是归纳集，并且是每个归纳集的子集。 -/
def IsLeastInductive (N : V) : Prop := IsInductive N ∧ ∀ I, IsInductive I → N ⊆ I

/-- 定理 0.4.1：`IsLeastInductive` 写成 `ℒₛₑₜ` 的公式。 -/
def IsLeastInductive.dfn : SetTheorySemisentence 1 :=
  “N. !IsInductive.dfn N ∧ ∀ I, !IsInductive.dfn I → N ⊆ I”

/-- 定理 0.4.1：在 `𝗭𝗙` 的每个模型中，公式 `IsLeastInductive.dfn` 定义谓词 `IsLeastInductive`。 -/
instance IsLeastInductive.defined :
    ℒₛₑₜ-predicate[V] IsLeastInductive via IsLeastInductive.dfn :=
  ⟨fun v => by simp [IsLeastInductive, IsLeastInductive.dfn]⟩

/-- 定理 0.4.4：`R` 是 `N` 上的 `≤`，它的元素恰好是满足 `m ∈ n` 或 `m = n` 的有序对 `(m, n)`，其中 `m, n ∈ N`。 -/
def IsNatLeRel (R N : V) : Prop :=
  ∀ p, p ∈ R ↔ ∃ m ∈ N, ∃ n ∈ N, p = ⟨m, n⟩ₖ ∧ (m ∈ n ∨ m = n)

/-- 定理 0.4.4：`IsNatLeRel` 写成 `ℒₛₑₜ` 的公式。 -/
def IsNatLeRel.dfn : SetTheorySemisentence 2 :=
  “R N. ∀ p, p ∈ R ↔ ∃ m ∈ N, ∃ n ∈ N, !kpair.dfn p m n ∧ (m ∈ n ∨ m = n)”

/-- 定理 0.4.4：在 `𝗭𝗙` 的每个模型中，公式 `IsNatLeRel.dfn` 定义关系 `IsNatLeRel`。 -/
instance IsNatLeRel.defined : ℒₛₑₜ-relation[V] IsNatLeRel via IsNatLeRel.dfn :=
  ⟨fun v => by simp [IsNatLeRel, IsNatLeRel.dfn]⟩

/-- 定理 0.4.4：`R` 是 `P` 上的良序（第 0.3 节），即 `P` 上的线序，并且 `P` 的每个非空子集都有最小元。 -/
def IsWellOrderOn (R P : V) : Prop :=
  IsLinearOrderOn R P ∧ ∀ S, S ⊆ P → (∃ z, z ∈ S) → ∃ a, IsLeastElem a S R

/-- 定理 0.4.4：`IsWellOrderOn` 写成 `ℒₛₑₜ` 的公式。 -/
def IsWellOrderOn.dfn : SetTheorySemisentence 2 :=
  “R P. !IsLinearOrderOn.dfn R P ∧ ∀ S, S ⊆ P → (∃ z, z ∈ S) → ∃ a, !IsLeastElem.dfn a S R”

/-- 定理 0.4.4：在 `𝗭𝗙` 的每个模型中，公式 `IsWellOrderOn.dfn` 定义关系 `IsWellOrderOn`。 -/
instance IsWellOrderOn.defined : ℒₛₑₜ-relation[V] IsWellOrderOn via IsWellOrderOn.dfn :=
  ⟨fun v => by simp [IsWellOrderOn, IsWellOrderOn.dfn]⟩

/-- 定理 0.4.5：`f` 是从 `X` 到 `Y` 的函数（第 0.3 节）：`f` 的元素都是有序对 `(x, y)`，`x ∈ X`，`y ∈ Y`，并且每个 `x ∈ X` 恰好对应一个 `y` 使 `(x, y) ∈ f`。 -/
def IsFunctionFromTo (f X Y : V) : Prop :=
  (∀ p ∈ f, ∃ x ∈ X, ∃ y ∈ Y, p = ⟨x, y⟩ₖ) ∧ ∀ x ∈ X, ∃! y, ⟨x, y⟩ₖ ∈ f

/-- 定理 0.4.5：`IsFunctionFromTo` 写成 `ℒₛₑₜ` 的公式。 -/
def IsFunctionFromTo.dfn : SetTheorySemisentence 3 :=
  “f X Y. (∀ p ∈ f, ∃ x ∈ X, ∃ y ∈ Y, !kpair.dfn p x y) ∧
    ∀ x ∈ X, ∃! y, ∃ p, !kpair.dfn p x y ∧ p ∈ f”

/-- 定理 0.4.5：在 `𝗭𝗙` 的每个模型中，公式 `IsFunctionFromTo.dfn` 定义关系 `IsFunctionFromTo`。 -/
instance IsFunctionFromTo.defined :
    ℒₛₑₜ-relation₃[V] IsFunctionFromTo via IsFunctionFromTo.dfn :=
  ⟨fun v => by simp [IsFunctionFromTo, IsFunctionFromTo.dfn]⟩

/-- 定义 0.4.3（有理数换成线序 `(Q, R)`）：`x` 是分割，即 `Q` 的非空子集，不等于 `Q`，含有比它的某个元素小的 `Q` 的每个元素（`p < q` 指 `(p, q) ∈ R` 并且 `p ≠ q`），没有最大元。 -/
def IsCut (x Q R : V) : Prop :=
  x ⊆ Q ∧ (∃ z, z ∈ x) ∧ x ≠ Q ∧ (∀ q ∈ x, ∀ p ∈ Q, ⟨p, q⟩ₖ ∈ R → p ≠ q → p ∈ x) ∧
    ¬∃ a, IsGreatestElem a x R

/-- 定义 0.4.3：`IsCut` 写成 `ℒₛₑₜ` 的公式。 -/
def IsCut.dfn : SetTheorySemisentence 3 :=
  “x Q R. (∀ z ∈ x, z ∈ Q) ∧ (∃ z, z ∈ x) ∧ x ≠ Q ∧
    (∀ q ∈ x, ∀ p ∈ Q, (∃ t, !kpair.dfn t p q ∧ t ∈ R) → p ≠ q → p ∈ x) ∧
    ¬∃ a, !IsGreatestElem.dfn a x R”

/-- 定义 0.4.3：在 `𝗭𝗙` 的每个模型中，公式 `IsCut.dfn` 定义关系 `IsCut`。 -/
instance IsCut.defined : ℒₛₑₜ-relation₃[V] IsCut via IsCut.dfn :=
  ⟨fun v => by simp [IsCut, IsCut.dfn, subset_def]⟩

end notions

/-! ### 定理 0.4.5 用到的 Foundation 的自然数递归 -/

/-- 定理 0.4.5 的证明用到：起始值为 `a`、每一步取 `g` 在前一个值 `z` 处的值 `g ‘ z` 的递归，写成公式，参数是 `a` 和 `g`。 -/
def recBlueprint : NaturalNumberRec.Blueprint 2 where
  zero := “z a g. z = a”
  succ := “u z i a g. !value.dfn u g z”

/-- 定理 0.4.5 的证明用到：参数为 `![a, g]` 时，`recBlueprint` 在模型中给出的起始值 `a` 和每一步的函数 `z ↦ g ‘ z`。 -/
noncomputable def recConstruction {V : Type*} [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : NaturalNumberRec.Construction V recBlueprint where
  zero v := v 0
  succ v _ z := value (v 1) z
  zero_defined := ⟨fun v => by simp [recBlueprint]⟩
  succ_defined := ⟨fun v => by simp [recBlueprint]⟩

/-! ### 在 `𝗭𝗙` 的模型中的论证 -/

section model

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- 定理 0.4.1 的唯一性：最小的归纳集就是 Foundation 的 `ω`，两者互为子集。 -/
private lemma IsLeastInductive.eq_ω {N : V} (hN : IsLeastInductive N) : N = ω :=
  subset_antisymm (hN.2 _ ω_isInductive) hN.1.ω_subset

/-- 定理 0.4.1 的存在性：Foundation 的 `ω` 是归纳集，并且是每个归纳集的子集。 -/
private lemma isLeastInductive_ω : IsLeastInductive (ω : V) :=
  ⟨ω_isInductive, fun _ hI => hI.ω_subset⟩

/-- 定理 0.4.1：在 `𝗭𝗙` 的模型中，`N` 是最小的归纳集当且仅当 `N` 是 Foundation 的 `ω`。 -/
lemma isLeastInductive_iff (N : V) : IsLeastInductive N ↔ N = ω :=
  ⟨IsLeastInductive.eq_ω, by rintro rfl; exact isLeastInductive_ω⟩

/-! #### 定理 0.4.2 -/

/-- 定理 0.4.2 第 1 条在模型中的论证：`A` 是归纳集，所以 `N ⊆ A`。 -/
private lemma eq_of_inductive_subset' {N A : V} (hN : IsLeastInductive N) (hAN : A ⊆ N)
    (h0 : ∅ ∈ A) (hs : ∀ n ∈ A, succ n ∈ A) : A = N :=
  subset_antisymm hAN (hN.2 A ⟨h0, hs⟩)

/-- 定理 0.4.2 第 2 条在模型中的论证：对可定义的 `P`，分离模式给出 `{n ∈ N : P n}`，对它用第 1 条。 -/
private lemma induction' {N : V} (hN : IsLeastInductive N) (P : V → Prop)
    (hP : ℒₛₑₜ-predicate P) (h0 : P ∅) (hs : ∀ n ∈ N, P n → P (succ n)) : ∀ n ∈ N, P n := by
  obtain ⟨A, hA⟩ := separation_exists N P hP
  have hAN : A = N := eq_of_inductive_subset' hN (fun z hz => ((hA z).1 hz).1)
    ((hA ∅).2 ⟨hN.1.zero, h0⟩)
    (fun n hn => (hA _).2 ⟨hN.1.succ ((hA n).1 hn).1, hs n ((hA n).1 hn).1 ((hA n).1 hn).2⟩)
  intro n hn
  exact ((hA n).1 (hAN ▸ hn)).2

/-! #### 定理 0.4.3 -/

/-- 定理 0.4.3 第 1 条在模型中：引用 Foundation 的 `IsTransitive.ω` 和 `IsTransitive.nat`，两者都对 `n` 归纳证明。 -/
private lemma mem_nat_sub' {n x : V} (hn : n ∈ (ω : V)) (hx : x ∈ n) : x ∈ (ω : V) ∧ x ⊆ n :=
  ⟨IsTransitive.ω.transitive n hn x hx, (IsTransitive.nat hn).transitive x hx⟩

/-- 定理 0.4.3 第 2 条在模型中：由第 1 条，`n ∈ k` 推出 `n ⊆ k`。 -/
private lemma nat_mem_trans' {m n k : V} (hk : k ∈ (ω : V)) (hmn : m ∈ n) (hnk : n ∈ k) :
    m ∈ k :=
  (mem_nat_sub' hk hnk).2 m hmn

/-- 定理 0.4.3 第 3 条的"至少一个"在模型中：自然数是序数（`IsOrdinal.nat`），任意两个序数满足 Foundation 的 `IsOrdinal.mem_trichotomy`。 -/
private lemma nat_trichotomy' {m n : V} (hm : m ∈ (ω : V)) (hn : n ∈ (ω : V)) :
    m ∈ n ∨ m = n ∨ n ∈ m :=
  have := IsOrdinal.nat hm
  have := IsOrdinal.nat hn
  IsOrdinal.mem_trichotomy m n

/-- 定理 0.4.3 第 4 条在模型中：`j ∈ S(n)` 给出 `j = n` 或 `j ∈ n`，与 `n ∈ j` 一起分别得到 `n ∈ n` 和互相属于，都由正则公理排除。 -/
private lemma not_mem_between' {n j : V} (hnj : n ∈ j) (hj : j ∈ succ n) : False := by
  rcases mem_succ_iff.1 hj with rfl | hjn
  · exact mem_irrefl _ hnj
  · exact mem_asymm hnj hjn

/-! #### 定理 0.4.4 -/

/-- 定理 0.4.4 的证明用到：`ω` 上的 `≤` 存在，由分离模式从 `ω × ω` 中分出。 -/
private lemma natLeRel_exists : ∃ R : V, IsNatLeRel R ω := by
  obtain ⟨R, hR⟩ := separation_exists ((ω : V) ×ˢ ω)
    (fun p => ∃ m n, p = ⟨m, n⟩ₖ ∧ (m ∈ n ∨ m = n)) (by definability)
  refine ⟨R, fun p => (hR p).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hp, m, n, rfl, h⟩
    obtain ⟨hm, hn⟩ := kpair_mem_iff.1 hp
    exact ⟨m, hm, n, hn, rfl, h⟩
  · rintro ⟨m, hm, n, hn, rfl, h⟩
    exact ⟨kpair_mem_iff.2 ⟨hm, hn⟩, m, n, rfl, h⟩

/-- 定理 0.4.4 的证明用到：`(m, n)` 属于 `ω` 上的 `≤` 当且仅当 `m, n ∈ ω`，并且 `m ∈ n` 或 `m = n`。 -/
private lemma IsNatLeRel.kpair_mem {R m n : V} (hR : IsNatLeRel R ω) :
    ⟨m, n⟩ₖ ∈ R ↔ m ∈ (ω : V) ∧ n ∈ (ω : V) ∧ (m ∈ n ∨ m = n) := by
  rw [hR]
  constructor
  · rintro ⟨m', hm, n', hn, h, hmn⟩
    obtain ⟨rfl, rfl⟩ := kpair_iff.1 h
    exact ⟨hm, hn, hmn⟩
  · rintro ⟨hm, hn, hmn⟩
    exact ⟨m, hm, n, hn, rfl, hmn⟩

/-- 定理 0.4.4 在模型中：由定理 0.4.3 第 2、3 条，反对称性用定理 0.2.3（`mem_irrefl`），`≤` 是线序；对非空的 `S ⊆ ω`，正则公理给出与 `S` 没有公共元素的 `m ∈ S`，由第 3 条，`m ≤ n` 对每个 `n ∈ S` 成立。 -/
private lemma natLeRel_wellOrder' {R : V} (hR : IsNatLeRel R ω) : IsWellOrderOn R ω := by
  refine ⟨⟨⟨fun p hp => ?_, fun x hx => ?_, fun x y hxy hyx => ?_, fun x y z hxy hyz => ?_⟩,
    fun x hx y hy => ?_⟩, fun S hS hne => ?_⟩
  · obtain ⟨m, hm, n, hn, rfl, -⟩ := (hR p).1 hp
    exact ⟨m, hm, n, hn, rfl⟩
  · exact hR.kpair_mem.2 ⟨hx, hx, Or.inr rfl⟩
  · obtain ⟨hx, -, h₁⟩ := hR.kpair_mem.1 hxy
    obtain ⟨-, -, h₂⟩ := hR.kpair_mem.1 hyx
    rcases h₁ with h₁ | h₁
    · rcases h₂ with h₂ | h₂
      · exact (mem_irrefl _ (nat_mem_trans' hx h₁ h₂)).elim
      · exact h₂.symm
    · exact h₁
  · obtain ⟨hx, -, h₁⟩ := hR.kpair_mem.1 hxy
    obtain ⟨-, hz, h₂⟩ := hR.kpair_mem.1 hyz
    refine hR.kpair_mem.2 ⟨hx, hz, ?_⟩
    rcases h₁ with h₁ | rfl
    · rcases h₂ with h₂ | rfl
      · exact Or.inl (nat_mem_trans' hz h₁ h₂)
      · exact Or.inl h₁
    · exact h₂
  · rcases nat_trichotomy' hx hy with h | h | h
    · exact Or.inl (hR.kpair_mem.2 ⟨hx, hy, Or.inl h⟩)
    · exact Or.inl (hR.kpair_mem.2 ⟨hx, hy, Or.inr h⟩)
    · exact Or.inr (hR.kpair_mem.2 ⟨hy, hx, Or.inl h⟩)
  · have : IsNonempty S := ⟨hne⟩
    obtain ⟨m, hmS, hm⟩ := foundation S
    refine ⟨m, hmS, fun n hnS => hR.kpair_mem.2 ⟨hS m hmS, hS n hnS, ?_⟩⟩
    rcases nat_trichotomy' (hS m hmS) (hS n hnS) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hm n hnS h).elim

/-! #### 定理 0.4.5 -/

/-- 定理 0.4.5 的证明用到：从 `X` 到 `Y` 的函数的有序对 `(x, y)` 满足 `x ∈ X` 和 `y ∈ Y`。 -/
private lemma IsFunctionFromTo.mem {f X Y x y : V} (hf : IsFunctionFromTo f X Y)
    (h : ⟨x, y⟩ₖ ∈ f) : x ∈ X ∧ y ∈ Y := by
  obtain ⟨x', hx, y', hy, he⟩ := hf.1 _ h
  obtain ⟨rfl, rfl⟩ := kpair_iff.1 he
  exact ⟨hx, hy⟩

/-- 定理 0.4.5 的证明用到：从 `X` 到 `Y` 的函数在每一点只有一个值。 -/
private lemma IsFunctionFromTo.unique {f X Y x y y' : V} (hf : IsFunctionFromTo f X Y)
    (h : ⟨x, y⟩ₖ ∈ f) (h' : ⟨x, y'⟩ₖ ∈ f) : y = y' :=
  (hf.2 x (hf.mem h).1).unique h h'

/-- 定理 0.4.5 的唯一性用到：在 `X` 的每一点取值相同的两个从 `X` 到 `Y` 的函数，由外延公理相等。 -/
private lemma IsFunctionFromTo.eq_of_agree {f f' X Y : V} (hf : IsFunctionFromTo f X Y)
    (hf' : IsFunctionFromTo f' X Y) (h : ∀ x ∈ X, ∃ y, ⟨x, y⟩ₖ ∈ f ∧ ⟨x, y⟩ₖ ∈ f') : f = f' := by
  refine mem_ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨x, hx, y, -, rfl⟩ := hf.1 p hp
    obtain ⟨y', hy', hy''⟩ := h x hx
    rwa [hf.unique hp hy']
  · obtain ⟨x, hx, y, -, rfl⟩ := hf'.1 p hp
    obtain ⟨y', hy', hy''⟩ := h x hx
    rwa [hf'.unique hp hy'']

/-- 定理 0.4.5 的证明用到：只有一个 `y` 使 `(x, y) ∈ g` 时，Foundation 的值 `g ‘ x` 就是这个 `y`。 -/
private lemma value_eq_of_mem {g x y : V} (hg : ∀ y', ⟨x, y'⟩ₖ ∈ g → y' = y)
    (h : ⟨x, y⟩ₖ ∈ g) : g ‘ x = y := by
  refine mem_ext fun z => ?_
  simp only [value, mem_sep_iff, mem_sUnion_iff, mem_range_iff]
  constructor
  · rintro ⟨-, y', hz, hy'⟩
    rwa [hg y' hy'] at hz
  · intro hz
    exact ⟨⟨y, ⟨x, h⟩, hz⟩, y, hz, h⟩

/-- 定理 0.4.5 的近似，即 Foundation 的 `CSeq`：`Approx a g n s` 说 `s` 是定义域为 `S(n)` 的函数，`s(0) = a`，并且对每个 `i ∈ n` 有 `s(S(i)) = g ‘ s(i)`；它不要求值属于 `A`。 -/
private abbrev Approx (a g : V) : V → V → Prop := (recConstruction (V := V)).CSeq ![a, g]

/-- 定理 0.4.5 的证明用到：近似的值都属于 `A`，对自变量归纳。 -/
private lemma approx_value_mem {A a g : V} (ha : a ∈ A) (hg : IsFunctionFromTo g A A) :
    ∀ i ∈ (ω : V), ∀ n s z, Approx a g n s → ⟨i, z⟩ₖ ∈ s → z ∈ A := by
  refine naturalNumber_induction (fun i => ∀ n s z, Approx a g n s → ⟨i, z⟩ₖ ∈ s → z ∈ A)
    (by definability) ?_ ?_
  · intro n s z hs hz
    rw [IsFunction.unique (hf := hs.isFunction) hz hs.zero]
    exact ha
  · intro i _ ih n s z hs hz
    have hin : i ∈ n := by
      have h₁ : succ i ∈ succ n := hs.domain_eq ▸ mem_domain_of_kpair_mem hz
      rcases mem_succ_iff.1 h₁ with h₁ | h₁
      · exact h₁ ▸ mem_succ_self i
      · exact (IsTransitive.nat hs.nat).transitive _ h₁ _ (mem_succ_self i)
    obtain ⟨z', hz'⟩ := hs.exists_value (mem_succ_iff.2 (Or.inr hin))
    have hz'A : z' ∈ A := ih n s z' hs hz'
    rw [IsFunction.unique (hf := hs.isFunction) hz (hs.succ i hin z' hz')]
    obtain ⟨w, hw, -⟩ := hg.2 z' hz'A
    show g ‘ z' ∈ A
    rw [value_eq_of_mem (fun w' hw' => hg.unique hw' hw) hw]
    exact (hg.mem hw).2

/-- 定理 0.4.5 的第三步：由分离模式，从 `ω × A` 中分出属于某个近似的有序对 `(n, y)` 组成的集合 `f`。 -/
private lemma recGraph_exists (A a g : V) : ∃ f : V, ∀ p, p ∈ f ↔
    p ∈ (ω : V) ×ˢ A ∧ ∃ n y, p = ⟨n, y⟩ₖ ∧ ∃ m s, Approx a g m s ∧ ⟨n, y⟩ₖ ∈ s :=
  separation_exists ((ω : V) ×ˢ A)
    (fun p => ∃ n y, p = ⟨n, y⟩ₖ ∧ ∃ m s, Approx a g m s ∧ ⟨n, y⟩ₖ ∈ s) (by definability)

/-- 定理 0.4.5 存在性的三步在模型中：每个 `n` 有长度 `S(n)` 的近似（`CSeq.exists`），两个近似取值相同（`CSeq.value_unique`），添上 `(S(n), g(f(n)))` 得到长度 `S(S(n))` 的近似（`CSeq.successor`）；第三步的 `f` 是从 `ω` 到 `A` 的函数，`f(0) = a`，`f(S(n)) = g(f(n))`。 -/
private lemma recGraph_spec {A a g f : V} (ha : a ∈ A) (hg : IsFunctionFromTo g A A)
    (hf : ∀ p, p ∈ f ↔
      p ∈ (ω : V) ×ˢ A ∧ ∃ n y, p = ⟨n, y⟩ₖ ∧ ∃ m s, Approx a g m s ∧ ⟨n, y⟩ₖ ∈ s) :
    IsFunctionFromTo f ω A ∧ ⟨∅, a⟩ₖ ∈ f ∧
      ∀ n ∈ (ω : V), ∀ y z, ⟨n, y⟩ₖ ∈ f → ⟨y, z⟩ₖ ∈ g → ⟨succ n, z⟩ₖ ∈ f := by
  have hA := approx_value_mem ha hg
  have hf_mem : ∀ n y, ⟨n, y⟩ₖ ∈ f ↔
      n ∈ (ω : V) ∧ y ∈ A ∧ ∃ m s, Approx a g m s ∧ ⟨n, y⟩ₖ ∈ s := by
    intro n y
    rw [hf, kpair_mem_iff]
    constructor
    · rintro ⟨⟨hn, hy⟩, n', y', he, h⟩
      obtain ⟨rfl, rfl⟩ := kpair_iff.1 he
      exact ⟨hn, hy, h⟩
    · rintro ⟨hn, hy, h⟩
      exact ⟨⟨hn, hy⟩, n, y, rfl, h⟩
  have hval : ∀ n ∈ (ω : V), ∃ s y, Approx a g n s ∧ ⟨n, y⟩ₖ ∈ s := by
    intro n hn
    obtain ⟨s, hs⟩ := NaturalNumberRec.Construction.CSeq.exists recConstruction ![a, g] n hn
    obtain ⟨y, hy⟩ := hs.exists_value (mem_succ_self n)
    exact ⟨s, y, hs, hy⟩
  refine ⟨⟨fun p hp => mem_prod_iff.1 ((hf p).1 hp).1, fun n hn => ?_⟩, ?_, ?_⟩
  · obtain ⟨s, y, hs, hy⟩ := hval n hn
    refine ⟨y, (hf_mem n y).2 ⟨hn, hA n hn n s y hs hy, n, s, hs, hy⟩, fun y' hy' => ?_⟩
    obtain ⟨-, -, m, t, ht, hy''⟩ := (hf_mem n y').1 hy'
    exact ht.value_unique hs hn hy'' hy
  · exact (hf_mem ∅ a).2 ⟨empty_mem_ω, ha, 0, _,
      NaturalNumberRec.Construction.CSeq.initial ![a, g], mem_singleton_iff.2 rfl⟩
  · intro n hn y z hy hz
    obtain ⟨-, -, m, t, ht, hyt⟩ := (hf_mem n y).1 hy
    obtain ⟨s, y', hs, hy'⟩ := hval n hn
    obtain rfl : y' = y := hs.value_unique ht hn hy' hyt
    have hgz : g ‘ y' = z := value_eq_of_mem (fun z' hz' => hg.unique hz' hz) hz
    refine (hf_mem _ _).2 ⟨ω_succ_closed hn, (hg.mem hz).2, succ n, _, hs.successor hy', ?_⟩
    rw [← hgz]
    exact mem_insert.2 (Or.inl rfl)

/-- 定理 0.4.5 的唯一性在模型中，与正文相同：两个这样的从 `ω` 到 `A` 的函数，对 `n` 归纳，在每个 `n` 处取值相同，所以相等。 -/
private lemma rec_unique {A a g f f' : V} (hg : IsFunctionFromTo g A A)
    (hfun : IsFunctionFromTo f ω A) (hf0 : ⟨∅, a⟩ₖ ∈ f)
    (hfs : ∀ n ∈ (ω : V), ∀ y z, ⟨n, y⟩ₖ ∈ f → ⟨y, z⟩ₖ ∈ g → ⟨succ n, z⟩ₖ ∈ f)
    (hfun' : IsFunctionFromTo f' ω A) (hf0' : ⟨∅, a⟩ₖ ∈ f')
    (hfs' : ∀ n ∈ (ω : V), ∀ y z, ⟨n, y⟩ₖ ∈ f' → ⟨y, z⟩ₖ ∈ g → ⟨succ n, z⟩ₖ ∈ f') : f = f' := by
  refine hfun.eq_of_agree hfun' (naturalNumber_induction
    (fun n => ∃ y, ⟨n, y⟩ₖ ∈ f ∧ ⟨n, y⟩ₖ ∈ f') (by definability) ⟨a, hf0, hf0'⟩ ?_)
  rintro n hn ⟨y, hy, hy'⟩
  obtain ⟨z, hz, -⟩ := hg.2 y (hfun.mem hy).2
  exact ⟨z, hfs n hn y z hy hz, hfs' n hn y z hy' hz⟩

/-- 定理 0.4.5 在模型中：存在性由 `recGraph_spec`，唯一性由 `rec_unique`。 -/
private lemma recursion' {A a g : V} (ha : a ∈ A) (hg : IsFunctionFromTo g A A) :
    ∃! f, IsFunctionFromTo f ω A ∧ ⟨∅, a⟩ₖ ∈ f ∧
      ∀ n ∈ (ω : V), ∀ y z, ⟨n, y⟩ₖ ∈ f → ⟨y, z⟩ₖ ∈ g → ⟨succ n, z⟩ₖ ∈ f := by
  obtain ⟨f, hf⟩ := recGraph_exists A a g
  obtain ⟨hfun, hf0, hfs⟩ := recGraph_spec ha hg hf
  exact ⟨f, ⟨hfun, hf0, hfs⟩, fun f' ⟨hfun', hf0', hfs'⟩ =>
    (rec_unique hg hfun hf0 hfs hfun' hf0' hfs').symm⟩

/-! #### 定理 0.4.6 -/

/-- 定理 0.4.6 的证明用到：线序的分割中，每个元素 `p` 都小于分割中的某个元素；否则由可比较性和自反性，`p` 是最大元。 -/
private lemma IsCut.exists_gt {x Q R p : V} (hR : IsLinearOrderOn R Q) (hx : IsCut x Q R)
    (hp : p ∈ x) : ∃ q ∈ x, ⟨p, q⟩ₖ ∈ R ∧ p ≠ q := by
  by_contra! h
  refine hx.2.2.2.2 ⟨p, hp, fun y hy => ?_⟩
  rcases hR.2 y (hx.1 y hy) p (hx.1 p hp) with h' | h'
  · exact h'
  · rw [h y hy h']
    exact hR.1.2.1 _ (hx.1 _ hy)

/-- 定理 0.4.6 在模型中，按正文的证明：`⋃ A` 是 `Q` 的子集，非空，包含于上界 `u ≠ Q`，含有比它的元素小的元素，没有最大元；它包含 `A` 的每个元素，并且包含于每个上界。 -/
private lemma sup_cut' {Q R A x₀ u : V} (hR : IsLinearOrderOn R Q) (hA : ∀ x ∈ A, IsCut x Q R)
    (hx₀ : x₀ ∈ A) (hu : IsCut u Q R) (hAu : ∀ x ∈ A, x ⊆ u) :
    IsCut (⋃ˢ A) Q R ∧ (∀ x ∈ A, x ⊆ ⋃ˢ A) ∧
      ∀ w, IsCut w Q R → (∀ x ∈ A, x ⊆ w) → ⋃ˢ A ⊆ w := by
  have hle : ∀ w, (∀ x ∈ A, x ⊆ w) → ⋃ˢ A ⊆ w := by
    intro w hw z hz
    obtain ⟨x, hxA, hzx⟩ := mem_sUnion_iff.1 hz
    exact hw x hxA z hzx
  have hsub : ∀ x ∈ A, x ⊆ ⋃ˢ A := fun x hx z hz => mem_sUnion_iff.2 ⟨x, hx, hz⟩
  refine ⟨⟨fun z hz => ?_, ?_, fun he => ?_, fun q hq p hp hpq hne => ?_, ?_⟩, hsub,
    fun w _ hw => hle w hw⟩
  · obtain ⟨x, hxA, hzx⟩ := mem_sUnion_iff.1 hz
    exact (hA x hxA).1 z hzx
  · obtain ⟨z, hz⟩ := (hA x₀ hx₀).2.1
    exact ⟨z, hsub x₀ hx₀ z hz⟩
  · refine hu.2.2.1 (subset_antisymm hu.1 ?_)
    rw [← he]
    exact hle u hAu
  · obtain ⟨x, hxA, hqx⟩ := mem_sUnion_iff.1 hq
    exact hsub x hxA p ((hA x hxA).2.2.2.1 q hqx p hp hpq hne)
  · rintro ⟨a, haA, hmax⟩
    obtain ⟨x, hxA, hax⟩ := mem_sUnion_iff.1 haA
    obtain ⟨q, hqx, haq, hne⟩ := (hA x hxA).exists_gt hR hax
    exact hne (hR.1.2.2.1 a q haq (hmax q (hsub x hxA q hqx)))

end model

/-! ### 定理 0.4.1 -/

/-- 定理 0.4.1：`𝗭𝗙` 证明恰有一个集合是归纳集，并且是每个归纳集的子集。 -/
theorem exists_unique_least_inductive :
    𝗭𝗙 ⊢ (“∃! N, !IsLeastInductive.dfn N” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  -- Foundation 的 `ω` 由无穷公理取一个归纳集，用分离模式分出属于每个归纳集的元素，与正文的 `N` 相同。
  exact ⟨ω, isLeastInductive_ω, fun _ hN => hN.eq_ω⟩

/-! ### 定理 0.4.2 -/

/-- 定理 0.4.2 第 1 条：`𝗭𝗙` 证明 `ℕ` 的子集 `A` 如果含有 `0`，并且对每个 `n ∈ A` 含有 `S(n)`，那么 `A = ℕ`。 -/
theorem eq_nat_of_inductive :
    𝗭𝗙 ⊢ (“∀ N, !IsLeastInductive.dfn N → ∀ A, A ⊆ N → (∀ e, !isEmpty e → e ∈ A) →
      (∀ n ∈ A, ∀ n', !succ.dfn n' n → n' ∈ A) → A = N” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  exact fun _ hN _ hAN h0 hs => eq_of_inductive_subset' hN hAN h0 hs

/-- 定理 0.4.2 第 2 条：对每个公式 `φ(x)`，参数加全称量词，`𝗭𝗙` 证明对 `φ` 在 `ℕ` 上归纳。 -/
theorem nat_induction (φ : SetTheorySemiproposition 1) :
    𝗭𝗙 ⊢ (“∀ N, !IsLeastInductive.dfn N → (∀ e, !isEmpty e → !φ e) →
      (∀ n ∈ N, !φ n → ∀ n', !succ.dfn n' n → !φ n') → ∀ n ∈ N, !φ n” :
      SetTheoryProposition).univCl := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro f N hN h0 hs
  -- `φ` 在参数取 `f` 时定义的谓词可以用于分离模式。
  refine induction' hN (fun x => Semiformula.Eval ![x] f φ) ⟨⟨Rew.rewriteMap f ▹ φ, fun w => ?_⟩⟩
    h0 hs
  simp [Semiformula.eval_rewriteMap, ← Matrix.fun_eq_vec_one]

/-! ### 定理 0.4.3 -/

/-- 定理 0.4.3 第 1 条：`𝗭𝗙` 证明自然数 `n` 的每个元素都是自然数，并且是 `n` 的子集。 -/
theorem nat_mem_nat_subset :
    𝗭𝗙 ⊢ (“∀ N, !IsLeastInductive.dfn N → ∀ n ∈ N, ∀ x ∈ n, x ∈ N ∧ x ⊆ n” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro N hN
  obtain rfl := hN.eq_ω
  exact fun _ hn _ hx => mem_nat_sub' hn hx

/-- 定理 0.4.3 第 2 条：`𝗭𝗙` 证明对自然数 `m`、`n`、`k`，`m ∈ n` 并且 `n ∈ k` 推出 `m ∈ k`。 -/
theorem nat_mem_trans :
    𝗭𝗙 ⊢ (“∀ N, !IsLeastInductive.dfn N → ∀ m ∈ N, ∀ n ∈ N, ∀ k ∈ N, m ∈ n → n ∈ k → m ∈ k” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro N hN
  obtain rfl := hN.eq_ω
  exact fun _ _ _ _ _ hk hmn hnk => nat_mem_trans' hk hmn hnk

/-- 定理 0.4.3 第 3 条：`𝗭𝗙` 证明对自然数 `m`、`n`，`m ∈ n`、`m = n`、`n ∈ m` 至少一个成立，并且任意两个不同时成立。 -/
theorem nat_mem_trichotomy :
    𝗭𝗙 ⊢ (“∀ N, !IsLeastInductive.dfn N → ∀ m ∈ N, ∀ n ∈ N,
      (m ∈ n ∨ m = n ∨ n ∈ m) ∧ ¬(m ∈ n ∧ m = n) ∧ ¬(m ∈ n ∧ n ∈ m) ∧ ¬(m = n ∧ n ∈ m)” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro N hN m hm n hn
  obtain rfl := hN.eq_ω
  -- "至多一个"用正则公理：没有集合属于自己（`mem_irrefl`），没有两个集合互相属于（`mem_asymm`）。
  refine ⟨nat_trichotomy' hm hn, not_and_or.1 ?_, not_and_or.1 ?_, not_and_or.1 ?_⟩
  · rintro ⟨h, rfl⟩
    exact mem_irrefl _ h
  · exact fun h => mem_asymm h.1 h.2
  · rintro ⟨rfl, h⟩
    exact mem_irrefl _ h

/-- 定理 0.4.3 第 4 条：`𝗭𝗙` 证明没有自然数 `j` 使 `n ∈ j` 并且 `j ∈ S(n)`。 -/
theorem nat_no_mem_between :
    𝗭𝗙 ⊢ (“∀ N, !IsLeastInductive.dfn N → ∀ n ∈ N, ∀ s, !succ.dfn s n →
      ¬∃ j ∈ N, n ∈ j ∧ j ∈ s” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  exact fun _ _ _ _ _ _ hnj hj => not_mem_between' hnj hj

/-! ### 定理 0.4.4 -/

/-- 定理 0.4.4：`𝗭𝗙` 证明 `ℕ` 上的 `≤`，即满足 `m ∈ n` 或 `m = n` 的有序对 `(m, n)` 组成的集合，存在并且是 `ℕ` 上的良序。 -/
theorem nat_wellOrder :
    𝗭𝗙 ⊢ (“∀ N, !IsLeastInductive.dfn N → ∃ R, !IsNatLeRel.dfn R N ∧ !IsWellOrderOn.dfn R N” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro N hN
  obtain rfl := hN.eq_ω
  obtain ⟨R, hR⟩ := natLeRel_exists (V := V)
  exact ⟨R, hR, natLeRel_wellOrder' hR⟩

/-! ### 定理 0.4.5 -/

/-- 定理 0.4.5（递归定理）：`𝗭𝗙` 证明对每个集合 `A`、`a ∈ A` 和从 `A` 到 `A` 的函数 `g`，恰有一个从 `ℕ` 到 `A` 的函数 `f` 使 `f(0) = a`，并且对每个自然数 `n` 有 `f(S(n)) = g(f(n))`。 -/
theorem recursion :
    𝗭𝗙 ⊢ (“∀ N, !IsLeastInductive.dfn N → ∀ A, ∀ a ∈ A, ∀ g, !IsFunctionFromTo.dfn g A A →
      ∃! f, !IsFunctionFromTo.dfn f N A ∧ (∀ e, !isEmpty e → ∃ p, !kpair.dfn p e a ∧ p ∈ f) ∧
        ∀ n ∈ N, ∀ n', !succ.dfn n' n → ∀ y z, (∃ p, !kpair.dfn p n y ∧ p ∈ f) →
          (∃ q, !kpair.dfn q y z ∧ q ∈ g) → ∃ r, !kpair.dfn r n' z ∧ r ∈ f” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro N hN A a ha g hg
  obtain rfl := hN.eq_ω
  exact recursion' ha hg

/-! ### 定理 0.4.6 -/

/-- 定理 0.4.6（有理数换成集合 `Q` 上的任意线序 `R`）：`𝗭𝗙` 证明，如果 `A` 是非空的分割的集合，并且有一个分割包含 `A` 的每个元素，那么 `⋃ A` 是分割，包含 `A` 的每个元素，并且包含于每个这样的分割。 -/
theorem cut_sUnion_isSup :
    𝗭𝗙 ⊢ (“∀ Q R, !IsLinearOrderOn.dfn R Q → ∀ A, (∀ x ∈ A, !IsCut.dfn x Q R) →
      (∃ x, x ∈ A) → (∃ u, !IsCut.dfn u Q R ∧ ∀ x ∈ A, x ⊆ u) →
      ∃ s, !sUnion.dfn s A ∧ !IsCut.dfn s Q R ∧ (∀ x ∈ A, x ⊆ s) ∧
        ∀ u, !IsCut.dfn u Q R → (∀ x ∈ A, x ⊆ u) → s ⊆ u” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  exact fun _ _ hR _ hA _ hx₀ _ hu hAu => sup_cut' hR hA hx₀ hu hAu

end AC.Sec04
