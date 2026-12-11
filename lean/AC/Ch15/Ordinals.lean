import AC.Ch15.Transitive
import AC.Sec04
import AC.Ch05.Ordinals

/-!
# 序数、自然数和 `ω` 的绝对性（命题 15.1 第 2 条）

三个概念照正文写成 `ℒₛₑₜ` 的公式：
* "`x` 是序数"是第 5 章按定义 5.4 写出的 `AC.Ch05.IsOrd.dfn`：`x` 是传递集，属于关系在 `x` 上是良序，即
  反自反、传递、任意两个元素可比较，并且 `x` 的每个非空子集有最小元。最后一条的量词 `∀ S` 没有界。
* "`x` 是自然数"写成 `natF`：`x` 属于最小的归纳集（第 0.4 节的 `AC.Sec04.IsLeastInductive.dfn`）。
* "`x = ω`"写成 `omegaF`，即 `AC.Sec04.IsLeastInductive.dfn`：`x` 是最小的归纳集。

与它们等价的有界公式照正文的证明写出：`ordinalB` 是"传递集，并且任意两个元素可比较"；`zeroOrSuccB` 是
"等于 `∅` 或某个 `v` 的后继 `v ∪ {v}`"；`natB` 是"序数，并且 `x` 和 `x` 的每个元素都等于 `∅` 或某个后继"；
`omegaB` 是"序数，非空，不是后继，并且每个元素都是自然数"。`zf_ordinal_iff`、`zf_nat_iff`、`zf_omega_iff`
说 `𝗭𝗙` 证明两者等价（序数一条是 `AC.Ch05.IsOrd.dfn` 与 `ordinalB`），证明先在 `𝗭𝗙` 的任意模型中验证，再用完备性定理（`SetTheory.complete`）；正则公理经由
Foundation 的 `foundation`、`mem_irrefl`、`mem_asymm`、`mem_asymm₃` 用到。`absolute_of_zf_iff` 是"因而"：
`𝗭𝗙` 证明与有界公式等价的公式，对满足 `𝗭𝗙` 的结构 `V` 中每个向下封闭并且满足 `𝗭𝗙` 的 `N` 绝对。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace AC.Ch15

universe u

/-! ### 公式 -/

/-- 命题 15.1 第 2 条："`x` 是序数"的有界写法：传递集，并且任意两个元素可比较。 -/
def ordinalB : SetTheorySemisentence 1 :=
  “x. (∀ y ∈ x, ∀ z ∈ y, z ∈ x) ∧ ∀ u ∈ x, ∀ v ∈ x, u ∈ v ∨ u = v ∨ v ∈ u”

/-- 命题 15.1 第 2 条所用：有界公式"`u` 等于 `∅` 或某个 `v` 的后继 `v ∪ {v}`"。 -/
def zeroOrSuccB : SetTheorySemisentence 1 :=
  “u. (∀ w ∈ u, w ≠ w) ∨ ∃ v ∈ u, (∀ w ∈ u, w ∈ v ∨ w = v) ∧ ∀ w ∈ v, w ∈ u”

/-- 命题 15.1 第 2 条："`x` 是自然数"，即 `x` 属于最小的归纳集。 -/
def natF : SetTheorySemisentence 1 := “x. ∃ N, !AC.Sec04.IsLeastInductive.dfn N ∧ x ∈ N”

/-- 命题 15.1 第 2 条："`x` 是自然数"的有界写法。 -/
def natB : SetTheorySemisentence 1 := “x. !ordinalB x ∧ !zeroOrSuccB x ∧ ∀ y ∈ x, !zeroOrSuccB y”

/-- 命题 15.1 第 2 条："`x = ω`"，即 `x` 是最小的归纳集。 -/
def omegaF : SetTheorySemisentence 1 := AC.Sec04.IsLeastInductive.dfn

/-- 命题 15.1 第 2 条："`x = ω`"的有界写法：序数，非空，不是后继，并且每个元素都是自然数。 -/
def omegaB : SetTheorySemisentence 1 :=
  “x. !ordinalB x ∧ (∃ y ∈ x, y = y) ∧ ¬!zeroOrSuccB x ∧ ∀ y ∈ x, !natB y”

/-- 命题 15.1 第 2 条所用：`ordinalB`、`zeroOrSuccB`、`natB`、`omegaB` 都是有界公式。 -/
theorem bounded_ordinal_nat_omega :
    ℬ[∈, ℒₛₑₜ].Closure ordinalB ∧ ℬ[∈, ℒₛₑₜ].Closure natB ∧ ℬ[∈, ℒₛₑₜ].Closure omegaB := by
  have h1 : ℬ[∈, ℒₛₑₜ].Closure ordinalB := by
    simp [ordinalB, Semiformula.Operator.eq_def, Semiformula.Operator.mem_def]
  have h2 : ℬ[∈, ℒₛₑₜ].Closure zeroOrSuccB := by
    simp [zeroOrSuccB, Semiformula.Operator.eq_def, Semiformula.Operator.mem_def]
  have h3 : ℬ[∈, ℒₛₑₜ].Closure natB := by simp [natB, h1, h2]
  exact ⟨h1, h3, by simp [omegaB, h1, h2, h3, Semiformula.Operator.eq_def]⟩

/-! ### 在 `𝗭𝗙` 的模型中 -/

section model

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- 命题 15.1 第 2 条所用：在 `𝗭𝗙` 的模型中，`ordinalB` 说的就是 Foundation 的 `IsOrdinal`。 -/
private lemma eval_ordinalB (x : V) : V ⊧/![x] ordinalB ↔ IsOrdinal x := by
  rw [isOrdinal_iff, isTransitive_def]
  simp [ordinalB, subset_def]

/-- 命题 15.1 第 2 条所用：在 `𝗭𝗙` 的模型中，`zeroOrSuccB` 说 `u = ∅` 或 `u = succ v`，`v ∈ u`。 -/
private lemma eval_zeroOrSuccB (u : V) :
    V ⊧/![u] zeroOrSuccB ↔ u = ∅ ∨ ∃ v ∈ u, u = succ v := by
  simp only [zeroOrSuccB]
  simp
  apply or_congr
  · constructor
    · intro h; ext z; simpa using h z
    · rintro rfl z; simp
  · refine exists_congr fun v => and_congr_right fun hv => ?_
    constructor
    · rintro ⟨h1, h2⟩
      ext z
      rw [mem_succ_iff]
      constructor
      · intro hz; exact (h1 z hz).symm
      · rintro (rfl | hz); exacts [hv, h2 z hz]
    · rintro rfl
      exact ⟨fun z hz => (mem_succ_iff.1 hz).symm, fun z hz => mem_succ_iff.2 (Or.inr hz)⟩

/-- 命题 15.1 第 2 条所用：`ω` 不是 `∅`，也不是后继。 -/
private lemma omega_not_zeroOrSucc : ¬ ((ω : V) = ∅ ∨ ∃ v ∈ (ω : V), (ω : V) = succ v) := by
  rintro (h | ⟨v, hv, h⟩)
  · have := empty_mem_ω (V := V)
    rw [h] at this
    simp at this
  · have := ω_succ_closed hv
    rw [← h] at this
    exact mem_irrefl _ this

/-- 命题 15.1 第 2 条所用：`ω` 的每个元素等于 `∅` 或某个后继。 -/
private lemma zeroOrSucc_of_mem_omega : ∀ n ∈ (ω : V), n = ∅ ∨ ∃ v ∈ n, n = succ v := by
  apply naturalNumber_induction
  · definability
  · exact Or.inl zero_def
  · intro n _ _
    exact Or.inr ⟨n, by simp, rfl⟩

/-- 命题 15.1 第 2 条：在 `𝗭𝗙` 的模型中，`natB` 说 `x ∈ ω`。 -/
private lemma natB_iff (x : V) : V ⊧/![x] natB ↔ x ∈ (ω : V) := by
  have hzs := eval_zeroOrSuccB (V := V)
  have hord := eval_ordinalB (V := V)
  simp [natB, hzs, hord]
  constructor
  · rintro ⟨hx, hzs0, hall⟩
    by_contra hnot
    have := hx
    rcases IsOrdinal.mem_trichotomy (α := x) (β := (ω : V)) with h | h | h
    · exact hnot h
    · subst h
      exact omega_not_zeroOrSucc hzs0
    · exact omega_not_zeroOrSucc (hall _ h)
  · intro hx
    exact ⟨IsOrdinal.nat hx, zeroOrSucc_of_mem_omega x hx,
      fun y hy => zeroOrSucc_of_mem_omega y ((inferInstance : IsTransitive (ω : V)).mem_trans hy hx)⟩

/-- 命题 15.1 第 2 条：在 `𝗭𝗙` 的模型中，`omegaB` 说 `x = ω`。 -/
private lemma omegaB_iff (x : V) : V ⊧/![x] omegaB ↔ x = ω := by
  have hzs := eval_zeroOrSuccB (V := V)
  have hord := eval_ordinalB (V := V)
  have hnat := natB_iff (V := V)
  simp [omegaB, hzs, hord, hnat]
  constructor
  · rintro ⟨hx, -, ⟨hne, hns⟩, hall⟩
    have := hx
    rcases IsOrdinal.mem_trichotomy (α := x) (β := (ω : V)) with h | h | h
    · rcases zeroOrSucc_of_mem_omega x h with h0 | ⟨v, hv, hxv⟩
      · obtain ⟨y, hy⟩ := hne.nonempty
        rw [h0] at hy
        simp at hy
      · exact absurd hxv (hns v hv)
    · exact h
    · exact absurd (hall _ h) (mem_irrefl _)
  · rintro rfl
    refine ⟨inferInstance, ⟨∅, empty_mem_ω⟩, ⟨inferInstance, fun v hv h => ?_⟩, fun y hy => hy⟩
    exact omega_not_zeroOrSucc (Or.inr ⟨v, hv, h⟩)

/-- 命题 15.1 第 2 条：在 `𝗭𝗙` 的模型中，定义 5.4 的公式 `AC.Ch05.IsOrd.dfn` 与 `ordinalB` 等价。 -/
private lemma isOrd_dfn_iff (x : V) : V ⊧/![x] AC.Ch05.IsOrd.dfn ↔ V ⊧/![x] ordinalB := by
  simp [AC.Ch05.IsOrd.dfn, ordinalB, subset_def]
  intro htr
  constructor
  · exact fun h => h.2.1
  · intro h4
    refine ⟨fun u hu v hv w hw huv hvw => ?_, h4, fun s hs y hy => ?_⟩
    · rcases h4 u hu w hw with h | rfl | h
      · exact h
      · exact absurd hvw (mem_asymm huv)
      · exact absurd h (mem_asymm₃ huv hvw)
    · have : IsNonempty s := ⟨⟨y, hy⟩⟩
      obtain ⟨m, hm, hmin⟩ := foundation s
      refine ⟨m, hm, fun b hb => ?_⟩
      rcases h4 m (hs m hm) b (hs b hb) with h | h | h
      · exact Or.inr h
      · exact Or.inl h
      · exact absurd h (hmin b hb)

/-- 命题 15.1 第 2 条：在 `𝗭𝗙` 的模型中，`natF` 说 `x ∈ ω`。 -/
private lemma natF_iff (x : V) : V ⊧/![x] natF ↔ x ∈ (ω : V) := by
  simp [natF, AC.Sec04.isLeastInductive_iff]

/-- 命题 15.1 第 2 条：在 `𝗭𝗙` 的模型中，`omegaF` 说 `x = ω`。 -/
private lemma omegaF_iff (x : V) : V ⊧/![x] omegaF ↔ x = ω := by
  simp [omegaF, AC.Sec04.isLeastInductive_iff]

end model

/-! ### `𝗭𝗙` 证明的等价 -/

/-- 命题 15.1 第 2 条："`x` 是序数"：`𝗭𝗙` 证明定义 5.4 的公式 `AC.Ch05.IsOrd.dfn` 与有界公式 `ordinalB` 等价。 -/
theorem zf_ordinal_iff :
    𝗭𝗙 ⊢ (“∀ x, !AC.Ch05.IsOrd.dfn x ↔ !ordinalB x” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp only [models_iff]
  simpa using fun x : V => isOrd_dfn_iff x

/-- 命题 15.1 第 2 条："`x` 是自然数"：`𝗭𝗙` 证明 `natF` 与有界公式 `natB` 等价。 -/
theorem zf_nat_iff : 𝗭𝗙 ⊢ (“∀ x, !natF x ↔ !natB x” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp only [models_iff]
  simpa using fun x : V => (natF_iff x).trans (natB_iff x).symm

/-- 命题 15.1 第 2 条："`x = ω`"：`𝗭𝗙` 证明 `omegaF` 与有界公式 `omegaB` 等价。 -/
theorem zf_omega_iff : 𝗭𝗙 ⊢ (“∀ x, !omegaF x ↔ !omegaB x” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp only [models_iff]
  simpa using fun x : V => (omegaF_iff x).trans (omegaB_iff x).symm

/-! ### 因而绝对 -/

/-- 命题 15.1 第 2 条的"因而"：设 `𝗭𝗙` 证明 `ψ` 与有界公式 `θ` 等价，`V` 满足 `𝗭𝗙`，`N ⊆ V` 向下封闭（在 `V`
看来是传递的）并且满足 `𝗭𝗙`。则对 `N` 的元素 `x`，`ψ` 在 `N` 中成立当且仅当它在 `V` 中成立。由可靠性定理
在 `N` 中和在 `V` 中各换成 `θ`，再用引理 15.2。 -/
theorem absolute_of_zf_iff {ψ θ : SetTheorySemisentence 1} (hθ : ℬ[∈, ℒₛₑₜ].Closure θ)
    (h : 𝗭𝗙 ⊢ (“∀ x, !ψ x ↔ !θ x” : SetTheorySentence))
    {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (N : Set V) [Nonempty N] [N↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (hN : ∀ b ∈ N, ∀ a, a ∈ b → a ∈ N) (x : N) :
    N ⊧/![x] ψ ↔ V ⊧/![x.val] ψ := by
  have hNs := AC.Sec01.soundness 𝗭𝗙 _ h N inferInstance
  have hVs := AC.Sec01.soundness 𝗭𝗙 _ h V inferInstance
  simp only [models_iff] at hNs hVs
  simp at hNs hVs
  rw [hNs x, hVs x.val]
  have hb := bounded_absolute N hN hθ ![x] Empty.elim
  have h1 : (Subtype.val ∘ ![x]) = ![x.val] := by
    funext i; refine Fin.cases ?_ (fun j => j.elim0) i; rfl
  have h2 : (Subtype.val ∘ (Empty.elim : Empty → N)) = Empty.elim := funext fun i => i.elim
  rw [h1, h2] at hb
  exact hb

/-- 命题 15.1 第 2 条：在满足 `𝗭𝗙` 的结构 `V` 中，"`x` 是序数""`x` 是自然数""`x = ω`"对每个向下封闭并且满足
`𝗭𝗙` 的 `N` 绝对。`V` 取全体集合时，这就是对满足 ZF 的传递类和使 `(M, ∈)` 成为 ZF 的模型的传递集 `M` 绝对。 -/
theorem ordinal_nat_omega_absolute {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (N : Set V) [Nonempty N] [N↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (hN : ∀ b ∈ N, ∀ a, a ∈ b → a ∈ N) (x : N) :
    (N ⊧/![x] AC.Ch05.IsOrd.dfn ↔ V ⊧/![x.val] AC.Ch05.IsOrd.dfn) ∧ (N ⊧/![x] natF ↔ V ⊧/![x.val] natF) ∧
      (N ⊧/![x] omegaF ↔ V ⊧/![x.val] omegaF) :=
  ⟨absolute_of_zf_iff bounded_ordinal_nat_omega.1 zf_ordinal_iff N hN x,
    absolute_of_zf_iff bounded_ordinal_nat_omega.2.1 zf_nat_iff N hN x,
    absolute_of_zf_iff bounded_ordinal_nat_omega.2.2 zf_omega_iff N hN x⟩

end AC.Ch15
