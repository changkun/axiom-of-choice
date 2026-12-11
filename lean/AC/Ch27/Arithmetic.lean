import AC.Ch27.Absoluteness
import AC.Sec04

/-!
# 自然数结构的有界刻画（引理 27.3）

正文的 `θ_ℕ`、`θ_+`、`θ_×` 写成 Foundation 的集合论语言 `ℒₛₑₜ` 中的公式 `thetaNat`、`thetaAdd`、
`thetaMul`，只用形如 `∀ x ∈ y`、`∃ x ∈ y` 的量词，照引理 27.3 第 1 条的证明逐项写出：空集是
`∀ z ∈ x (z ≠ z)`，`y = S(x)` 是 `x ∈ y ∧ ∀ z ∈ x (z ∈ y) ∧ ∀ z ∈ y (z ∈ x ∨ z = x)`，有序对
`z = (q, k)` 和 `((m, n), k) ∈ a` 照正文的写法写出。

* 第 1 条：`bounded_thetas` 证明三个公式都是有界公式（Foundation 的 `ℬ[∈, ℒₛₑₜ].Closure`）。
  `eval_thetaNat`、`eval_thetaAdd`、`eval_thetaMul` 说明它们在 `𝗭𝗙` 的每个模型中说的就是正文的条件，
  其中"从 `w × w` 到 `w` 的函数"是第 0.4 节的 `AC.Sec04.IsFunctionFromTo`。
* 第 2 条：`thetaNat_iff_nat`、`thetaAdd_unique`、`thetaMul_unique` 是 `𝗭𝗙 ⊢ σ` 形式的定理。`ℕ` 写成
  "最小的归纳集"（第 0.4 节的 `IsLeastInductive.dfn`）。加法和乘法按第 0.4 节作为集合的定义写成
  `IsNatAdd.dfn` 和 `IsNatMul.dfn`：`((m, n), k)` 属于加法，当且仅当有函数 `h : ℕ → ℕ`，`h(0) = m`，
  `h(S(j)) = S(h(j))`，`h(n) = k`；乘法中 `h(0) = 0`，`h(S(j)) = h(j) + m`。

证明先在 `𝗭𝗙` 的任意模型中验证，再由 Foundation 的完备性定理 `SetTheory.complete` 得到可证。在模型中，
`add` 和 `mul` 由 Foundation 的自然数递归 `NaturalNumberRec` 给出，`θ_+(a, ω)` 和第 0.4 节的加法都等价于
"`a` 是 `add` 在 `ω` 上的图像"，乘法同样。本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的
选择公理 `Classical.choice`，所以这里 Lean 没有检查选择公理的使用；`𝗭𝗙` 的公理中没有选择公理，
第 2 条的陈述本身说的是 ZF 中的可证性。
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace AC.Ch27

/-- 引理 27.3 第 1 条所用：有界公式"`x` 是空集"，即 `∀ z ∈ x (z ≠ z)`。 -/
def isEmptyB : SetTheorySemisentence 1 := “x. ∀ z ∈ x, z ≠ z”

/-- 引理 27.3 第 1 条所用：有界公式 `y = S(x)`。 -/
def isSuccB : SetTheorySemisentence 2 := “y x. x ∈ y ∧ (∀ z ∈ x, z ∈ y) ∧ ∀ z ∈ y, z ∈ x ∨ z = x”

/-- 引理 27.3：`θ_ℕ(w)` 写成有界公式：空集属于 `w`；`w` 的每个元素 `x` 有后继 `S(x)` 属于 `w`；`w` 的每个元素或者是空集，或者是 `w` 中某个元素的后继。 -/
def thetaNat : SetTheorySemisentence 1 :=
  “w. (∃ e ∈ w, !isEmptyB e) ∧ (∀ x ∈ w, ∃ y ∈ w, !isSuccB y x) ∧
    ∀ x ∈ w, !isEmptyB x ∨ ∃ y ∈ w, !isSuccB x y”

/-- 引理 27.3 第 1 条所用：有界公式 `s = {q}`，即 `q ∈ s ∧ ∀ v ∈ s (v = q)`。 -/
def isSingletonB : SetTheorySemisentence 2 := “s q. q ∈ s ∧ ∀ v ∈ s, v = q”

/-- 引理 27.3 第 1 条所用：有界公式 `t = {q, k}`。 -/
def isDoubletonB : SetTheorySemisentence 3 := “t q k. q ∈ t ∧ k ∈ t ∧ ∀ v ∈ t, v = q ∨ v = k”

/-- 引理 27.3 第 1 条所用：有界公式 `z = (q, k)`，即 `z = {{q}, {q, k}}`：有 `s, t ∈ z`，`s = {q}`，`t = {q, k}`，`z` 的每个元素等于 `s` 或 `t`。 -/
def isPairB : SetTheorySemisentence 3 :=
  “z q k. ∃ s ∈ z, ∃ t ∈ z, !isSingletonB s q ∧ !isDoubletonB t q k ∧ ∀ v ∈ z, v = s ∨ v = t”

/-- 引理 27.3 第 1 条所用：有界公式 `((m, n), k) ∈ a`，照正文写成：有 `z ∈ a`、`u ∈ z`、`q ∈ u`，`q = (m, n)`，`z = (q, k)`。 -/
def memTripleB : SetTheorySemisentence 4 :=
  “a m n k. ∃ z ∈ a, ∃ u ∈ z, ∃ q ∈ u, !isPairB q m n ∧ !isPairB z q k”

/-- 引理 27.3 第 1 条所用：有界公式"`a` 是从 `w × w` 到 `w` 的函数"：`a` 的元素都是 `((m, n), k)`，`m, n, k ∈ w`；对 `w` 中的 `m, n` 恰有一个 `k ∈ w` 使 `((m, n), k) ∈ a`。 -/
def isBinOpB : SetTheorySemisentence 2 :=
  “a w. (∀ z ∈ a, ∃ u ∈ z, ∃ q ∈ u, ∃ m ∈ w, ∃ n ∈ w, ∃ k ∈ w, !isPairB q m n ∧ !isPairB z q k) ∧
    ∀ m ∈ w, ∀ n ∈ w, ∃ k ∈ w, !memTripleB a m n k ∧ ∀ k' ∈ w, !memTripleB a m n k' → k' = k”

/-- 引理 27.3：`θ_+(a, w)` 写成有界公式：`a` 是从 `w × w` 到 `w` 的函数，对 `w` 中的 `m, n`，`a(m, 0) = m`，`a(m, S(n)) = S(a(m, n))`；`0`、`S(n)` 和等式两边的值都在 `w` 中。 -/
def thetaAdd : SetTheorySemisentence 2 :=
  “a w. !isBinOpB a w ∧ (∀ m ∈ w, ∃ e ∈ w, !isEmptyB e ∧ !memTripleB a m e m) ∧
    ∀ m ∈ w, ∀ n ∈ w, ∀ k ∈ w, !memTripleB a m n k →
      ∃ n' ∈ w, ∃ k' ∈ w, !isSuccB n' n ∧ !isSuccB k' k ∧ !memTripleB a m n' k'”

/-- 引理 27.3：`θ_×(p, a, w)` 写成有界公式：`p` 是从 `w × w` 到 `w` 的函数，`p(m, 0) = 0`，`p(m, S(n)) = a(p(m, n), m)`；`0`、`S(n)` 和等式两边的值都在 `w` 中，`a(p(m, n), m)` 读作"`w` 中满足 `((p(m, n), m), j) ∈ a` 的 `j`"。 -/
def thetaMul : SetTheorySemisentence 3 :=
  “p a w. !isBinOpB p w ∧ (∀ m ∈ w, ∃ e ∈ w, !isEmptyB e ∧ !memTripleB p m e e) ∧
    ∀ m ∈ w, ∀ n ∈ w, ∀ k ∈ w, !memTripleB p m n k →
      ∃ n' ∈ w, ∃ j ∈ w, !isSuccB n' n ∧ !memTripleB a k m j ∧ !memTripleB p m n' j”

/-- 引理 27.3 第 1 条所用：`φ → ψ` 是有界公式当且仅当 `φ` 和 `ψ` 都是。 -/
@[simp] lemma closure_imp {ξ : Type*} {n : ℕ} (φ ψ : SetTheorySemiformula ξ n) :
    ℬ[∈, ℒₛₑₜ].Closure (φ 🡒 ψ) ↔ ℬ[∈, ℒₛₑₜ].Closure φ ∧ ℬ[∈, ℒₛₑₜ].Closure ψ := by
  simp [Semiformula.imp_eq]

/-- 引理 27.3 第 1 条所用：`isEmptyB` 是有界公式。 -/
lemma closure_isEmptyB : ℬ[∈, ℒₛₑₜ].Closure isEmptyB := by
  simp [isEmptyB, Semiformula.Operator.eq_def]

/-- 引理 27.3 第 1 条所用：`isSuccB` 是有界公式。 -/
lemma closure_isSuccB : ℬ[∈, ℒₛₑₜ].Closure isSuccB := by
  simp [isSuccB, Semiformula.Operator.eq_def, Semiformula.Operator.mem_def]

/-- 引理 27.3 第 1 条所用：`isSingletonB` 是有界公式。 -/
lemma closure_isSingletonB : ℬ[∈, ℒₛₑₜ].Closure isSingletonB := by
  simp [isSingletonB, Semiformula.Operator.eq_def, Semiformula.Operator.mem_def]

/-- 引理 27.3 第 1 条所用：`isDoubletonB` 是有界公式。 -/
lemma closure_isDoubletonB : ℬ[∈, ℒₛₑₜ].Closure isDoubletonB := by
  simp [isDoubletonB, Semiformula.Operator.eq_def, Semiformula.Operator.mem_def]

/-- 引理 27.3 第 1 条所用：`isPairB` 是有界公式。 -/
lemma closure_isPairB : ℬ[∈, ℒₛₑₜ].Closure isPairB := by
  simp [isPairB, closure_isSingletonB, closure_isDoubletonB, Semiformula.Operator.eq_def]

/-- 引理 27.3 第 1 条所用：`memTripleB` 是有界公式。 -/
lemma closure_memTripleB : ℬ[∈, ℒₛₑₜ].Closure memTripleB := by
  simp [memTripleB, closure_isPairB]

/-- 引理 27.3 第 1 条所用：`isBinOpB` 是有界公式。 -/
lemma closure_isBinOpB : ℬ[∈, ℒₛₑₜ].Closure isBinOpB := by
  simp [isBinOpB, closure_isPairB, closure_memTripleB, Semiformula.Operator.eq_def]

/-- 引理 27.3 第 1 条所用：`thetaNat` 是有界公式。 -/
lemma closure_thetaNat : ℬ[∈, ℒₛₑₜ].Closure thetaNat := by
  simp [thetaNat, closure_isEmptyB, closure_isSuccB]

/-- 引理 27.3 第 1 条所用：`thetaAdd` 是有界公式。 -/
lemma closure_thetaAdd : ℬ[∈, ℒₛₑₜ].Closure thetaAdd := by
  simp [thetaAdd, closure_isBinOpB, closure_isEmptyB, closure_isSuccB, closure_memTripleB]

/-- 引理 27.3 第 1 条所用：`thetaMul` 是有界公式。 -/
lemma closure_thetaMul : ℬ[∈, ℒₛₑₜ].Closure thetaMul := by
  simp [thetaMul, closure_isBinOpB, closure_isEmptyB, closure_isSuccB, closure_memTripleB]

/-- 引理 27.3 第 1 条：`θ_ℕ`、`θ_+`、`θ_×` 都是有界公式。 -/
theorem bounded_thetas :
    ℬ[∈, ℒₛₑₜ].Closure thetaNat ∧ ℬ[∈, ℒₛₑₜ].Closure thetaAdd ∧ ℬ[∈, ℒₛₑₜ].Closure thetaMul :=
  ⟨closure_thetaNat, closure_thetaAdd, closure_thetaMul⟩

section model

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- 引理 27.3 第 1 条所用：在 `𝗭𝗙` 的模型中 `isEmptyB` 说 `x = ∅`。 -/
@[simp] lemma eval_isEmptyB (x : V) : V ⊧/![x] isEmptyB ↔ x = ∅ := by
  simp only [isEmptyB]
  simp only [Semiformula.eval_ballMem, Semiformula.eval_ballMem]
  simp
  exact isEmpty_iff_eq_empty

/-- 引理 27.3 第 1 条所用：在 `𝗭𝗙` 的模型中 `isSuccB` 说 `y = S(x)`。 -/
@[simp] lemma eval_isSuccB (y x : V) : V ⊧/![y, x] isSuccB ↔ y = succ x := by
  simp [isSuccB]
  constructor
  · rintro ⟨hxy, hsub, hsup⟩
    refine mem_ext fun z => ?_
    rw [mem_succ_iff]
    exact ⟨fun hz => (hsup z hz).symm.imp id id |>.elim (fun h => Or.inl h) (fun h => Or.inr h),
      fun hz => hz.elim (fun h => h ▸ hxy) (hsub z)⟩
  · rintro rfl
    exact ⟨mem_succ_self x, fun z hz => mem_succ_iff.2 (Or.inr hz),
      fun z hz => (mem_succ_iff.1 hz).symm⟩

/-- 引理 27.3 第 1 条所用：在 `𝗭𝗙` 的模型中 `isSingletonB` 说 `s = {q}`。 -/
@[simp] lemma eval_isSingletonB (s q : V) : V ⊧/![s, q] isSingletonB ↔ s = {q} := by
  simp [isSingletonB]
  constructor
  · rintro ⟨hq, hs⟩
    exact mem_ext fun v => ⟨fun hv => mem_singleton_iff.2 (hs v hv), fun hv => (mem_singleton_iff.1 hv) ▸ hq⟩
  · rintro rfl
    simp

/-- 引理 27.3 第 1 条所用：在 `𝗭𝗙` 的模型中 `isDoubletonB` 说 `t = {q, k}`。 -/
@[simp] lemma eval_isDoubletonB (t q k : V) : V ⊧/![t, q, k] isDoubletonB ↔ t = {q, k} := by
  simp [isDoubletonB]
  constructor
  · rintro ⟨hq, hk, ht⟩
    refine mem_ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩
    · simpa using ht v hv
    · rcases (by simpa using hv : v = q ∨ v = k) with rfl | rfl
      · exact hq
      · exact hk
  · rintro rfl
    simp

/-- 引理 27.3 第 1 条所用：在 `𝗭𝗙` 的模型中 `isPairB` 说 `z` 是有序对 `(q, k)`。 -/
@[simp] lemma eval_isPairB (z q k : V) : V ⊧/![z, q, k] isPairB ↔ z = ⟨q, k⟩ₖ := by
  simp [isPairB]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine mem_ext fun v => ?_
    simp only [kpair, mem_insert, mem_singleton_iff]
    exact ⟨h3 v, by rintro (rfl | rfl) <;> assumption⟩
  · rintro rfl
    simp [kpair]

/-- 引理 27.3 第 1 条所用：在 `𝗭𝗙` 的模型中 `memTripleB` 说 `((m, n), k) ∈ a`。 -/
@[simp] lemma eval_memTripleB (a m n k : V) :
    V ⊧/![a, m, n, k] memTripleB ↔ ⟨⟨m, n⟩ₖ, k⟩ₖ ∈ a := by
  simp [memTripleB]
  exact fun _ => ⟨{⟨m, n⟩ₖ}, by simp [kpair], by simp⟩

/-- 引理 27.3 第 1 条所用：在 `𝗭𝗙` 的模型中 `isBinOpB` 说 `IsBinOp a w`。 -/
@[simp] lemma eval_isBinOpB (a w : V) :
    V ⊧/![a, w] isBinOpB ↔ (∀ z ∈ a, ∃ m ∈ w, ∃ n ∈ w, ∃ k ∈ w, z = ⟨⟨m, n⟩ₖ, k⟩ₖ) ∧
      ∀ m ∈ w, ∀ n ∈ w, ∃ k ∈ w, ⟨⟨m, n⟩ₖ, k⟩ₖ ∈ a ∧ ∀ k' ∈ w, ⟨⟨m, n⟩ₖ, k'⟩ₖ ∈ a → k' = k := by
  simp [isBinOpB]
  intro _
  refine forall₂_congr fun z _ => ⟨?_, ?_⟩
  · rintro ⟨u, _, m, n, _, hm, hn, k, hk, rfl⟩
    exact ⟨m, hm, n, hn, k, hk, rfl⟩
  · rintro ⟨m, hm, n, hn, k, hk, rfl⟩
    exact ⟨{⟨m, n⟩ₖ}, by simp [kpair], m, n, by simp, hm, hn, k, hk, rfl⟩

/-- 引理 27.3 第 1 条：在 `𝗭𝗙` 的模型中，`θ_ℕ(w)` 说空集属于 `w`，`w` 对后继封闭，`w` 的每个元素或者是
空集，或者是 `w` 中某个元素的后继。 -/
lemma eval_thetaNat (w : V) : V ⊧/![w] thetaNat ↔
    ∅ ∈ w ∧ (∀ x ∈ w, succ x ∈ w) ∧ ∀ x ∈ w, x = ∅ ∨ ∃ y ∈ w, x = succ y := by
  simp [thetaNat]

/-- 引理 27.3 第 2 条的证明：在 `𝗭𝗙` 的模型中，`θ_ℕ(w)` 成立当且仅当 `w = ω`。"仅当"与正文相同：`w` 是
归纳集，所以包含 `ω`；`w \ ω` 如果非空，由正则公理取一个与它不交的元素，导出矛盾。 -/
lemma thetaNat_iff_eq_omega (w : V) : V ⊧/![w] thetaNat ↔ w = ω := by
  rw [eval_thetaNat]
  constructor
  · rintro ⟨h0, hs, hd⟩
    refine subset_antisymm (fun x hx => ?_) (IsInductive.ω_subset ⟨h0, hs⟩)
    by_contra hxω
    have : IsNonempty (w \ ω) := ⟨⟨x, mem_sdiff_iff.2 ⟨hx, hxω⟩⟩⟩
    obtain ⟨m, hm, hmin⟩ := foundation (w \ ω)
    rw [mem_sdiff_iff] at hm
    rcases hd m hm.1 with rfl | ⟨y, hy, rfl⟩
    · exact hm.2 empty_mem_ω
    · have hyω : y ∈ (ω : V) := by
        by_contra hyω
        exact hmin y (mem_sdiff_iff.2 ⟨hy, hyω⟩) (mem_succ_self y)
      exact hm.2 (ω_succ_closed hyω)
  · rintro rfl
    refine ⟨empty_mem_ω, fun x hx => ω_succ_closed hx, ?_⟩
    refine naturalNumber_induction (fun x => x = ∅ ∨ ∃ y ∈ (ω : V), x = succ y) (by definability)
      (Or.inl rfl) ?_
    intro x hx _
    exact Or.inr ⟨x, hx, rfl⟩

end model

/-- 引理 27.3 第 2 条的证明所用：Foundation 的自然数递归中加法的蓝图，参数 `m`，起始值 `m`，每一步取后继。 -/
def addBP : NaturalNumberRec.Blueprint 1 where
  zero := “z m. z = m”
  succ := “u z i m. !succ.dfn u z”

/-- 引理 27.3 第 2 条的证明所用：`z = m + n` 写成公式，即加法的递归在 `n` 处的值。 -/
def add.dfn : SetTheorySemisentence 3 := “z m n. !addBP.resultDef z n m”

/-- 引理 27.3 第 2 条（第 0.4 节）：`h` 是从 `N` 到 `N` 的函数，`h(0) = m`，对 `N` 的每个 `j` 有 `h(S(j)) = S(h(j))`，写成公式。 -/
def IsAddFun.dfn : SetTheorySemisentence 3 :=
  “h m N. !AC.Sec04.IsFunctionFromTo.dfn h N N ∧ (∀ e, !isEmpty e → ∃ t, !kpair.dfn t e m ∧ t ∈ h) ∧
    ∀ j ∈ N, ∀ y, (∃ t, !kpair.dfn t j y ∧ t ∈ h) →
      ∀ j' y', !succ.dfn j' j → !succ.dfn y' y → ∃ t, !kpair.dfn t j' y' ∧ t ∈ h”

/-- 引理 27.3 第 2 条（第 0.4 节）：`a` 是 `N` 上的加法，即 `a` 的元素恰是满足下面条件的 `((m, n), k)`，`m, n, k ∈ N`：有 `IsAddFun.dfn h m N` 的 `h` 使 `h(n) = k`。 -/
def IsNatAdd.dfn : SetTheorySemisentence 2 :=
  “a N. ∀ z, z ∈ a ↔ ∃ m ∈ N, ∃ n ∈ N, ∃ k ∈ N, (∃ q, !kpair.dfn q m n ∧ !kpair.dfn z q k) ∧
    ∃ h, !IsAddFun.dfn h m N ∧ ∃ t, !kpair.dfn t n k ∧ t ∈ h”

/-- 引理 27.3 第 2 条（第 0.4 节）：`h` 是从 `N` 到 `N` 的函数，`h(0) = 0`，对 `N` 的每个 `j` 有 `h(S(j)) = h(j) + m`，其中的加法是 `a`，写成公式。 -/
def IsMulFun.dfn : SetTheorySemisentence 4 :=
  “h m a N. !AC.Sec04.IsFunctionFromTo.dfn h N N ∧ (∀ e, !isEmpty e → ∃ t, !kpair.dfn t e e ∧ t ∈ h) ∧
    ∀ j ∈ N, ∀ y y', (∃ t, !kpair.dfn t j y ∧ t ∈ h) → (∃ q t, !kpair.dfn q y m ∧ !kpair.dfn t q y' ∧ t ∈ a) →
      ∀ j', !succ.dfn j' j → ∃ t, !kpair.dfn t j' y' ∧ t ∈ h”

/-- 引理 27.3 第 2 条（第 0.4 节）：`p` 是 `N` 上的乘法，加法是 `a`：`p` 的元素恰是满足下面条件的 `((m, n), k)`：有 `IsMulFun.dfn h m a N` 的 `h` 使 `h(n) = k`。 -/
def IsNatMul.dfn : SetTheorySemisentence 3 :=
  “p a N. ∀ z, z ∈ p ↔ ∃ m ∈ N, ∃ n ∈ N, ∃ k ∈ N, (∃ q, !kpair.dfn q m n ∧ !kpair.dfn z q k) ∧
    ∃ h, !IsMulFun.dfn h m a N ∧ ∃ t, !kpair.dfn t n k ∧ t ∈ h”

/-- 引理 27.3 第 2 条的证明所用：乘法的蓝图，参数 `m`，起始值 `∅`，每一步加 `m`。 -/
def mulBP : NaturalNumberRec.Blueprint 1 where
  zero := “z m. !isEmpty z”
  succ := “u z i m. !add.dfn u z m”

/-- 引理 27.3 第 2 条的证明所用：`z = m · n` 写成公式。 -/
def mul.dfn : SetTheorySemisentence 3 := “z m n. !mulBP.resultDef z n m”

section arith

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- 引理 27.3 第 2 条的证明所用：加法的蓝图在模型中的解释。 -/
noncomputable def addC : NaturalNumberRec.Construction V addBP where
  zero v := v 0
  succ _ _ z := succ z
  zero_defined := ⟨fun v => by simp [addBP]⟩
  succ_defined := ⟨fun v => by simp [addBP]⟩

/-- 引理 27.3 第 2 条的证明所用：模型中的加法 `m + n`，由 Foundation 的自然数递归给出。 -/
noncomputable def add (m n : V) : V := addC.result ![m] n

/-- 引理 27.3 第 2 条的证明所用：公式 `add.dfn` 在模型中定义 `add`。 -/
instance add.defined : ℒₛₑₜ-function₂[V] add via add.dfn := ⟨fun v => by
  have h := (addC (V := V)).result_defined.iff ![v 0, v 2, v 1]
  have h1 : (![v 1] : Fin 1 → V) = fun _ => v 1 := by
    funext i; simp
  simp [add.dfn, add, h1] at h ⊢
  exact h⟩

/-- 引理 27.3 第 2 条的证明所用：`add` 可定义。 -/
instance add.definable : ℒₛₑₜ-function₂[V] add := add.defined.to_definable

/-- 引理 27.3 第 2 条的证明所用：`m + 0 = m`。 -/
@[simp] lemma add_empty (m : V) : add m ∅ = m :=
  (addC (V := V)).result_zero ![m]

/-- 引理 27.3 第 2 条的证明所用：`m + S(n) = S(m + n)`。 -/
lemma add_succ (m : V) {n : V} (hn : n ∈ (ω : V)) : add m (succ n) = succ (add m n) :=
  (addC (V := V)).result_succ ![m] hn

/-- 引理 27.3 第 2 条的证明所用：自然数的和是自然数，对 `n` 归纳。 -/
lemma add_mem_omega {m : V} (hm : m ∈ (ω : V)) : ∀ n ∈ (ω : V), add m n ∈ (ω : V) := by
  refine naturalNumber_induction (fun n => add m n ∈ (ω : V)) (by definability) ?_ ?_
  · show add m ∅ ∈ (ω : V)
    rw [add_empty]; exact hm
  · intro n hn ih
    rw [add_succ m hn]
    exact ω_succ_closed ih

/-- 引理 27.3 所用：模型中 `isBinOpB` 所说的条件。 -/
def IsBinOp (a w : V) : Prop :=
  (∀ z ∈ a, ∃ m ∈ w, ∃ n ∈ w, ∃ k ∈ w, z = ⟨⟨m, n⟩ₖ, k⟩ₖ) ∧
    ∀ m ∈ w, ∀ n ∈ w, ∃ k ∈ w, ⟨⟨m, n⟩ₖ, k⟩ₖ ∈ a ∧ ∀ k' ∈ w, ⟨⟨m, n⟩ₖ, k'⟩ₖ ∈ a → k' = k

/-- 引理 27.3 第 1 条所用：在 `𝗭𝗙` 的模型中 `θ_+(a, w)` 所说的条件，函数写成 `IsBinOp`。 -/
lemma eval_thetaAdd' (a w : V) :
    V ⊧/![a, w] thetaAdd ↔ IsBinOp a w ∧ (∀ m ∈ w, ∅ ∈ w ∧ ⟨⟨m, ∅⟩ₖ, m⟩ₖ ∈ a) ∧
      ∀ m ∈ w, ∀ n ∈ w, ∀ k ∈ w, ⟨⟨m, n⟩ₖ, k⟩ₖ ∈ a →
        succ n ∈ w ∧ succ k ∈ w ∧ ⟨⟨m, succ n⟩ₖ, succ k⟩ₖ ∈ a := by
  simp [thetaAdd, IsBinOp]

/-- 引理 27.3 第 1 条所用：在 `𝗭𝗙` 的模型中 `θ_×(p, a, w)` 所说的条件，函数写成 `IsBinOp`。 -/
lemma eval_thetaMul' (p a w : V) :
    V ⊧/![p, a, w] thetaMul ↔ IsBinOp p w ∧ (∀ m ∈ w, ∅ ∈ w ∧ ⟨⟨m, ∅⟩ₖ, ∅⟩ₖ ∈ p) ∧
      ∀ m ∈ w, ∀ n ∈ w, ∀ k ∈ w, ⟨⟨m, n⟩ₖ, k⟩ₖ ∈ p →
        succ n ∈ w ∧ ∃ j ∈ w, ⟨⟨k, m⟩ₖ, j⟩ₖ ∈ a ∧ ⟨⟨m, succ n⟩ₖ, j⟩ₖ ∈ p := by
  simp [thetaMul, IsBinOp]

/-- 引理 27.3 第 1 条所用：`IsBinOp a w` 就是第 0.4 节的"`a` 是从 `w × w` 到 `w` 的函数"。 -/
lemma isBinOp_iff (a w : V) : IsBinOp a w ↔ AC.Sec04.IsFunctionFromTo a (w ×ˢ w) w := by
  constructor
  · rintro ⟨htri, hfun⟩
    refine ⟨fun z hz => ?_, fun x hx => ?_⟩
    · obtain ⟨m, hm, n, hn, k, hk, rfl⟩ := htri z hz
      exact ⟨⟨m, n⟩ₖ, kpair_mem_iff.2 ⟨hm, hn⟩, k, hk, rfl⟩
    · obtain ⟨m, hm, n, hn, rfl⟩ := mem_prod_iff.1 hx
      obtain ⟨k, hk, hmnk, huniq⟩ := hfun m hm n hn
      refine ⟨k, hmnk, fun k' hk' => huniq k' ?_ hk'⟩
      obtain ⟨m', _, n', _, k'', hk'', he⟩ := htri _ hk'
      obtain ⟨-, rfl⟩ := kpair_iff.1 he
      exact hk''
  · rintro ⟨htri, hfun⟩
    refine ⟨fun z hz => ?_, fun m hm n hn => ?_⟩
    · obtain ⟨x, hx, k, hk, rfl⟩ := htri z hz
      obtain ⟨m, hm, n, hn, rfl⟩ := mem_prod_iff.1 hx
      exact ⟨m, hm, n, hn, k, hk, rfl⟩
    · obtain ⟨k, hmnk, huniq⟩ := hfun ⟨m, n⟩ₖ (kpair_mem_iff.2 ⟨hm, hn⟩)
      obtain ⟨x, _, k', hk', he⟩ := htri _ hmnk
      obtain ⟨-, rfl⟩ := kpair_iff.1 he
      exact ⟨k, hk', hmnk, fun k'' _ hk'' => huniq k'' hk''⟩

/-- 引理 27.3 第 1 条：在 `𝗭𝗙` 的模型中，`θ_+(a, w)` 说 `a` 是从 `w × w` 到 `w` 的函数，`0 ∈ w`，
`a(m, 0) = m`，并且 `S(n)`、`S(a(m, n))` 属于 `w`，`a(m, S(n)) = S(a(m, n))`。 -/
lemma eval_thetaAdd (a w : V) :
    V ⊧/![a, w] thetaAdd ↔ AC.Sec04.IsFunctionFromTo a (w ×ˢ w) w ∧
      (∀ m ∈ w, ∅ ∈ w ∧ ⟨⟨m, ∅⟩ₖ, m⟩ₖ ∈ a) ∧
      ∀ m ∈ w, ∀ n ∈ w, ∀ k ∈ w, ⟨⟨m, n⟩ₖ, k⟩ₖ ∈ a →
        succ n ∈ w ∧ succ k ∈ w ∧ ⟨⟨m, succ n⟩ₖ, succ k⟩ₖ ∈ a := by
  rw [eval_thetaAdd', isBinOp_iff]

/-- 引理 27.3 第 1 条：在 `𝗭𝗙` 的模型中，`θ_×(p, a, w)` 说 `p` 是从 `w × w` 到 `w` 的函数，`0 ∈ w`，
`p(m, 0) = 0`，并且 `S(n)` 属于 `w`，有 `j ∈ w` 使 `((p(m, n), m), j) ∈ a` 并且 `p(m, S(n)) = j`。 -/
lemma eval_thetaMul (p a w : V) :
    V ⊧/![p, a, w] thetaMul ↔ AC.Sec04.IsFunctionFromTo p (w ×ˢ w) w ∧
      (∀ m ∈ w, ∅ ∈ w ∧ ⟨⟨m, ∅⟩ₖ, ∅⟩ₖ ∈ p) ∧
      ∀ m ∈ w, ∀ n ∈ w, ∀ k ∈ w, ⟨⟨m, n⟩ₖ, k⟩ₖ ∈ p →
        succ n ∈ w ∧ ∃ j ∈ w, ⟨⟨k, m⟩ₖ, j⟩ₖ ∈ a ∧ ⟨⟨m, succ n⟩ₖ, j⟩ₖ ∈ p := by
  rw [eval_thetaMul', isBinOp_iff]

/-- 引理 27.3 第 2 条的证明所用：乘法的蓝图在模型中的解释。 -/
noncomputable def mulC : NaturalNumberRec.Construction V mulBP where
  zero _ := ∅
  succ v _ z := add z (v 0)
  zero_defined := ⟨fun v => by simp [mulBP]⟩
  succ_defined := ⟨fun v => by simp [mulBP]⟩

/-- 引理 27.3 第 2 条的证明所用：模型中的乘法 `m · n`。 -/
noncomputable def mul (m n : V) : V := mulC.result ![m] n

/-- 引理 27.3 第 2 条的证明所用：公式 `mul.dfn` 在模型中定义 `mul`。 -/
instance mul.defined : ℒₛₑₜ-function₂[V] mul via mul.dfn := ⟨fun v => by
  have h := (mulC (V := V)).result_defined.iff ![v 0, v 2, v 1]
  have h1 : (![v 1] : Fin 1 → V) = fun _ => v 1 := by
    funext i; simp
  simp [mul.dfn, mul, h1] at h ⊢
  exact h⟩

/-- 引理 27.3 第 2 条的证明所用：`mul` 可定义。 -/
instance mul.definable : ℒₛₑₜ-function₂[V] mul := mul.defined.to_definable

/-- 引理 27.3 第 2 条的证明所用：`m · 0 = 0`。 -/
@[simp] lemma mul_empty (m : V) : mul m ∅ = ∅ :=
  (mulC (V := V)).result_zero ![m]

/-- 引理 27.3 第 2 条的证明所用：`m · S(n) = m · n + m`。 -/
lemma mul_succ (m : V) {n : V} (hn : n ∈ (ω : V)) : mul m (succ n) = add (mul m n) m :=
  (mulC (V := V)).result_succ ![m] hn

/-- 引理 27.3 第 2 条的证明所用：自然数的积是自然数，对 `n` 归纳。 -/
lemma mul_mem_omega {m : V} (hm : m ∈ (ω : V)) : ∀ n ∈ (ω : V), mul m n ∈ (ω : V) := by
  refine naturalNumber_induction (fun n => mul m n ∈ (ω : V)) (by definability) ?_ ?_
  · show mul m ∅ ∈ (ω : V)
    rw [mul_empty]; exact empty_mem_ω
  · intro n hn ih
    rw [mul_succ m hn]
    exact add_mem_omega ih m hm

/-- 引理 27.3 第 2 条的证明所用：`a` 是 `add` 在 `ω` 上的图像。 -/
def IsAddGraph (a : V) : Prop := ∀ z, z ∈ a ↔ ∃ m ∈ (ω : V), ∃ n ∈ (ω : V), z = ⟨⟨m, n⟩ₖ, add m n⟩ₖ

/-- 引理 27.3 第 2 条的证明所用：`p` 是 `mul` 在 `ω` 上的图像。 -/
def IsMulGraph (p : V) : Prop := ∀ z, z ∈ p ↔ ∃ m ∈ (ω : V), ∃ n ∈ (ω : V), z = ⟨⟨m, n⟩ₖ, mul m n⟩ₖ

/-- 引理 27.3 第 2 条的证明所用：`((m, n), k)` 属于 `add` 的图像当且仅当 `m, n ∈ ω`，`k = m + n`。 -/
lemma IsAddGraph.kpair_mem {a : V} (ha : IsAddGraph a) {m n k : V} :
    ⟨⟨m, n⟩ₖ, k⟩ₖ ∈ a ↔ m ∈ (ω : V) ∧ n ∈ (ω : V) ∧ k = add m n := by
  rw [ha]
  constructor
  · rintro ⟨m', hm, n', hn, h⟩
    simp only [kpair_iff] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨hm, hn, rfl⟩
  · rintro ⟨hm, hn, rfl⟩
    exact ⟨m, hm, n, hn, rfl⟩

/-- 引理 27.3 第 2 条的证明所用：`((m, n), k)` 属于 `mul` 的图像当且仅当 `m, n ∈ ω`，`k = m · n`。 -/
lemma IsMulGraph.kpair_mem {p : V} (hp : IsMulGraph p) {m n k : V} :
    ⟨⟨m, n⟩ₖ, k⟩ₖ ∈ p ↔ m ∈ (ω : V) ∧ n ∈ (ω : V) ∧ k = mul m n := by
  rw [hp]
  constructor
  · rintro ⟨m', hm, n', hn, h⟩
    simp only [kpair_iff] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨hm, hn, rfl⟩
  · rintro ⟨hm, hn, rfl⟩
    exact ⟨m, hm, n, hn, rfl⟩

/-- 引理 27.3 第 2 条的证明所用：由分离模式，`add` 在 `ω` 上的图像是集合。 -/
lemma exists_addGraph : ∃ a : V, IsAddGraph a := by
  obtain ⟨a, ha⟩ := separation_exists (((ω : V) ×ˢ ω) ×ˢ ω)
    (fun z => ∃ m n, z = ⟨⟨m, n⟩ₖ, add m n⟩ₖ) (by definability)
  refine ⟨a, fun z => (ha z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hz, m, n, rfl⟩
    simp only [kpair_mem_iff] at hz
    exact ⟨m, hz.1.1, n, hz.1.2, rfl⟩
  · rintro ⟨m, hm, n, hn, rfl⟩
    exact ⟨by simp [hm, hn, add_mem_omega hm n hn], m, n, rfl⟩

/-- 引理 27.3 第 2 条的证明所用：由分离模式，`mul` 在 `ω` 上的图像是集合。 -/
lemma exists_mulGraph : ∃ p : V, IsMulGraph p := by
  obtain ⟨p, hp⟩ := separation_exists (((ω : V) ×ˢ ω) ×ˢ ω)
    (fun z => ∃ m n, z = ⟨⟨m, n⟩ₖ, mul m n⟩ₖ) (by definability)
  refine ⟨p, fun z => (hp z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨hz, m, n, rfl⟩
    simp only [kpair_mem_iff] at hz
    exact ⟨m, hz.1.1, n, hz.1.2, rfl⟩
  · rintro ⟨m, hm, n, hn, rfl⟩
    exact ⟨by simp [hm, hn, mul_mem_omega hm n hn], m, n, rfl⟩

/-- 引理 27.3 第 2 条的证明：`θ_+(a, ω)` 成立当且仅当 `a` 是 `add` 的图像；"仅当"对 `n` 归纳，与正文相同。 -/
lemma thetaAdd_omega_iff (a : V) : V ⊧/![a, ω] thetaAdd ↔ IsAddGraph a := by
  rw [eval_thetaAdd']
  constructor
  · rintro ⟨⟨htri, hfun⟩, h0, hs⟩
    have hmem : ∀ m ∈ (ω : V), ∀ n ∈ (ω : V), ⟨⟨m, n⟩ₖ, add m n⟩ₖ ∈ a := by
      intro m hm
      refine naturalNumber_induction (fun n => ⟨⟨m, n⟩ₖ, add m n⟩ₖ ∈ a) (by definability) ?_ ?_
      · show ⟨⟨m, ∅⟩ₖ, add m ∅⟩ₖ ∈ a
        rw [add_empty]; exact (h0 m hm).2
      · intro n hn ih
        rw [add_succ m hn]
        exact (hs m hm n hn _ (add_mem_omega hm n hn) ih).2.2
    intro z
    constructor
    · intro hz
      obtain ⟨m, hm, n, hn, k, hk, rfl⟩ := htri z hz
      obtain ⟨k₀, _, _, huniq⟩ := hfun m hm n hn
      have e1 := huniq k hk hz
      have e2 := huniq (add m n) (add_mem_omega hm n hn) (hmem m hm n hn)
      exact ⟨m, hm, n, hn, by rw [e1, ← e2]⟩
    · rintro ⟨m, hm, n, hn, rfl⟩
      exact hmem m hm n hn
  · intro ha
    refine ⟨⟨fun z hz => ?_, fun m hm n hn => ?_⟩, fun m hm => ?_, fun m hm n hn k hk hmnk => ?_⟩
    · obtain ⟨m, hm, n, hn, rfl⟩ := (ha z).1 hz
      exact ⟨m, hm, n, hn, add m n, add_mem_omega hm n hn, rfl⟩
    · exact ⟨add m n, add_mem_omega hm n hn, ha.kpair_mem.2 ⟨hm, hn, rfl⟩,
        fun k' _ hk' => (ha.kpair_mem.1 hk').2.2⟩
    · exact ⟨empty_mem_ω, ha.kpair_mem.2 ⟨hm, empty_mem_ω, (add_empty m).symm⟩⟩
    · obtain ⟨-, -, rfl⟩ := ha.kpair_mem.1 hmnk
      exact ⟨ω_succ_closed hn, ω_succ_closed hk, ha.kpair_mem.2 ⟨hm, ω_succ_closed hn, (add_succ m hn).symm⟩⟩

/-- 引理 27.3 第 2 条的证明：`a` 是加法时，`θ_×(p, a, ω)` 成立当且仅当 `p` 是 `mul` 的图像。 -/
lemma thetaMul_omega_iff {a : V} (ha : IsAddGraph a) (p : V) :
    V ⊧/![p, a, ω] thetaMul ↔ IsMulGraph p := by
  rw [eval_thetaMul']
  constructor
  · rintro ⟨⟨htri, hfun⟩, h0, hs⟩
    have hmem : ∀ m ∈ (ω : V), ∀ n ∈ (ω : V), ⟨⟨m, n⟩ₖ, mul m n⟩ₖ ∈ p := by
      intro m hm
      refine naturalNumber_induction (fun n => ⟨⟨m, n⟩ₖ, mul m n⟩ₖ ∈ p) (by definability) ?_ ?_
      · show ⟨⟨m, ∅⟩ₖ, mul m ∅⟩ₖ ∈ p
        rw [mul_empty]; exact (h0 m hm).2
      · intro n hn ih
        obtain ⟨-, j, -, hj, hp⟩ := hs m hm n hn _ (mul_mem_omega hm n hn) ih
        obtain ⟨-, -, rfl⟩ := ha.kpair_mem.1 hj
        rw [mul_succ m hn]
        exact hp
    intro z
    constructor
    · intro hz
      obtain ⟨m, hm, n, hn, k, hk, rfl⟩ := htri z hz
      obtain ⟨k₀, _, _, huniq⟩ := hfun m hm n hn
      have e1 := huniq k hk hz
      have e2 := huniq (mul m n) (mul_mem_omega hm n hn) (hmem m hm n hn)
      exact ⟨m, hm, n, hn, by rw [e1, ← e2]⟩
    · rintro ⟨m, hm, n, hn, rfl⟩
      exact hmem m hm n hn
  · intro hp
    refine ⟨⟨fun z hz => ?_, fun m hm n hn => ?_⟩, fun m hm => ?_, fun m hm n hn k hk hmnk => ?_⟩
    · obtain ⟨m, hm, n, hn, rfl⟩ := (hp z).1 hz
      exact ⟨m, hm, n, hn, mul m n, mul_mem_omega hm n hn, rfl⟩
    · exact ⟨mul m n, mul_mem_omega hm n hn, hp.kpair_mem.2 ⟨hm, hn, rfl⟩,
        fun k' _ hk' => (hp.kpair_mem.1 hk').2.2⟩
    · exact ⟨empty_mem_ω, hp.kpair_mem.2 ⟨hm, empty_mem_ω, (mul_empty m).symm⟩⟩
    · obtain ⟨-, -, rfl⟩ := hp.kpair_mem.1 hmnk
      refine ⟨ω_succ_closed hn, add (mul m n) m, add_mem_omega hk m hm,
        ha.kpair_mem.2 ⟨hk, hm, rfl⟩, hp.kpair_mem.2 ⟨hm, ω_succ_closed hn, (mul_succ m hn).symm⟩⟩

/-- 引理 27.3 第 2 条（第 0.4 节）：模型中 `IsAddFun.dfn` 所说的条件。 -/
def IsAddFun (h m N : V) : Prop :=
  AC.Sec04.IsFunctionFromTo h N N ∧ ⟨∅, m⟩ₖ ∈ h ∧ ∀ j ∈ N, ∀ y, ⟨j, y⟩ₖ ∈ h → ⟨succ j, succ y⟩ₖ ∈ h

/-- 引理 27.3 第 2 条（第 0.4 节）：模型中 `IsNatAdd.dfn` 所说的条件。 -/
def IsNatAdd (a N : V) : Prop :=
  ∀ z, z ∈ a ↔ ∃ m ∈ N, ∃ n ∈ N, ∃ k ∈ N, z = ⟨⟨m, n⟩ₖ, k⟩ₖ ∧ ∃ h, IsAddFun h m N ∧ ⟨n, k⟩ₖ ∈ h

/-- 引理 27.3 第 2 条（第 0.4 节）：模型中 `IsMulFun.dfn` 所说的条件。 -/
def IsMulFun (h m a N : V) : Prop :=
  AC.Sec04.IsFunctionFromTo h N N ∧ ⟨∅, ∅⟩ₖ ∈ h ∧
    ∀ j ∈ N, ∀ y y', ⟨j, y⟩ₖ ∈ h → ⟨⟨y, m⟩ₖ, y'⟩ₖ ∈ a → ⟨succ j, y'⟩ₖ ∈ h

/-- 引理 27.3 第 2 条（第 0.4 节）：模型中 `IsNatMul.dfn` 所说的条件。 -/
def IsNatMul (p a N : V) : Prop :=
  ∀ z, z ∈ p ↔ ∃ m ∈ N, ∃ n ∈ N, ∃ k ∈ N, z = ⟨⟨m, n⟩ₖ, k⟩ₖ ∧ ∃ h, IsMulFun h m a N ∧ ⟨n, k⟩ₖ ∈ h

/-- 引理 27.3 第 2 条：公式 `IsAddFun.dfn` 在模型中定义 `IsAddFun`。 -/
instance IsAddFun.defined : ℒₛₑₜ-relation₃[V] IsAddFun via IsAddFun.dfn :=
  ⟨fun v => by simp [IsAddFun, IsAddFun.dfn]⟩

/-- 引理 27.3 第 2 条：公式 `IsNatAdd.dfn` 在模型中定义 `IsNatAdd`。 -/
instance IsNatAdd.defined : ℒₛₑₜ-relation[V] IsNatAdd via IsNatAdd.dfn :=
  ⟨fun v => by simp [IsNatAdd, IsNatAdd.dfn]⟩

/-- 引理 27.3 第 2 条：公式 `IsMulFun.dfn` 在模型中定义 `IsMulFun`。 -/
instance IsMulFun.defined : ℒₛₑₜ-relation₄[V] IsMulFun via IsMulFun.dfn :=
  ⟨fun v => by simp [IsMulFun, IsMulFun.dfn]⟩

/-- 引理 27.3 第 2 条：公式 `IsNatMul.dfn` 在模型中定义 `IsNatMul`。 -/
instance IsNatMul.defined : ℒₛₑₜ-relation₃[V] IsNatMul via IsNatMul.dfn :=
  ⟨fun v => by simp [IsNatMul, IsNatMul.dfn]⟩

/-- 引理 27.3 第 2 条的证明所用：第 0.4 节的 `h` 满足 `h(n) = m + n`，对 `n` 归纳。 -/
lemma IsAddFun.mem_iff {h m : V} (hh : IsAddFun h m ω) {n k : V} :
    ⟨n, k⟩ₖ ∈ h ↔ n ∈ (ω : V) ∧ k = add m n := by
  have hall : ∀ n ∈ (ω : V), ⟨n, add m n⟩ₖ ∈ h := by
    refine naturalNumber_induction (fun n => ⟨n, add m n⟩ₖ ∈ h) (by definability) ?_ ?_
    · show ⟨∅, add m ∅⟩ₖ ∈ h
      rw [add_empty]; exact hh.2.1
    · intro n hn ih
      rw [add_succ m hn]
      exact hh.2.2 n hn _ ih
  constructor
  · intro hnk
    obtain ⟨n', hn, k', -, he⟩ := hh.1.1 _ hnk
    obtain ⟨rfl, rfl⟩ := kpair_iff.1 he
    exact ⟨hn, (hh.1.2 n hn).unique hnk (hall n hn)⟩
  · rintro ⟨hn, rfl⟩
    exact hall n hn

/-- 引理 27.3 第 2 条的证明所用：对每个自然数 `m`，第 0.4 节的 `h` 存在。 -/
lemma exists_addFun {m : V} (hm : m ∈ (ω : V)) : ∃ h, IsAddFun h m ω := by
  obtain ⟨h, hh⟩ := separation_exists ((ω : V) ×ˢ ω) (fun q => ∃ j, q = ⟨j, add m j⟩ₖ) (by definability)
  have hmem : ∀ j k, ⟨j, k⟩ₖ ∈ h ↔ j ∈ (ω : V) ∧ k = add m j := by
    intro j k
    rw [hh, kpair_mem_iff]
    constructor
    · rintro ⟨⟨hj, -⟩, j', he⟩
      obtain ⟨rfl, rfl⟩ := kpair_iff.1 he
      exact ⟨hj, rfl⟩
    · rintro ⟨hj, rfl⟩
      exact ⟨⟨hj, add_mem_omega hm j hj⟩, j, rfl⟩
  refine ⟨h, ⟨fun q hq => ?_, fun j hj => ?_⟩, (hmem _ _).2 ⟨empty_mem_ω, (add_empty m).symm⟩,
    fun j hj y hy => ?_⟩
  · obtain ⟨hq, j, rfl⟩ := (hh q).1 hq
    exact ⟨j, ((kpair_mem_iff.1 hq).1), add m j, (kpair_mem_iff.1 hq).2, rfl⟩
  · exact ⟨add m j, (hmem _ _).2 ⟨hj, rfl⟩, fun k hk => ((hmem _ _).1 hk).2⟩
  · obtain ⟨-, rfl⟩ := (hmem _ _).1 hy
    exact (hmem _ _).2 ⟨ω_succ_closed hj, (add_succ m hj).symm⟩

/-- 引理 27.3 第 2 条的证明所用：第 0.4 节的加法就是 `add` 在 `ω` 上的图像。 -/
lemma natAdd_iff (a : V) : IsNatAdd a ω ↔ IsAddGraph a := by
  have key : ∀ z : V, (∃ m ∈ (ω : V), ∃ n ∈ (ω : V), ∃ k ∈ (ω : V), z = ⟨⟨m, n⟩ₖ, k⟩ₖ ∧
      ∃ h, IsAddFun h m ω ∧ ⟨n, k⟩ₖ ∈ h) ↔ ∃ m ∈ (ω : V), ∃ n ∈ (ω : V), z = ⟨⟨m, n⟩ₖ, add m n⟩ₖ := by
    intro z
    constructor
    · rintro ⟨m, hm, n, hn, k, -, rfl, h, hh, hnk⟩
      obtain ⟨-, rfl⟩ := hh.mem_iff.1 hnk
      exact ⟨m, hm, n, hn, rfl⟩
    · rintro ⟨m, hm, n, hn, rfl⟩
      obtain ⟨h, hh⟩ := exists_addFun hm
      exact ⟨m, hm, n, hn, add m n, add_mem_omega hm n hn, rfl, h, hh, hh.mem_iff.2 ⟨hn, rfl⟩⟩
  unfold IsNatAdd IsAddGraph
  exact forall_congr' fun z => iff_congr Iff.rfl (key z)

/-- 引理 27.3 第 2 条的证明所用：第 0.4 节乘法的 `h` 满足 `h(n) = m · n`，对 `n` 归纳。 -/
lemma IsMulFun.mem_iff {h m a : V} (ha : IsAddGraph a) (hm : m ∈ (ω : V)) (hh : IsMulFun h m a ω)
    {n k : V} : ⟨n, k⟩ₖ ∈ h ↔ n ∈ (ω : V) ∧ k = mul m n := by
  have hall : ∀ n ∈ (ω : V), ⟨n, mul m n⟩ₖ ∈ h := by
    refine naturalNumber_induction (fun n => ⟨n, mul m n⟩ₖ ∈ h) (by definability) ?_ ?_
    · show ⟨∅, mul m ∅⟩ₖ ∈ h
      rw [mul_empty]; exact hh.2.1
    · intro n hn ih
      rw [mul_succ m hn]
      exact hh.2.2 n hn _ _ ih (ha.kpair_mem.2 ⟨mul_mem_omega hm n hn, hm, rfl⟩)
  constructor
  · intro hnk
    obtain ⟨n', hn, k', -, he⟩ := hh.1.1 _ hnk
    obtain ⟨rfl, rfl⟩ := kpair_iff.1 he
    exact ⟨hn, (hh.1.2 n hn).unique hnk (hall n hn)⟩
  · rintro ⟨hn, rfl⟩
    exact hall n hn

/-- 引理 27.3 第 2 条的证明所用：对每个自然数 `m`，第 0.4 节乘法的 `h` 存在。 -/
lemma exists_mulFun {a m : V} (ha : IsAddGraph a) (hm : m ∈ (ω : V)) : ∃ h, IsMulFun h m a ω := by
  obtain ⟨h, hh⟩ := separation_exists ((ω : V) ×ˢ ω) (fun q => ∃ j, q = ⟨j, mul m j⟩ₖ) (by definability)
  have hmem : ∀ j k, ⟨j, k⟩ₖ ∈ h ↔ j ∈ (ω : V) ∧ k = mul m j := by
    intro j k
    rw [hh, kpair_mem_iff]
    constructor
    · rintro ⟨⟨hj, -⟩, j', he⟩
      obtain ⟨rfl, rfl⟩ := kpair_iff.1 he
      exact ⟨hj, rfl⟩
    · rintro ⟨hj, rfl⟩
      exact ⟨⟨hj, mul_mem_omega hm j hj⟩, j, rfl⟩
  refine ⟨h, ⟨fun q hq => ?_, fun j hj => ?_⟩, (hmem _ _).2 ⟨empty_mem_ω, (mul_empty m).symm⟩,
    fun j hj y y' hy hy' => ?_⟩
  · obtain ⟨hq, j, rfl⟩ := (hh q).1 hq
    exact ⟨j, ((kpair_mem_iff.1 hq).1), mul m j, (kpair_mem_iff.1 hq).2, rfl⟩
  · exact ⟨mul m j, (hmem _ _).2 ⟨hj, rfl⟩, fun k hk => ((hmem _ _).1 hk).2⟩
  · obtain ⟨-, rfl⟩ := (hmem _ _).1 hy
    obtain ⟨-, -, rfl⟩ := ha.kpair_mem.1 hy'
    exact (hmem _ _).2 ⟨ω_succ_closed hj, (mul_succ m hj).symm⟩

/-- 引理 27.3 第 2 条的证明所用：第 0.4 节的乘法就是 `mul` 在 `ω` 上的图像。 -/
lemma natMul_iff {a : V} (ha : IsAddGraph a) (p : V) : IsNatMul p a ω ↔ IsMulGraph p := by
  have key : ∀ z : V, (∃ m ∈ (ω : V), ∃ n ∈ (ω : V), ∃ k ∈ (ω : V), z = ⟨⟨m, n⟩ₖ, k⟩ₖ ∧
      ∃ h, IsMulFun h m a ω ∧ ⟨n, k⟩ₖ ∈ h) ↔ ∃ m ∈ (ω : V), ∃ n ∈ (ω : V), z = ⟨⟨m, n⟩ₖ, mul m n⟩ₖ := by
    intro z
    constructor
    · rintro ⟨m, hm, n, hn, k, -, rfl, h, hh, hnk⟩
      obtain ⟨-, rfl⟩ := (hh.mem_iff ha hm).1 hnk
      exact ⟨m, hm, n, hn, rfl⟩
    · rintro ⟨m, hm, n, hn, rfl⟩
      obtain ⟨h, hh⟩ := exists_mulFun ha hm
      exact ⟨m, hm, n, hn, mul m n, mul_mem_omega hm n hn, rfl, h, hh, (hh.mem_iff ha hm).2 ⟨hn, rfl⟩⟩
  unfold IsNatMul IsMulGraph
  exact forall_congr' fun z => iff_congr Iff.rfl (key z)

/-- 引理 27.3 第 2 条的证明所用：最小的归纳集就是 Foundation 的 `ω`。引用第 0.4 节的
`AC.Sec04.isLeastInductive_iff`。 -/
lemma isLeastInductive_iff (N : V) : AC.Sec04.IsLeastInductive N ↔ N = ω :=
  AC.Sec04.isLeastInductive_iff N

/-- 引理 27.3 第 2 条的证明所用：两个 `add` 的图像由外延公理相等。 -/
lemma IsAddGraph.eq {a a' : V} (ha : IsAddGraph a) (ha' : IsAddGraph a') : a' = a :=
  mem_ext fun z => (ha' z).trans (ha z).symm

/-- 引理 27.3 第 2 条的证明所用：两个 `mul` 的图像由外延公理相等。 -/
lemma IsMulGraph.eq {p p' : V} (hp : IsMulGraph p) (hp' : IsMulGraph p') : p' = p :=
  mem_ext fun z => (hp' z).trans (hp z).symm

end arith

/-- 引理 27.3 第 2 条：`𝗭𝗙` 证明 `θ_ℕ(w)` 成立当且仅当 `w` 是最小的归纳集，即恰有一个 `w` 使 `θ_ℕ(w)`，它是 `ℕ`。 -/
theorem thetaNat_iff_nat :
    𝗭𝗙 ⊢ (“∀ w, !thetaNat w ↔ !AC.Sec04.IsLeastInductive.dfn w” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, thetaNat_iff_eq_omega, isLeastInductive_iff]

/-- 引理 27.3 第 2 条：`𝗭𝗙` 证明对 `ℕ` 有第 0.4 节的加法 `a`，并且 `θ_+(a', ℕ)` 恰对 `a' = a` 成立。 -/
theorem thetaAdd_unique :
    𝗭𝗙 ⊢ (“∀ N, !AC.Sec04.IsLeastInductive.dfn N →
      ∃ a, !IsNatAdd.dfn a N ∧ ∀ a', !thetaAdd a' N ↔ a' = a” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, isLeastInductive_iff]
  obtain ⟨a, ha⟩ := exists_addGraph (V := V)
  exact ⟨a, (natAdd_iff a).2 ha, fun a' =>
    (thetaAdd_omega_iff a').trans ⟨fun h' => ha.eq h', by rintro rfl; exact ha⟩⟩

/-- 引理 27.3 第 2 条：`𝗭𝗙` 证明对 `ℕ` 和它的加法 `a` 有第 0.4 节的乘法 `p`，并且 `θ_×(p', a, ℕ)` 恰对 `p' = p` 成立。 -/
theorem thetaMul_unique :
    𝗭𝗙 ⊢ (“∀ N a, !AC.Sec04.IsLeastInductive.dfn N → !IsNatAdd.dfn a N →
      ∃ p, !IsNatMul.dfn p a N ∧ ∀ p', !thetaMul p' a N ↔ p' = p” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, isLeastInductive_iff]
  rintro N a rfl ha
  rw [natAdd_iff] at ha
  obtain ⟨p, hp⟩ := exists_mulGraph (V := V)
  exact ⟨p, (natMul_iff ha p).2 hp, fun p' =>
    (thetaMul_omega_iff ha p').trans ⟨fun h' => hp.eq h', by rintro rfl; exact hp⟩⟩

end AC.Ch27
