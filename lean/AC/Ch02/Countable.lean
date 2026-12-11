import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Logic.Equiv.List
import AC.Defs
import AC.Sec05

/-!
# 可数多个可数集的并集（第 2 章 2.1 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

集合 `A n` 是同一个类型 `α` 的子集，可数是第 0.5 节的 `AC.Sec05.IsCountable`。

* 定理 2.1：可数选择公理是显式假设 `hCC`，证明按正文：对单射组成的集合族用一次可数选择，
  再用定理 0.5.6。
* 命题 2.1：按正文，取 `f` 值较小的元素。
* 定理 2.2：按正文的两条规则，取 `c` 值最小的多项式，按大小给根编号。
-/

namespace AC.Ch02

universe u

/-- 定理 2.1（可数多个可数集的并集可数）：设可数选择公理成立，`A n` 都可数，
则 `⋃ n, A n` 可数。 -/
theorem iUnion_isCountable (hCC : CountableChoice.{u}) {α : Type u} (A : ℕ → Set α)
    (hA : ∀ n, Sec05.IsCountable (A n)) : Sec05.IsCountable (⋃ n, A n) := by
  classical
  -- `E n`：在 `A n` 上为单射的函数 `α → ℕ`，它们限制在 `A n` 上就是从 `A n` 到 `ℕ` 的单射。
  let E : ℕ → Set (α → ℕ) := fun n => {f | Set.InjOn f (A n)}
  -- 由定理 0.5.5，`A n` 有到 `ℕ` 的单射 `g`；在 `A n` 之外取值 `0`，得到 `E n` 的元素。
  have hE : ∀ n, (E n).Nonempty := by
    intro n
    obtain ⟨g⟩ := (Sec05.isCountable_iff_embedding _).1 (hA n)
    refine ⟨fun x => if hx : x ∈ A n then g ⟨x, hx⟩ else 0, ?_⟩
    intro x hx y hy hxy
    simp only [hx, hy, dite_true] at hxy
    exact congrArg Subtype.val (g.injective hxy)
  -- 选择只出现在这一步：由可数选择公理，`(E n)` 有选择函数 `n ↦ f n`。
  obtain ⟨f, hf⟩ := hCC E hE
  -- `f n` 限制在 `A n` 上是一族单射，由定理 0.5.6，并集可数。
  exact Sec05.isCountable_iUnion A (fun n x => f n x) fun n x y hxy =>
    Subtype.ext (hf n x.2 y.2 hxy)

/-- 命题 2.1（二元集的可数并）：`P n` 都恰有两个元素（与 `Fin 2` 等势），`⋃ n, P n` 可数，
则 `(P n)` 有选择函数：`c n` 是 `P n` 中被单射 `f` 送到较小的值的那个元素。 -/
theorem choice_of_pairs_of_isCountable {α : Type u} (P : ℕ → Set α)
    (hP : ∀ n, Nonempty (P n ≃ Fin 2)) (hU : Sec05.IsCountable (⋃ n, P n)) :
    ∃ c : ℕ → α, ∀ n, c n ∈ P n := by
  obtain ⟨f⟩ := (Sec05.isCountable_iff_embedding _).1 hU
  -- `g n y` 是 `P n` 的元素 `y` 的 `f` 值。
  let g : ∀ n, P n → ℕ := fun n y => f ⟨y, Set.mem_iUnion.2 ⟨n, y.2⟩⟩
  -- `P n` 中 `f` 值较小的元素存在：`P n` 只有两个元素，比较它们的 `f` 值。
  have hmin : ∀ n, ∃ x : P n, ∀ y : P n, g n x ≤ g n y := by
    intro n
    obtain ⟨e⟩ := hP n
    have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    have hab : ∀ y : P n, y = e.symm 0 ∨ y = e.symm 1 := by
      intro y
      rcases h01 (e y) with h | h
      · exact Or.inl (e.symm_apply_eq.2 h.symm).symm
      · exact Or.inr (e.symm_apply_eq.2 h.symm).symm
    rcases le_total (g n (e.symm 0)) (g n (e.symm 1)) with h | h
    · exact ⟨e.symm 0, fun y => by rcases hab y with rfl | rfl <;> simp [h]⟩
    · exact ⟨e.symm 1, fun y => by rcases hab y with rfl | rfl <;> simp [h]⟩
  -- `c n` 是这个元素。`f` 是单射，这个元素唯一，在 ZF 中 `c` 由公式确定；
  -- Lean 中把它取成函数用 `Exists.choose`（即 `Classical.choice`）。
  exact ⟨fun n => ((hmin n).choose : α), fun n => ((hmin n).choose).2⟩

open Polynomial

/-- 定理 2.2 的证明中的单射 `c`：把整数系数多项式写成系数的有限序列 `(a_0, …, a_d)`，
再用 Mathlib 的 `Encodable.encode` 把有限序列单射到 `ℕ`。 -/
noncomputable def polyCode (p : ℤ[X]) : ℕ :=
  Encodable.encode ((List.range (p.natDegree + 1)).map p.coeff)

/-- 定理 2.2 的证明：`c` 是单射。有限序列确定次数和每个系数。 -/
theorem polyCode_injective : Function.Injective polyCode := by
  intro p q h
  have hl : (List.range (p.natDegree + 1)).map p.coeff =
      (List.range (q.natDegree + 1)).map q.coeff := Encodable.encode_injective h
  have hd : p.natDegree = q.natDegree := by
    have := congrArg List.length hl
    simpa using this
  ext i
  by_cases hi : i ≤ p.natDegree
  · have := congrArg (fun l => l[i]?) hl
    simp only [List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hi),
      List.getElem?_range (Nat.lt_succ_of_le (hd ▸ hi)), Option.map_some] at this
    exact Option.some_injective _ this
  · have hi' := not_le.1 hi
    rw [coeff_eq_zero_of_natDegree_lt hi', coeff_eq_zero_of_natDegree_lt (hd ▸ hi')]

/-- 定理 2.2 的证明：`a < b`，`a` 是非零多项式 `p` 的根，则 `p` 的小于 `a` 的实根
比小于 `b` 的实根少。 -/
theorem card_roots_lt_lt {p : ℤ[X]} (hp : p ≠ 0) {a b : ℝ} (ha : aeval a p = 0) (hab : a < b) :
    ((p.aroots ℝ).toFinset.filter (· < a)).card <
      ((p.aroots ℝ).toFinset.filter (· < b)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨a, ?_, ?_⟩
    · rw [Finset.mem_filter, Multiset.mem_toFinset, mem_aroots]
      exact ⟨⟨hp, ha⟩, hab⟩
    · simp
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans hab⟩

/-- 定理 2.2（实代数数可数）：整数系数、不恒为零的多项式的实根组成的集合可数。
`F α = J(c(P α), R α)`：`P α` 是以 `α` 为根的多项式中 `c` 值最小的那个，
`R α` 是 `P α` 的小于 `α` 的实根的个数。 -/
theorem algebraic_isCountable : Sec05.IsCountable {x : ℝ | IsAlgebraic ℤ x} := by
  classical
  have hex : ∀ α : {x : ℝ | IsAlgebraic ℤ x},
      ∃ k, ∃ p : ℤ[X], p ≠ 0 ∧ aeval (α : ℝ) p = 0 ∧ polyCode p = k := by
    rintro ⟨α, p, hp, hpa⟩
    exact ⟨_, p, hp, hpa, rfl⟩
  -- `k α`：以 `α` 为根的多项式的 `c` 值中最小的一个（`Nat.find`）。
  let k := fun α => Nat.find (hex α)
  -- `P α`：`c` 值为 `k α` 的多项式。`c` 是单射，它唯一；Lean 用 `Exists.choose` 取出它。
  have hP := fun α => Nat.find_spec (hex α)
  let P := fun α => (hP α).choose
  have hPspec : ∀ α, P α ≠ 0 ∧ aeval (α : ℝ) (P α) = 0 ∧ polyCode (P α) = k α :=
    fun α => (hP α).choose_spec
  -- `R α`：`P α` 的实根中小于 `α` 的个数。
  let R := fun α : {x : ℝ | IsAlgebraic ℤ x} =>
    (((P α).aroots ℝ).toFinset.filter (· < (α : ℝ))).card
  -- `F α = J(k α, R α)` 是单射，由定理 0.5.5，实代数数可数。
  refine (Sec05.isCountable_iff_embedding _).2 ⟨⟨fun α => Sec05.J (k α) (R α), ?_⟩⟩
  intro α β hF
  obtain ⟨hk, hR⟩ := Sec05.J_injective hF
  have hPeq : P α = P β :=
    polyCode_injective (by rw [(hPspec α).2.2, (hPspec β).2.2]; exact hk)
  -- `α < β` 时 `R β ≥ R α + 1`，反之亦然，都与 `R α = R β` 矛盾。
  rcases lt_trichotomy (α : ℝ) β with h | h | h
  · have := card_roots_lt_lt (hPspec α).1 (hPspec α).2.1 h
    simp only [R] at hR
    rw [hPeq] at this hR
    omega
  · exact Subtype.ext h
  · have := card_roots_lt_lt (hPspec β).1 (hPspec β).2.1 h
    simp only [R] at hR
    rw [hPeq] at hR
    omega

end AC.Ch02
