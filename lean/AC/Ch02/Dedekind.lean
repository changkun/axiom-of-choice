import Mathlib.Logic.Function.Iterate
import AC.Defs
import AC.Sec05

/-!
# Dedekind 的无穷（第 2 章 2.3 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

集合写成类型 `X`，`|ℕ| ≤ |X|` 写成 `Nonempty (ℕ ↪ X)`，有限集是 Mathlib 的 `Finite X`
（与某个 `Fin n` 等势，即定义 0.5.2），`S(n) = {0, …, n}` 写成 `Fin (n + 1)`。

* 定理 2.7、推论 2.1、引理 2.1：按正文的证明。
* 定理 2.8、推论 2.2：可数选择公理是显式假设 `hCC`，证明按正文。
-/

namespace AC.Ch02

universe u

/-- 定义 2.2（Dedekind 无穷）：`X` 与它的某个不等于 `X` 的子集 `Y` 等势。 -/
def DedekindInfinite (X : Type u) : Prop := ∃ Y : Set X, Y ≠ Set.univ ∧ Nonempty (X ≃ Y)

/-- 定义 2.2（Dedekind 有限）：不是 Dedekind 无穷的。 -/
def DedekindFinite (X : Type u) : Prop := ¬ DedekindInfinite X

/-- 定义 2.2 之后的说明：`X` 是 Dedekind 无穷的，当且仅当有从 `X` 到 `X` 的单射不是满射。 -/
theorem dedekindInfinite_iff_injective (X : Type u) :
    DedekindInfinite X ↔ ∃ h : X → X, Function.Injective h ∧ ¬ Function.Surjective h := by
  constructor
  · -- `X` 与 `Y ≠ X` 之间的双射，看作从 `X` 到 `X` 的映射，是单射而不是满射。
    rintro ⟨Y, hY, ⟨e⟩⟩
    obtain ⟨x, hx⟩ : ∃ x, x ∉ Y := by
      by_contra hall
      push Not at hall
      exact hY (Set.eq_univ_of_forall hall)
    refine ⟨fun z => (e z : X), fun a b h => e.injective (Subtype.ext h), fun hs => ?_⟩
    obtain ⟨z, hz⟩ := hs x
    exact hx (hz ▸ (e z).2)
  · -- 单射 `h` 不是满射时，`X` 与 `h[X] ≠ X` 等势。
    rintro ⟨h, hinj, hns⟩
    refine ⟨Set.range h, fun hr => hns fun x => ?_, ⟨Equiv.ofInjective h hinj⟩⟩
    have : x ∈ Set.range h := hr ▸ Set.mem_univ x
    exact this

/-- 定理 2.7（Dedekind 无穷的刻画）：`X` 是 Dedekind 无穷的，当且仅当 `|ℕ| ≤ |X|`。 -/
theorem dedekindInfinite_iff_embedding (X : Type u) :
    DedekindInfinite X ↔ Nonempty (ℕ ↪ X) := by
  rw [dedekindInfinite_iff_injective]
  constructor
  · -- `h` 是单射，`a` 不是 `h` 的值。`e(0) = a`，`e(n+1) = h(e(n))`。
    rintro ⟨h, hinj, hns⟩
    obtain ⟨a, ha⟩ : ∃ a, a ∉ Set.range h := by
      by_contra hall
      push Not at hall
      exact hns hall
    let e : ℕ → X := fun n => h^[n] a
    have hsucc : ∀ n, e (n + 1) = h (e n) := fun n => Function.iterate_succ_apply' h n a
    -- `m < n` 时 `e m ≠ e n`，对 `m` 归纳：`m = 0` 时 `a` 会是 `h` 的值；
    -- 否则由 `h` 是单射退回到 `m - 1`。
    have hne : ∀ m n, m < n → e m ≠ e n := by
      intro m
      induction m with
      | zero =>
        intro n hn heq
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
        rw [zero_add, hsucc] at heq
        exact ha ⟨_, heq.symm⟩
      | succ m ih =>
        intro n hn heq
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
        rw [show m + 1 + k + 1 = (m + k + 1) + 1 by omega, hsucc, hsucc] at heq
        exact ih (m + k + 1) (by omega) (hinj heq)
    refine ⟨⟨e, fun m n hmn => ?_⟩⟩
    rcases lt_trichotomy m n with h' | h' | h'
    · exact absurd hmn (hne m n h')
    · exact h'
    · exact absurd hmn.symm (hne n m h')
  · -- `e` 是单射。`h(e(k)) = e(k+1)`，`x ∉ e[ℕ]` 时 `h(x) = x`；
    -- `x = e(k)` 时 `k` 唯一，取满足 `e(k) = x` 的最小的 `k`。
    rintro ⟨e⟩
    classical
    let h : X → X := fun x => if hx : ∃ k, e k = x then e (Nat.find hx + 1) else x
    have hin : ∀ k, h (e k) = e (k + 1) := by
      intro k
      have hx : ∃ j, e j = e k := ⟨k, rfl⟩
      have : Nat.find hx = k := e.injective (Nat.find_spec hx)
      simp only [h, dite_eq_left hx, this]
    have hout : ∀ x, (¬ ∃ k, e k = x) → h x = x := fun x hx => by
      simp only [h, dite_eq_right hx]
    refine ⟨h, fun x y hxy => ?_, fun hs => ?_⟩
    · -- `h` 把 `e[ℕ]` 送进 `e[ℕ]`，把其余的点送到 `e[ℕ]` 之外。
      by_cases hx : ∃ k, e k = x <;> by_cases hy : ∃ k, e k = y
      · obtain ⟨k, rfl⟩ := hx
        obtain ⟨j, rfl⟩ := hy
        rw [hin, hin] at hxy
        rw [Nat.succ_injective (e.injective hxy)]
      · obtain ⟨k, rfl⟩ := hx
        rw [hin, hout y hy] at hxy
        exact absurd ⟨k + 1, hxy⟩ hy
      · obtain ⟨j, rfl⟩ := hy
        rw [hin, hout x hx] at hxy
        exact absurd ⟨j + 1, hxy.symm⟩ hx
      · rwa [hout x hx, hout y hy] at hxy
    · -- `e(0)` 不是 `h` 的值。
      obtain ⟨x, hx⟩ := hs (e 0)
      by_cases hxe : ∃ k, e k = x
      · obtain ⟨k, rfl⟩ := hxe
        rw [hin] at hx
        exact Nat.succ_ne_zero k (e.injective hx)
      · rw [hout x hxe] at hx
        exact hxe ⟨0, hx.symm⟩

/-- 推论 2.1（Dedekind 无穷集是无穷集）：Dedekind 无穷的集合不是有限集。
由定理 2.7 和定理 0.5.2 第 3 条（`AC.Sec05.no_injective_nat`）。 -/
theorem not_finite_of_dedekindInfinite {X : Type u} (h : DedekindInfinite X) : ¬ Finite X := by
  intro hX
  obtain ⟨e⟩ := (dedekindInfinite_iff_embedding X).1 h
  obtain ⟨n, ⟨g⟩⟩ := finite_iff_exists_equiv_fin.1 hX
  exact Sec05.no_injective_nat n ⟨fun k => g (e k), g.injective.comp e.injective⟩

/-- 推论 2.1（等价的说法）：有限集是 Dedekind 有限的。 -/
theorem dedekindFinite_of_finite {X : Type u} (hX : Finite X) : DedekindFinite X :=
  fun h => not_finite_of_dedekindInfinite h hX

/-- 引理 2.1（由一族有限单射拼出无穷单射）：`g n` 是从 `S(n) = Fin (n + 1)` 到 `X` 的单射，
则有从 `ℕ` 到 `X` 的单射。第 `n` 步取 `g n` 的值中编号最小的、还没有用过的一个。
定义域为 `n` 的函数 `H n` 写成长度为 `n` 的列表，按值的先后排列。 -/
theorem embedding_of_fin_embeddings {X : Type u} (g : ∀ n : ℕ, Fin (n + 1) → X)
    (hg : ∀ n, Function.Injective (g n)) : Nonempty (ℕ ↪ X) := by
  classical
  -- 对长度为 `n` 的列表 `l`，`g n` 有不在 `l` 中的值：否则把每个值送到它在 `l` 中第一次
  -- 出现的位置，得到从 `S(n)` 到 `n` 的单射，与抽屉原理（定理 0.5.2 第 1 条）矛盾。
  have hex : ∀ (n : ℕ) (l : List X), l.length = n →
      ∃ k, ∃ hk : k < n + 1, g n ⟨k, hk⟩ ∉ l := by
    intro n l hl
    by_contra hall
    push Not at hall
    have hmem : ∀ i : Fin (n + 1), g n i ∈ l := fun i => hall i.1 i.2
    refine Sec05.pigeonhole n
      ⟨fun i => ⟨l.idxOf (g n i), (List.idxOf_lt_length_of_mem (hmem i)).trans_eq hl⟩,
        fun i j hij => hg n ?_⟩
    have hij' : l.idxOf (g n i) = l.idxOf (g n j) := congrArg Fin.val hij
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem i)),
      ← List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem j))]
    simp only [hij']
  -- `G n l`：若有 `k` 使 `g n k ∉ l`，取最小的这样的 `k`，在 `l` 的末尾添上 `g n k`；否则不变。
  let G : ℕ → List X → List X := fun n l =>
    if h : ∃ k, ∃ hk : k < n + 1, g n ⟨k, hk⟩ ∉ l then
      l ++ [g n ⟨Nat.find h, (Nat.find_spec h).1⟩] else l
  -- 由递归定理，`H 0 = []`，`H (n+1) = G n (H n)`。对 `n` 归纳，`H n` 的长度是 `n`。
  let H : ℕ → List X := fun n => Nat.rec [] G n
  have hlen : ∀ n, (H n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show (G n (H n)).length = n + 1
      simp only [G, dite_eq_left (hex n (H n) ih), List.length_append, ih, List.length_singleton]
  -- `h n`：第 `n` 步添上的值，`H (n+1) = H n ++ [h n]`。
  have hex' : ∀ n, ∃ k, ∃ hk : k < n + 1, g n ⟨k, hk⟩ ∉ H n := fun n => hex n (H n) (hlen n)
  let k : ℕ → ℕ := fun n => @Nat.find _ (fun _ => Classical.propDecidable _) (hex' n)
  have hk : ∀ n, ∃ hk : k n < n + 1, g n ⟨k n, hk⟩ ∉ H n := fun n =>
    @Nat.find_spec _ (fun _ => Classical.propDecidable _) (hex' n)
  let h : ℕ → X := fun n => g n ⟨k n, (hk n).1⟩
  have hH : ∀ n, H (n + 1) = H n ++ [h n] := by
    intro n
    show G n (H n) = _
    simp only [G]
    rw [dite_eq_left (hex' n)]
    congr
  -- `h n` 不在 `H n` 中，而 `i < n` 时 `h i` 在 `H n` 中，所以 `h` 是单射。
  have hnot : ∀ n, h n ∉ H n := fun n => (hk n).2
  have hmem : ∀ i n, i < n → h i ∈ H n := by
    intro i n hin
    induction n with
    | zero => omega
    | succ n ih =>
      rw [hH]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hin with hlt | rfl
      · exact List.mem_append_left _ (ih hlt)
      · exact List.mem_append_right _ (List.mem_singleton_self _)
  refine ⟨⟨h, fun i j hij => ?_⟩⟩
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd (hij ▸ hmem i j hlt) (hnot j)
  · exact heq
  · exact absurd (hij ▸ hmem j i hgt) (hnot i)

/-- 定理 2.8（无穷集是 Dedekind 无穷的）：设可数选择公理成立，`X` 是无穷集，
则 `X` 是 Dedekind 无穷的。`D n` 是在 `{0, …, n}` 上为单射的函数 `ℕ → X`。 -/
theorem dedekindInfinite_of_infinite (hCC : CountableChoice.{u}) {X : Type u}
    (hX : ¬ Finite X) : DedekindInfinite X := by
  -- `D n`：在 `S(n) = {0, …, n}` 上为单射的函数，它们限制在 `S(n)` 上就是从 `S(n)` 到 `X`
  -- 的单射。由定理 0.5.3，有从 `S(n)` 到 `X` 的单射，所以 `D n` 非空。
  let D : ℕ → Set (ℕ → X) := fun n => {u | Set.InjOn u {k | k ≤ n}}
  have hD : ∀ n, (D n).Nonempty := by
    intro n
    obtain ⟨e⟩ := Sec05.embedding_fin_of_infinite hX (n + 1)
    refine ⟨fun k => if hk : k < n + 1 then e ⟨k, hk⟩ else e 0, ?_⟩
    intro i hi j hj hij
    have hi' : i < n + 1 := Nat.lt_succ_of_le hi
    have hj' : j < n + 1 := Nat.lt_succ_of_le hj
    simp only [hi', hj', dite_true] at hij
    exact congrArg Fin.val (e.injective hij)
  -- 选择只出现在这一步：由可数选择公理，`(D n)` 有选择函数 `n ↦ u n`。
  obtain ⟨u, hu⟩ := hCC D hD
  -- 由引理 2.1，有从 `ℕ` 到 `X` 的单射；由定理 2.7，`X` 是 Dedekind 无穷的。
  obtain ⟨e⟩ := embedding_of_fin_embeddings (fun n k => u n k)
    (fun n i j h => Fin.ext (hu n (Nat.le_of_lt_succ i.2) (Nat.le_of_lt_succ j.2) h))
  exact (dedekindInfinite_iff_embedding X).2 ⟨e⟩

/-- 推论 2.2（两种有限的定义一致）：设可数选择公理成立，则 `X` 是有限集当且仅当
`X` 是 Dedekind 有限的。由推论 2.1 和定理 2.8。 -/
theorem finite_iff_dedekindFinite (hCC : CountableChoice.{u}) (X : Type u) :
    Finite X ↔ DedekindFinite X :=
  ⟨dedekindFinite_of_finite, fun h => by
    by_contra hX
    exact h (dedekindInfinite_of_infinite hCC hX)⟩

end AC.Ch02
