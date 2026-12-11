import Mathlib.Tactic.TFAE
import Mathlib.Logic.Equiv.Set
import AC.Defs
import AC.Sec05
import AC.Ch02.Dedekind
import AC.Ch07.Countable

/-!
# Dedekind 有限集与 Hilbert 旅馆（定理 20.2 至 20.4，推论 20.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

集合写成类型 `X`，`|ℕ| ≤ |X|` 写成 `Nonempty (ℕ ↪ X)`，Dedekind 无穷和 Dedekind 有限是第 2 章的
`AC.Ch02.DedekindInfinite` 和 `AC.Ch02.DedekindFinite`，有限集是 Mathlib 的 `Finite`（定义 0.5.2），
自然数 `n` 写成 `Fin n`。

`X ∪ {p}`（`p ∉ X`）写成 `Option X`：它的元素是 `some x`（`x ∈ X`）和新加入的点 `none`。
对一个类型总有不属于它的新点，所以定理 20.2 的第 4、5 条在这种写法下是同一个命题
`Nonempty (Option X ≃ X)`。`X` 是类型 `α` 的子集、`p` 是 `α` 中不属于 `X` 的点时，
`hilbertHotel_iff` 说 `X ∪ {p} ≈ X` 当且仅当 `X` 是 Dedekind 无穷的。

* 定理 20.2 第 1、2 条的互推引用第 2 章的 `AC.Ch02.dedekindInfinite_iff_injective`，论证相同；
  其余各步按正文的证明。
* 推论 20.1：按正文。第 1 条前半是第 2 章的推论 2.1（`AC.Ch02.dedekindFinite_of_finite`），这里不另写声明；
  第 3 条分成几个声明，每个只带它用到的假设。
* 定理 20.3：可数选择公理是显式假设 `hCC`，按正文经过定理 7.1 和定理 20.2。
* 定理 20.4：按正文。
-/

namespace AC.Ch20

universe u v

/-- 定理 20.2 的证明，(2)⇒(3)：`f` 是单射，`x₀` 不是它的值。`g(0) = x₀`，`g(n+1) = f(g(n))`，
`g` 是从 `ℕ` 到 `X` 的单射。 -/
theorem embedding_nat_of_injective {X : Type u} {f : X → X} (hinj : Function.Injective f)
    (hns : ¬ Function.Surjective f) : Nonempty (ℕ ↪ X) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∉ Set.range f := by
    by_contra hall
    push Not at hall
    exact hns hall
  -- 由递归定理，`g 0 = x₀`，`g (n+1) = f (g n)`。
  let g : ℕ → X := fun n => f^[n] x₀
  have hg : ∀ n, g (n + 1) = f (g n) := fun n => Function.iterate_succ_apply' f n x₀
  refine ⟨⟨g, fun a b hab => ?_⟩⟩
  by_contra hne
  -- 设 `g` 不是单射，取最小的 `m`，使有 `n > m` 满足 `g(m) = g(n)`。
  have hex : ∃ m, ∃ n, m < n ∧ g m = g n := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, hab⟩
    · exact ⟨b, a, h, hab.symm⟩
  classical
  obtain ⟨n, hmn, heq⟩ := Nat.find_spec hex
  -- `n ≥ 1`，所以 `g(n) = f(g(n-1))`。
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [hg] at heq
  cases hm : Nat.find hex with
  | zero =>
    -- `m = 0`：`x₀ = f(g(n-1))` 是 `f` 的值，矛盾。
    rw [hm] at heq
    exact hx₀ ⟨g n', heq.symm⟩
  | succ m' =>
    -- `m ≥ 1`：`f(g(m-1)) = f(g(n-1))`，由 `f` 是单射，`g(m-1) = g(n-1)`，与 `m` 的最小性矛盾。
    rw [hm, hg] at heq
    exact Nat.find_min hex (show m' < Nat.find hex by omega) ⟨n', by omega, hinj heq⟩

/-- 定理 20.2 的证明，(3)⇒(4)：`g` 是从 `ℕ` 到 `X` 的单射。`h(p) = g(0)`，`h(g(n)) = g(n+1)`，
`x ∉ g[ℕ]` 时 `h(x) = x`；`h` 是从 `X ∪ {p}` 到 `X` 的双射，新点 `p` 写成 `none`。
`x = g(n)` 时 `n` 唯一，这里取满足 `g(n) = x` 的最小的 `n`。 -/
theorem hotel_of_embedding_nat {X : Type u} (g : ℕ ↪ X) : Nonempty (Option X ≃ X) := by
  classical
  let h : Option X → X := fun o => match o with
    | none => g 0
    | some x => if hx : ∃ n, g n = x then g (Nat.find hx + 1) else x
  have hin : ∀ n, h (some (g n)) = g (n + 1) := by
    intro n
    have hx : ∃ k, g k = g n := ⟨n, rfl⟩
    have : Nat.find hx = n := g.injective (Nat.find_spec hx)
    simp only [h, dite_eq_left hx, this]
  have hout : ∀ x, (¬ ∃ n, g n = x) → h (some x) = x := fun x hx => by
    simp only [h, dite_eq_right hx]
  have hnone : h none = g 0 := rfl
  refine ⟨Equiv.ofBijective h ⟨?_, ?_⟩⟩
  · -- 单射：`h` 把 `p` 送到 `g(0)`，把 `g[ℕ]` 送进 `g[ℕ] ∖ {g(0)}`，其余的点不动。
    rintro (_ | x) (_ | y) hxy
    · rfl
    · rw [hnone] at hxy
      by_cases hy : ∃ n, g n = y
      · obtain ⟨n, rfl⟩ := hy
        rw [hin] at hxy
        exact absurd (g.injective hxy) (Nat.succ_ne_zero n).symm
      · rw [hout y hy] at hxy
        exact absurd ⟨0, hxy⟩ hy
    · rw [hnone] at hxy
      by_cases hx : ∃ n, g n = x
      · obtain ⟨n, rfl⟩ := hx
        rw [hin] at hxy
        exact absurd (g.injective hxy) (Nat.succ_ne_zero n)
      · rw [hout x hx] at hxy
        exact absurd ⟨0, hxy.symm⟩ hx
    · by_cases hx : ∃ n, g n = x <;> by_cases hy : ∃ n, g n = y
      · obtain ⟨k, rfl⟩ := hx
        obtain ⟨j, rfl⟩ := hy
        rw [hin, hin] at hxy
        rw [Nat.succ_injective (g.injective hxy)]
      · obtain ⟨k, rfl⟩ := hx
        rw [hin, hout y hy] at hxy
        exact absurd ⟨k + 1, hxy⟩ hy
      · obtain ⟨j, rfl⟩ := hy
        rw [hin, hout x hx] at hxy
        exact absurd ⟨j + 1, hxy.symm⟩ hx
      · rw [hout x hx, hout y hy] at hxy
        rw [hxy]
  · -- 满射：`g(0)` 是 `h(p)`，`g(n+1)` 是 `h(g(n))`，`x ∉ g[ℕ]` 是 `h(x)`。
    intro y
    by_cases hy : ∃ n, g n = y
    · obtain ⟨n, rfl⟩ := hy
      cases n with
      | zero => exact ⟨none, hnone⟩
      | succ k => exact ⟨some (g k), hin k⟩
    · exact ⟨some y, hout y hy⟩

/-- 定理 20.2 的证明，(5)⇒(2)：`h` 是从 `X ∪ {p}` 到 `X` 的双射，它在 `X` 上的限制是单射，
`h(p)` 不是它的值。 -/
theorem injective_of_hotel {X : Type u} (e : Option X ≃ X) :
    ∃ f : X → X, Function.Injective f ∧ ¬ Function.Surjective f := by
  refine ⟨fun x => e (some x), fun x y hxy => Option.some_injective X (e.injective hxy),
    fun hs => ?_⟩
  obtain ⟨x, hx⟩ := hs (e none)
  exact Option.some_ne_none x (e.injective hx)

/-- 定理 20.2（Dedekind 无穷的几种说法）：下面几条等价：`X` 是 Dedekind 无穷的；存在从 `X` 到 `X`
的单射，它不是满射；`|ℕ| ≤ |X|`；`X ∪ {p} ≈ X`（第 4、5 条，`p ∉ X`，`X ∪ {p}` 写成 `Option X`）。 -/
theorem dedekindInfinite_tfae (X : Type u) :
    [Ch02.DedekindInfinite X, ∃ f : X → X, Function.Injective f ∧ ¬ Function.Surjective f,
      Nonempty (ℕ ↪ X), Nonempty (Option X ≃ X)].TFAE := by
  tfae_have 1 ↔ 2 := Ch02.dedekindInfinite_iff_injective X
  tfae_have 2 → 3 := fun ⟨_, hi, hs⟩ => embedding_nat_of_injective hi hs
  tfae_have 3 → 4 := fun ⟨g⟩ => hotel_of_embedding_nat g
  tfae_have 4 → 2 := fun ⟨e⟩ => injective_of_hotel e
  tfae_finish

/-- 定理 20.2 第 1、2 条的等价，取自 `dedekindInfinite_tfae`。 -/
theorem dedekindInfinite_iff_injective' (X : Type u) : Ch02.DedekindInfinite X ↔
    ∃ f : X → X, Function.Injective f ∧ ¬ Function.Surjective f :=
  (dedekindInfinite_tfae X).out 1 2

/-- 定理 20.2 第 1、3 条的等价，取自 `dedekindInfinite_tfae`。 -/
theorem dedekindInfinite_iff_nat (X : Type u) : Ch02.DedekindInfinite X ↔ Nonempty (ℕ ↪ X) :=
  (dedekindInfinite_tfae X).out 1 3

/-- 定理 20.2 第 1 条与第 4、5 条的等价，取自 `dedekindInfinite_tfae`。 -/
theorem dedekindInfinite_iff_hotel (X : Type u) :
    Ch02.DedekindInfinite X ↔ Nonempty (Option X ≃ X) :=
  (dedekindInfinite_tfae X).out 1 4

/-- 定理 20.2 第 4、5 条（`X` 是类型 `α` 的子集）：`p` 是 `α` 中不属于 `X` 的点，则 `X` 上有
Hilbert 旅馆，即 `X ∪ {p} ≈ X`，当且仅当 `X` 是 Dedekind 无穷的。`X ∪ {p}` 与 `Option X` 之间的
双射是 Mathlib 的 `Equiv.Set.insert`。 -/
theorem hilbertHotel_iff {α : Type u} (X : Set α) {p : α} (hp : p ∉ X) :
    Nonempty (↥(insert p X) ≃ X) ↔ Ch02.DedekindInfinite X := by
  classical
  have e : ↥(insert p X) ≃ Option X :=
    (Equiv.Set.insert hp).trans (Equiv.optionEquivSumPUnit X).symm
  rw [dedekindInfinite_iff_hotel X]
  exact ⟨fun ⟨h⟩ => ⟨e.symm.trans h⟩, fun ⟨h⟩ => ⟨e.trans h⟩⟩

/-! ## 推论 20.1 -/

/-- 推论 20.1 第 1 条后半：`ℕ` 是 Dedekind 无穷的。`n ↦ n + 1` 是单射，`0` 不是它的值。 -/
theorem nat_dedekindInfinite : Ch02.DedekindInfinite ℕ :=
  (dedekindInfinite_iff_injective' ℕ).2 ⟨Nat.succ, Nat.succ_injective, fun h => by
    obtain ⟨n, hn⟩ := h 0
    exact Nat.succ_ne_zero n hn⟩

/-- 推论 20.1 第 2 条：Dedekind 有限集 `X` 的子集 `Y` 是 Dedekind 有限的。
到子集的单射也是到整个集合的单射。 -/
theorem dedekindFinite_subset {X : Type u} (h : Ch02.DedekindFinite X) (Y : Set X) :
    Ch02.DedekindFinite Y := by
  intro hY
  obtain ⟨g⟩ := (dedekindInfinite_iff_nat Y).1 hY
  exact h ((dedekindInfinite_iff_nat X).2 ⟨g.trans (Function.Embedding.subtype _)⟩)

/-- 推论 20.1 第 3 条：`D` 是 Dedekind 有限的，则从 `D` 到 `D` 的单射都是双射。
这是定理 20.2 第 2 条的否定；正文还假设 `D` 是无穷集，这一句用不到它。 -/
theorem bijective_of_injective {D : Type u} (h : Ch02.DedekindFinite D) {f : D → D}
    (hf : Function.Injective f) : Function.Bijective f :=
  ⟨hf, fun y => by
    by_contra hy
    exact h ((dedekindInfinite_iff_injective' D).2 ⟨f, hf, fun hs => hy (hs y)⟩)⟩

/-- 推论 20.1 第 3 条：`D` 是无穷集，则对每个自然数 `n`，`|n| < |D|`，即 `|n| ≤ |D|` 并且 `n` 与 `D`
不等势。由定理 0.5.3，`|n| ≤ |D|`；`D` 不是有限集，不与 `n` 等势。正文还假设 `D` 是 Dedekind 有限的，
这一句用不到它。 -/
theorem fin_lt_of_infinite {D : Type u} (hD : ¬ Finite D) (n : ℕ) :
    Nonempty (Fin n ↪ D) ∧ ¬ Nonempty (Fin n ≃ D) :=
  ⟨Sec05.embedding_fin_of_infinite hD n, fun ⟨e⟩ => hD (Finite.intro e.symm)⟩

/-- 推论 20.1 第 3 条：`D` 是 Dedekind 有限的，则 `|ℕ| ≤ |D|` 不成立，这是定理 20.2。正文还假设 `D`
是无穷集，这一句用不到它。 -/
theorem not_nat_embedding {D : Type u} (h : Ch02.DedekindFinite D) : IsEmpty (ℕ ↪ D) :=
  ⟨fun g => h ((dedekindInfinite_iff_nat D).2 ⟨g⟩)⟩

/-- 推论 20.1 第 3 条：`D` 是 Dedekind 有限的无穷集，则 `|D| ≤ |ℕ|` 不成立。否则由定理 0.5.5，`D` 可数，
又是无穷集，所以与 `ℕ` 等势，于是 `|ℕ| ≤ |D|`，矛盾。 -/
theorem not_embedding_nat {D : Type u} (h : Ch02.DedekindFinite D) (hD : ¬ Finite D) :
    IsEmpty (D ↪ ℕ) := by
  refine ⟨fun j => ?_⟩
  obtain ⟨e⟩ := ((Sec05.isCountable_iff_embedding D).2 ⟨j⟩).resolve_left hD
  exact (not_nat_embedding h).false e.symm.toEmbedding

/-! ## 定理 20.3、20.4 -/

/-- 定理 20.3：设可数选择公理成立，则每个无穷集 `X` 都是 Dedekind 无穷的。由定理 7.1，有从 `ℕ`
到 `X` 的单射，再用定理 20.2。命题与第 2 章的定理 2.8（`AC.Ch02.dedekindInfinite_of_infinite`）相同。 -/
theorem dedekindInfinite_of_countableChoice (hCC : CountableChoice.{u}) {X : Type u}
    (hX : ¬ Finite X) : Ch02.DedekindInfinite X :=
  (dedekindInfinite_iff_nat X).2 (Ch07.natEmbedding_of_countableChoice hCC hX)

/-- 定理 20.4：`X` 是无穷集，则 `𝒫(𝒫(X))` 是 Dedekind 无穷的。`X_n` 是与 `n` 等势的子集组成的集合，
`n ↦ X_n` 是从 `ℕ` 到 `𝒫(𝒫(X))` 的单射。 -/
theorem dedekindInfinite_powerset_powerset {X : Type u} (hX : ¬ Finite X) :
    Ch02.DedekindInfinite (Set (Set X)) := by
  let Xn : ℕ → Set (Set X) := fun n => {A | Nonempty (A ≃ Fin n)}
  -- 由定理 0.5.3，`X_n` 非空：从 `n` 到 `X` 的单射的值域与 `n` 等势。
  have hne : ∀ n, (Xn n).Nonempty := fun n => by
    obtain ⟨e⟩ := Sec05.embedding_fin_of_infinite hX n
    exact ⟨Set.range e, ⟨(Equiv.ofInjective e e.injective).symm⟩⟩
  -- 由定理 0.5.2 第 2 条，没有集合同时与两个不同的自然数等势，所以 `X_m = X_n` 推出 `m = n`。
  have hinj : Function.Injective Xn := by
    intro m n hmn
    obtain ⟨A, ⟨e⟩⟩ := hne m
    have hA : A ∈ Xn n := hmn ▸ ⟨e⟩
    obtain ⟨e'⟩ := hA
    exact Sec05.eq_of_equiv_fin ⟨e.symm.trans e'⟩
  exact (dedekindInfinite_iff_nat _).2 ⟨⟨Xn, hinj⟩⟩

end AC.Ch20
