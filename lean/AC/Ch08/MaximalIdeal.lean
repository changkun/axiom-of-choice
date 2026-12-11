import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Logic.Function.Basic
import AC.Sec05

/-!
# 可数环的极大理想（定理 8.18）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

Mathlib 的 `CommRing R` 是含单位元的交换环，`I ≠ ⊤` 说 `I` 是真理想，`Ideal.span {x}` 是 `(x)`，
`J ⊔ Ideal.span {x}` 是 `J + (x)`，`⨆ n, m n` 是各个 `m n` 生成的理想，链的情形就是它们的并。
`R` 的枚举是满射 `x : ℕ → R`。

* `greedyIdealSeq` 和 `greedyIdeal` 是正文的递归构造，`greedyIdeal_isMaximal` 按正文证明它是包含 `I`
  的极大理想。
* `exists_maximal_of_isCountable` 是定理的第一句：先由可数得到枚举，再用这个构造。
-/

namespace AC.Ch08

universe u

open Classical in
/-- 定理 8.18 的递归：`m₀ = I`；`1 ∈ mₙ + (xₙ)` 时 `mₙ₊₁ = mₙ`，否则 `mₙ₊₁ = mₙ + (xₙ)`。 -/
noncomputable def greedyIdealSeq {R : Type u} [CommRing R] (x : ℕ → R) (I : Ideal R) :
    ℕ → Ideal R
  | 0 => I
  | n + 1 =>
    if (1 : R) ∈ greedyIdealSeq x I n ⊔ Ideal.span {x n} then greedyIdealSeq x I n
    else greedyIdealSeq x I n ⊔ Ideal.span {x n}

/-- 定理 8.18 的构造：`m = ⋃ₙ mₙ`。 -/
noncomputable def greedyIdeal {R : Type u} [CommRing R] (x : ℕ → R) (I : Ideal R) : Ideal R :=
  ⨆ n, greedyIdealSeq x I n

/-- 定理 8.18：`x` 是 `R` 的枚举，`I` 是真理想，则 `greedyIdeal x I` 是包含 `I` 的极大理想。 -/
theorem greedyIdeal_isMaximal {R : Type u} [CommRing R] (x : ℕ → R)
    (hx : Function.Surjective x) (I : Ideal R) (hI : I ≠ ⊤) :
    (greedyIdeal x I).IsMaximal ∧ I ≤ greedyIdeal x I := by
  -- 每个 `mₙ` 都是真理想。
  have hprop : ∀ n, (1 : R) ∉ greedyIdealSeq x I n := by
    intro n
    induction n with
    | zero =>
      change (1 : R) ∉ I
      rwa [← Ideal.eq_top_iff_one]
    | succ n ih =>
      rw [greedyIdealSeq]
      split_ifs with h
      · exact ih
      · exact h
  -- 它们组成递增的链，所以 `m` 是它们的并。
  have hmono : Monotone (greedyIdealSeq x I) := monotone_nat_of_le_succ fun n => by
    rw [greedyIdealSeq]
    split_ifs
    · exact le_rfl
    · exact le_sup_left
  have hmem : ∀ y, y ∈ greedyIdeal x I ↔ ∃ n, y ∈ greedyIdealSeq x I n := fun y =>
    Submodule.mem_iSup_of_directed _ hmono.directed_le
  -- `1 ∉ m`。
  have h1 : (1 : R) ∉ greedyIdeal x I := by
    rw [hmem]
    rintro ⟨n, hn⟩
    exact hprop n hn
  refine ⟨Ideal.isMaximal_iff.2 ⟨h1, fun J y hle hy hyJ => ?_⟩, le_iSup (greedyIdealSeq x I) 0⟩
  -- 设 `J ⊇ m`，`xₙ ∈ J`，`xₙ ∉ m`。则 `xₙ ∉ mₙ₊₁`，由定义 `1 ∈ mₙ + (xₙ) ⊆ J`。
  obtain ⟨n, rfl⟩ := hx y
  have hn1 : (1 : R) ∈ greedyIdealSeq x I n ⊔ Ideal.span {x n} := by
    by_contra h
    apply hy
    rw [hmem]
    refine ⟨n + 1, ?_⟩
    rw [greedyIdealSeq, ite_eq_right h]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hle' : greedyIdealSeq x I n ⊔ Ideal.span {x n} ≤ J :=
    sup_le ((le_iSup (greedyIdealSeq x I) n).trans hle)
      ((Ideal.span_singleton_le_iff_mem _).2 hyJ)
  exact hle' hn1

/-- 定理 8.18：`R` 是含单位元的交换环，`R` 可数，`I` 是真理想，则 `R` 有包含 `I` 的极大理想。 -/
theorem exists_maximal_of_isCountable {R : Type u} [CommRing R] (hR : Sec05.IsCountable R)
    (I : Ideal R) (hI : I ≠ ⊤) : ∃ M : Ideal R, M.IsMaximal ∧ I ≤ M := by
  -- 从 `R` 到 `ℕ` 的单射 `e` 给出枚举 `Function.invFun e`：`n` 是某个 `e r` 时取这个 `r`，
  -- 否则取 `R` 的任意一个元素。
  obtain ⟨e⟩ := (Sec05.isCountable_iff_embedding R).1 hR
  have hx : Function.Surjective (Function.invFun e) := Function.invFun_surjective e.injective
  exact ⟨_, greedyIdeal_isMaximal _ hx I hI⟩

end AC.Ch08
