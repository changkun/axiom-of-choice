import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# 累积层级与秩（定理 5.10、5.11）

累积层级和秩的陈述建立在 Mathlib 的 `ZFSet` 上，它是 Mathlib 在 Lean 中造出的一个 ZFC 的模型。
`V_ α` 是 Mathlib 的 `ZFSet.vonNeumann α`，指标 `α` 是 Mathlib 的序数 `Ordinal`；`rank x` 是 Mathlib 的
`ZFSet.rank x`。两者的定义与正文不同：`V_ α` 定义为 `⋃_{β<α} 𝒫(V_β)`，秩沿属于关系递归定义。
`vonNeumann_eqs` 证明 `V_ α` 满足定义 5.7 的三个等式，`rank_isLeast` 证明秩就是定义 5.8 的最小序数。

定理 5.10 和 5.11 引用 Mathlib 的定理：`ZFSet.isTransitive_vonNeumann`、`ZFSet.vonNeumann_subset_of_le`、
`ZFSet.exists_mem_vonNeumann`、`ZFSet.mem_vonNeumann`、`ZFSet.rank_lt_of_mem`。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean 没有
检查选择公理的使用。
-/

namespace AC.Ch05

universe u

open Order ZFSet

/-- 定义 5.7：Mathlib 的累积层级 `V_ α`（定义为 `⋃_{β<α} 𝒫(V_β)`）满足正文的三个等式：`V_0 = ∅`，`V_{α+1} = 𝒫(V_α)`，极限序数 `λ` 处 `V_λ = ⋃_{β<λ} V_β`。 -/
theorem vonNeumann_eqs :
    V_ 0 = (∅ : ZFSet.{u}) ∧ (∀ α : Ordinal.{u}, V_ (α + 1) = powerset (V_ α)) ∧
      ∀ l : Ordinal.{u}, IsSuccLimit l → V_ l = ⋃ β : Set.Iio l, V_ β.1 :=
  ⟨vonNeumann_zero, vonNeumann_add_one, fun _ hl => vonNeumann_of_isSuccPrelimit hl.isSuccPrelimit⟩

/-- 定理 5.10 第 1 条：每个 `V_α` 是传递集；`α ≤ β` 推出 `V_α ⊆ V_β`。 -/
theorem vonNeumann_transitive_mono :
    (∀ α : Ordinal.{u}, (V_ α).IsTransitive) ∧ ∀ α β : Ordinal.{u}, α ≤ β → V_ α ⊆ V_ β :=
  ⟨isTransitive_vonNeumann, fun _ _ h => vonNeumann_subset_of_le h⟩

/-- 定理 5.10 第 2 条：每个集合都属于某个 `V_α`。 -/
theorem mem_some_vonNeumann (x : ZFSet.{u}) : ∃ α : Ordinal.{u}, x ∈ V_ α :=
  exists_mem_vonNeumann x

/-- 定义 5.8：Mathlib 的秩 `rank x`（沿属于关系递归定义）是使 `x ⊆ V_α` 的最小序数，也是使 `x ∈ V_{α+1}` 的最小序数。 -/
theorem rank_isLeast (x : ZFSet.{u}) :
    IsLeast {α | x ⊆ V_ α} (rank x) ∧ IsLeast {α | x ∈ V_ (α + 1)} (rank x) := by
  have h : ∀ α, x ∈ V_ (α + 1) ↔ x ⊆ V_ α := fun α => by
    rw [vonNeumann_add_one, mem_powerset]
  simp only [IsLeast, lowerBounds, Set.mem_ofPred_eq, h, subset_vonNeumann, le_refl, true_and]
  exact ⟨fun _ => id, fun _ => id⟩

/-- 定理 5.11 第 1 条：`x ∈ V_α` 当且仅当 `rank(x) < α`。 -/
theorem mem_vonNeumann_iff_rank_lt (α : Ordinal.{u}) (x : ZFSet.{u}) : x ∈ V_ α ↔ rank x < α :=
  mem_vonNeumann

/-- 定理 5.11 第 2 条：`y ∈ x` 推出 `rank(y) < rank(x)`。 -/
theorem rank_lt_rank_of_mem {x y : ZFSet.{u}} (h : y ∈ x) : rank y < rank x :=
  rank_lt_of_mem h

end AC.Ch05
