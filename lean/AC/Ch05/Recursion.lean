import Mathlib.SetTheory.Ordinal.Arithmetic
import AC.Ch06.Lemmas

/-!
# 沿序数的超限递归与良基归纳（定理 5.8、推论 5.1、定理 5.9）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean 没有
检查选择公理的使用。

全体序数写成 Mathlib 的类型 `Ordinal.{u}`，它是第 `u` 层中良序的序型组成的类型，本身在第 `u + 1` 层。
正文的运算 `F`、`G` 是由公式定义的类，这里是 Lean 的函数，"由公式定义"这一点没有写出；`F ↾ α` 写成
`F` 在比 `α` 小的序数上的取值 `fun β _ => F β`。

* 定理 5.8：第 6 章的引理 6.1（`AC.Ch06.transfinite_recursion`，即定理 5.7）用于 `Ordinal.{u}` 上的 `<`。
* 推论 5.1：按正文的证明，由定理 5.8 和分三种情形的运算 `G` 得到。
* 定理 5.9：按正文的证明，良基关系按定义 5.6 写成假设：每个非空子集有极小元。
-/

namespace AC.Ch05

universe u v

/-- 定理 5.8（沿序数的超限递归）：对每个运算 `G`，恰有一个定义在全体序数上的 `F`，对每个序数 `α` 满足 `F(α) = G(F ↾ α)`。`G` 的参数是 `α` 和 `F` 在比 `α` 小的序数上的取值。 -/
theorem ordinal_recursion {C : Type v} (G : ∀ α : Ordinal.{u}, (∀ β, β < α → C) → C) :
    ∃! F : Ordinal.{u} → C, ∀ α, F α = G α (fun β _ => F β) :=
  AC.Ch06.transfinite_recursion (C := fun _ => C) Ordinal.lt_wf G

/-- 推论 5.1（三种情形的超限递归）：给定 `a`、`H`、`K`，有定义在全体序数上的 `F`，`F(0) = a`，`F(α+1) = H(F(α))`，对每个极限序数 `λ`，`F(λ) = K({F(β) : β < λ})`。 -/
theorem ordinal_recursion_cases {C : Type v} (a : C) (H : C → C) (K : Set C → C) :
    ∃ F : Ordinal.{u} → C, F 0 = a ∧ (∀ α, F (α + 1) = H (F α)) ∧
      ∀ l, Order.IsSuccLimit l → F l = K (F '' Set.Iio l) := by
  classical
  -- 按正文定义 `G`：定义域是后继序数 `β + 1` 时取 `H(s(β))`，是 `0` 时取 `a`，否则取 `K(ran s)`。
  let G : ∀ α : Ordinal.{u}, (∀ β, β < α → C) → C := fun α s =>
    if h : ∃ β, α = β + 1 then
      H (s (Classical.choose h) ((Order.lt_add_one_iff.2 le_rfl).trans_eq (Classical.choose_spec h).symm))
    else if α = 0 then a else K {c | ∃ β h, s β h = c}
  obtain ⟨F, hF, -⟩ := ordinal_recursion G
  refine ⟨F, ?_, fun α => ?_, fun l hl => ?_⟩
  · rw [hF]
    have : ¬∃ β : Ordinal.{u}, (0 : Ordinal.{u}) = β + 1 := fun ⟨β, h⟩ =>
      (add_pos_of_right zero_lt_one β).ne h
    simp [G, this]
  · rw [hF]
    have h : ∃ β, α + 1 = β + 1 := ⟨α, rfl⟩
    have hc : Classical.choose h = α :=
      ((Ordinal.add_right_cancel 1).1 (by exact_mod_cast (Classical.choose_spec h))).symm
    simp only [G, h, ↓reduceDIte]
    rw [hc]
  · rw [hF]
    have h1 : ¬∃ β, l = β + 1 := fun ⟨β, h⟩ => by
      rw [h, ← Order.succ_eq_add_one] at hl
      exact Order.not_isSuccLimit_succ β hl
    have h2 : l ≠ 0 := hl.ne_bot
    simp only [G, h1, h2, ↓reduceDIte, ↓reduceIte]
    congr 1
    ext c
    simp [eq_comm]

/-- 定理 5.9（良基归纳）：`R` 是 `A` 上的良基关系（定义 5.6：`A` 的每个非空子集有 `R` 极小元），`B ⊆ A`；如果对每个 `a`，"满足 `b R a` 的 `b` 都属于 `B`"推出 `a ∈ B`，那么 `B = A`。 -/
theorem wellFounded_induction {A : Type u} (R : A → A → Prop)
    (hR : ∀ S : Set A, S.Nonempty → ∃ m ∈ S, ∀ b ∈ S, ¬R b m) (B : Set A)
    (h : ∀ a, (∀ b, R b a → b ∈ B) → a ∈ B) : B = Set.univ := by
  by_contra hB
  -- 取 `A ∖ B` 的 `R` 极小元 `a`。
  obtain ⟨a, ha, hmin⟩ := hR Bᶜ (Set.nonempty_compl.2 hB)
  exact ha (h a fun b hb => by
    by_contra hbB
    exact hmin b hbB hb)

end AC.Ch05
