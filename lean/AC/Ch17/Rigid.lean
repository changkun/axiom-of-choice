import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Order.WellFounded

/-!
# ZF 中保持属于关系的双射只有恒等映射（命题 17.1）

正文的 `F` 是由公式定义的类上的运算。这里对 Lean 中的任何一个类型 `V` 连同它上面的属于关系陈述：
`V` 满足外延公理，属于关系是良基的（这是 `∈` 归纳），`F` 是 `V` 到自身的双射，保持属于关系。
这时 `F` 不必由公式定义，所以陈述比正文更一般；不过它只对属于关系真正良基的结构成立，ZF 的非标准
模型不在其中。Mathlib 的 `ZFSet`（第 5 章）是这样的结构，`zfset_eq_self_of_mem_iso` 是它的情形。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里
Lean 没有检查选择公理的使用。
-/

namespace AC.Ch17

universe u v

/-- 命题 17.1：设 `V` 上的属于关系满足外延公理并且是良基的，`F` 是 `V` 到自身的双射，
`x ∈ y` 当且仅当 `F x ∈ F y`。则对每个 `x`，`F x = x`。证明照正文对全体集合归纳。 -/
theorem eq_self_of_mem_iso {V : Type v} [Membership V V] (wf : WellFounded fun y x : V => y ∈ x)
    (ext : ∀ x y : V, (∀ z, z ∈ x ↔ z ∈ y) → x = y) (F : V ≃ V)
    (hF : ∀ x y : V, x ∈ y ↔ F x ∈ F y) (x : V) : F x = x := by
  induction x using wf.induction with
  | _ x ih =>
    refine ext _ _ fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · -- `z ∈ F(x)`：`z = F(w)`，由 `F(w) ∈ F(x)` 得 `w ∈ x`，于是 `z = F(w) = w ∈ x`。
      obtain ⟨w, rfl⟩ := F.surjective z
      have hw : w ∈ x := (hF w x).2 hz
      rwa [ih w hw]
    · -- `z ∈ x`：`z = F(z) ∈ F(x)`。
      have := (hF z x).1 hz
      rwa [ih z hz] at this

/-- 命题 17.1（Mathlib 的集合论模型 `ZFSet`）：保持属于关系的双射 `F : ZFSet ≃ ZFSet` 是恒等映射。 -/
theorem zfset_eq_self_of_mem_iso (F : ZFSet.{u} ≃ ZFSet.{u}) (hF : ∀ x y, x ∈ y ↔ F x ∈ F y)
    (x : ZFSet.{u}) : F x = x :=
  eq_self_of_mem_iso ZFSet.mem_wf (fun _ _ h => ZFSet.ext h) F hF x

end AC.Ch17
