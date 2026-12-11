import AC.Ch17.Symmetric
import Foundation.FirstOrder.SetTheory.Basic.Model
import Foundation.FirstOrder.Tarski.Elementary

/-!
# 置换保持公式（引理 17.1 第 5 条，定理 17.1 第 2 条之后的说明）

公式是 Foundation 的集合论语言 `ℒₛₑₜ` 的公式 `SetTheorySemiformula ξ n`：`n` 个约束变元的值由
`e : Fin n → M` 给出，自由变元的值由 `ε : ξ → M` 给出，`Semiformula.Eval e ε φ` 说 `φ` 在这个赋值下
成立。`Obj A` 以它的属于关系作为 `ℒₛₑₜ` 的结构，置换模型 `U` 以属于关系的限制作为结构（Foundation
的 `submodel`）。`ZFA` 的语言多一个常元 `A`；`ZFA` 的公式写成 `ℒₛₑₜ` 的公式，`A` 换成一个自由变元，
赋值为 `atoms`。证明引用 Foundation 的 `eval_iff_of_equiv`：保持属于关系的双射保持公式的真假。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch17

universe u

open FFL FFL.FirstOrder Obj

variable {A : Type u}

/-- 引理 17.1 第 5 条（`ℒₛₑₜ` 的公式，参数任意）：`φ(x₁, …, xₙ)` 当且仅当 `φ(π x₁, …, π xₙ)`。 -/
theorem eval_smul (π : Equiv.Perm A) {ξ : Type*} {n : ℕ} (φ : SetTheorySemiformula ξ n)
    (e : Fin n → Obj A) (ε : ξ → Obj A) :
    Semiformula.Eval e ε φ ↔ Semiformula.Eval (fun i => π • e i) (fun x => π • ε x) φ := by
  refine Tarski.Structure.ElementaryEquiv.eval_iff_of_equiv (MulAction.toPerm π : Obj A ≃ Obj A)
    (fun _ => rfl) (fun _ => rfl) ?_ (fun f => Empty.elim f) φ
  intro k R v₁ v₂ hv
  cases R with
  | eq =>
    change v₁ 0 = v₁ 1 ↔ v₂ 0 = v₂ 1
    rw [← hv 0, ← hv 1]
    exact (MulAction.toPerm π : Obj A ≃ Obj A).injective.eq_iff.symm
  | mem =>
    change v₁ 0 ∈ v₁ 1 ↔ v₂ 0 ∈ v₂ 1
    rw [← hv 0, ← hv 1]
    exact (smul_mem_smul_iff π).symm

/-- 引理 17.1 第 5 条（`ZFA` 的公式）：常元 `A` 写成唯一的自由变元，赋值为 `atoms`。对 `ZFA` 的语言的
每个公式 `φ(v₁, …, vₙ)` 和对象 `x₁, …, xₙ`，`φ(x₁, …, xₙ)` 当且仅当 `φ(π x₁, …, π xₙ)`。 -/
theorem eval_smul_zfa (π : Equiv.Perm A) {n : ℕ} (φ : SetTheorySemiformula Unit n) (e : Fin n → Obj A) :
    Semiformula.Eval e (fun _ => atoms) φ ↔ Semiformula.Eval (fun i => π • e i) (fun _ => atoms) φ := by
  rw [eval_smul π φ e]
  simp only [smul_atoms]

section Model

variable {G : Subgroup (Equiv.Perm A)} {F : Set (Subgroup (Equiv.Perm A))}

/-- 定理 17.1 第 2 条之后：`π ∈ G` 把 `U` 一一地映满 `U`。 -/
noncomputable def smulU (hF : IsNormalFilter G F) {π : Equiv.Perm A} (hπ : π ∈ G) : U G F ≃ U G F where
  toFun x := ⟨π • x.1, smul_mem_U hF hπ x.2⟩
  invFun x := ⟨π⁻¹ • x.1, smul_mem_U hF (G.inv_mem hπ) x.2⟩
  left_inv x := Subtype.ext (inv_smul_smul π x.1)
  right_inv x := Subtype.ext (smul_inv_smul π x.1)

/-- 定理 17.1 第 2 条之后：引理 17.1 第 5 条对 `U` 中的相对化公式同样成立：对 `π ∈ G` 和 `U` 中的
`x₁, …, xₙ`，`φ^U(x₁, …, xₙ)` 当且仅当 `φ^U(π x₁, …, π xₙ)`。 -/
theorem eval_smulU (hF : IsNormalFilter G F) {π : Equiv.Perm A} (hπ : π ∈ G) {ξ : Type*} {n : ℕ}
    (φ : SetTheorySemiformula ξ n) (e : Fin n → U G F) (ε : ξ → U G F) :
    Semiformula.Eval e ε φ ↔
      Semiformula.Eval (fun i => smulU hF hπ (e i)) (fun x => smulU hF hπ (ε x)) φ := by
  refine Tarski.Structure.ElementaryEquiv.eval_iff_of_equiv (smulU hF hπ)
    (fun _ => rfl) (fun _ => rfl) ?_ (fun f => Empty.elim f) φ
  intro k R v₁ v₂ hv
  cases R with
  | eq =>
    change v₁ 0 = v₁ 1 ↔ v₂ 0 = v₂ 1
    rw [← hv 0, ← hv 1]
    exact (smulU hF hπ).injective.eq_iff.symm
  | mem =>
    change (v₁ 0).1 ∈ (v₁ 1).1 ↔ (v₂ 0).1 ∈ (v₂ 1).1
    rw [← hv 0, ← hv 1]
    exact (smul_mem_smul_iff π).symm

end Model

end AC.Ch17
