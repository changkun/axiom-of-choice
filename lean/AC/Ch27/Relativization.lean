import AC.Ch15.Relativization
import AC.Ch27.Absoluteness

/-!
# 相对化与子结构（引理 27.1）

引理 27.1 重述引理 15.1 第 1 条。相对化 `AC.Ch15.relativize C φ`（定义 15.1）、`C^M` 即
`AC.Ch15.extension V C` 和引理 15.1 第 1 条的证明 `AC.Ch15.eval_relativize` 在第 15 章的文件
`AC.Ch15.Relativization` 中，这里的 `eval_relativize` 引用它。公式 `C(x)` 写成只有一个变元 `x` 的公式
`C : SetTheorySemisentence 1`，不带参数。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace AC.Ch27

variable {ξ : Type*} {V : Type*} [SetStructure V]

/-- 引理 27.1（即引理 15.1 第 1 条）：对每个公式 `φ` 和 `C^M` 中的赋值，`φ` 在子结构 `C^M` 中成立当且仅当
`φ^C` 在 `V` 中成立；不需要 `C^M` 非空。引用第 15 章的 `AC.Ch15.eval_relativize`。 -/
theorem eval_relativize (C : SetTheorySemisentence 1) {n : ℕ} (φ : SetTheorySemiformula ξ n)
    (e : Fin n → AC.Ch15.extension V C) (ε : ξ → AC.Ch15.extension V C) :
    Semiformula.Eval e ε φ ↔
      Semiformula.Eval (Subtype.val ∘ e) (Subtype.val ∘ ε) (AC.Ch15.relativize C φ) :=
  AC.Ch15.eval_relativize C φ e ε

end AC.Ch27
