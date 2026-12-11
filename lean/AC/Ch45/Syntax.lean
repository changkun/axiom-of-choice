import Mathlib.ModelTheory.Basic
import AC.Ch45.ChoiceFunctions

/-!
# ε 演算的语法和语义（定义 45.1，定义 45.2，定义 45.3）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

语言 `L` 是 Mathlib 的 `FirstOrder.Language`：`L.Functions n` 是 `n` 元函数符号，常元是 `0` 元函数符号，
`L.Relations n` 是 `n` 元关系符号。`L_ε` 的项 `ETerm L` 和公式 `EFormula L` 同时定义（两个互相引用的
归纳类型）。变元是自然数，按 de Bruijn 的办法编号：`∀`、`∃` 和 `ε` 约束它们下面的公式中的变元 `0`，
那个公式中的变元 `n + 1` 是外面的变元 `n`。这样代入不会让项中的变元落入量词的范围，定义 0.1.3 中给约束
变元改名的约定在这里不需要。`φ.inst t` 是正文的 `φ(t)`：把 `φ` 的变元 `0` 换成 `t`；`ψ.lift` 是把 `ψ`
的自由变元都加 1，`φ →ₑ ψ.lift` 中 `ψ` 不含 `φ` 的变元 `0`，这就是量词规则中"`x` 不在 `ψ` 中自由出现"。

* 定义 45.1：项、公式，重言式的实例，四类公理，ε 外延公理和它在不含量词的演算中的形式，形式证明
  `Deriv`，以及 ε 演算 `EpsProvable`、不含量词的 ε 演算 `QFProvable`、只用重言式和等词公理的演算
  `ElemProvable`、一阶逻辑的演算 `FOProvable`。
* 定义 45.2：ε 翻译 `EFormula.epsTr`。
* 定义 45.3：ε 结构中项的值 `ETerm.eval` 和满足关系 `EFormula.sat`；外延选择函数 `CF` 在
  `AC.Ch45.ChoiceFunctions` 中。
-/

namespace AC.Ch45

open FirstOrder FirstOrder.Language

universe u v w

/-- 定义 0.1.1 的二元联结词：且、或、蕴含、当且仅当。 -/
inductive Conn
  | and | or | imp | iff

/-- 定义 0.1.1 的量词：对每个、存在。 -/
inductive Quant
  | all | ex

mutual
/-- 定义 45.1：`L_ε` 的项。变元、函数符号作用于项，以及 ε 项 `εₑ φ`。 -/
inductive ETerm (L : Language.{u, v}) : Type (max u v)
  | var : ℕ → ETerm L
  | func {n : ℕ} : L.Functions n → (Fin n → ETerm L) → ETerm L
  | eps : EFormula L → ETerm L
/-- 定义 45.1：`L_ε` 的公式。原子公式 `t = u`、`R(t₁, …, tₙ)`，否定，二元联结词，量词。 -/
inductive EFormula (L : Language.{u, v}) : Type (max u v)
  | equal : ETerm L → ETerm L → EFormula L
  | rel {n : ℕ} : L.Relations n → (Fin n → ETerm L) → EFormula L
  | neg : EFormula L → EFormula L
  | bin : Conn → EFormula L → EFormula L → EFormula L
  | quant : Quant → EFormula L → EFormula L
end

variable {L : Language.{u, v}}

/-- 定义 0.1.2：原子公式 `t = u`。 -/
scoped infix:88 " =ₑ " => EFormula.equal
/-- 定义 0.1.2：`¬φ`。 -/
scoped prefix:max "¬ₑ " => EFormula.neg
/-- 定义 45.1：ε 项 `εx φ`，约束 `φ` 的变元 `0`。 -/
scoped prefix:max "εₑ " => ETerm.eps
/-- 定义 0.1.2：`φ ∧ ψ`。 -/
scoped infixr:70 " ∧ₑ " => EFormula.bin Conn.and
/-- 定义 0.1.2：`φ ∨ ψ`。 -/
scoped infixr:68 " ∨ₑ " => EFormula.bin Conn.or
/-- 定义 0.1.2：`φ → ψ`。 -/
scoped infixr:62 " →ₑ " => EFormula.bin Conn.imp
/-- 定义 0.1.2：`φ ↔ ψ`。 -/
scoped infix:61 " ↔ₑ " => EFormula.bin Conn.iff
/-- 定义 0.1.2：`∀ x φ`，约束 `φ` 的变元 `0`。 -/
scoped prefix:max "∀ₑ " => EFormula.quant Quant.all
/-- 定义 0.1.2：`∃ x φ`，约束 `φ` 的变元 `0`。 -/
scoped prefix:max "∃ₑ " => EFormula.quant Quant.ex

/-- 定义 45.1、45.3 所用：在序列 `f` 前面添一项 `a`：`0` 处是 `a`，`n + 1` 处是 `f n`。 -/
def scons {α : Sort*} (a : α) (f : ℕ → α) : ℕ → α
  | 0 => a
  | n + 1 => f n

/-! ## 改名与代入 -/

/-- 定义 45.1 的代入所用：进入一个约束变元时的改名：变元 `0` 不动，变元 `n + 1` 改为 `ρ n + 1`。 -/
def liftRen (ρ : ℕ → ℕ) : ℕ → ℕ := scons 0 fun n => ρ n + 1

mutual
/-- 定义 45.1 的代入所用：把项中的变元 `n` 改名为 `ρ n`。 -/
def ETerm.rename (ρ : ℕ → ℕ) : ETerm L → ETerm L
  | .var n => .var (ρ n)
  | .func f ts => .func f fun i => (ts i).rename ρ
  | .eps φ => .eps (φ.rename (liftRen ρ))
/-- 定义 45.1 的代入所用：把公式中的自由变元 `n` 改名为 `ρ n`。 -/
def EFormula.rename (ρ : ℕ → ℕ) : EFormula L → EFormula L
  | .equal t u => .equal (t.rename ρ) (u.rename ρ)
  | .rel R ts => .rel R fun i => (ts i).rename ρ
  | .neg φ => .neg (φ.rename ρ)
  | .bin c φ ψ => .bin c (φ.rename ρ) (ψ.rename ρ)
  | .quant q φ => .quant q (φ.rename (liftRen ρ))
end

/-- 定义 45.1 的代入所用：进入一个约束变元时的代入：变元 `0` 不动，变元 `n + 1` 换成 `σ n` 的变元都加 1 所得的项。 -/
def liftSub (σ : ℕ → ETerm L) : ℕ → ETerm L := scons (.var 0) fun n => (σ n).rename Nat.succ

mutual
/-- 定义 45.1 的代入所用：把项中的变元 `n` 同时换成项 `σ n`。 -/
def ETerm.subst (σ : ℕ → ETerm L) : ETerm L → ETerm L
  | .var n => σ n
  | .func f ts => .func f fun i => (ts i).subst σ
  | .eps φ => .eps (φ.subst (liftSub σ))
/-- 定义 45.1 的代入所用：把公式中的自由变元 `n` 同时换成项 `σ n`。 -/
def EFormula.subst (σ : ℕ → ETerm L) : EFormula L → EFormula L
  | .equal t u => .equal (t.subst σ) (u.subst σ)
  | .rel R ts => .rel R fun i => (ts i).subst σ
  | .neg φ => .neg (φ.subst σ)
  | .bin c φ ψ => .bin c (φ.subst σ) (ψ.subst σ)
  | .quant q φ => .quant q (φ.subst (liftSub σ))
end

/-- 定义 0.1.3 的代入 `φ(t)`：把 `φ` 的变元 `0` 换成 `t`，其余变元 `n + 1` 换成 `n`。 -/
def EFormula.inst (φ : EFormula L) (t : ETerm L) : EFormula L := φ.subst (scons t .var)

/-- 定义 45.1 的代入所用：项的变元都加 1。 -/
def ETerm.lift (t : ETerm L) : ETerm L := t.rename Nat.succ

/-- 定义 45.1 的量词规则所用：公式的自由变元都加 1：所得的公式不含变元 `0`。 -/
def EFormula.lift (φ : EFormula L) : EFormula L := φ.rename Nat.succ

/-! ## 不含量词、不含 ε 项、句子 -/

mutual
/-- 定义 45.1 中不含量词的 ε 演算所用：项中不出现量词，ε 项也只由不含量词的公式构成。 -/
def ETerm.QF : ETerm L → Prop
  | .var _ => True
  | .func _ ts => ∀ i, (ts i).QF
  | .eps φ => φ.QF
/-- 定义 45.1 中不含量词的 ε 演算所用：公式中不出现量词，其中的 ε 项也只由不含量词的公式构成。 -/
def EFormula.QF : EFormula L → Prop
  | .equal t u => t.QF ∧ u.QF
  | .rel _ ts => ∀ i, (ts i).QF
  | .neg φ => φ.QF
  | .bin _ φ ψ => φ.QF ∧ ψ.QF
  | .quant _ _ => False
end

mutual
/-- 定义 45.1：项中不出现 ε 项，即它是语言 `L` 的项。 -/
def ETerm.EpsFree : ETerm L → Prop
  | .var _ => True
  | .func _ ts => ∀ i, (ts i).EpsFree
  | .eps _ => False
/-- 定义 45.1：公式中不出现 ε 项，即它是语言 `L` 的公式。 -/
def EFormula.EpsFree : EFormula L → Prop
  | .equal t u => t.EpsFree ∧ u.EpsFree
  | .rel _ ts => ∀ i, (ts i).EpsFree
  | .neg φ => φ.EpsFree
  | .bin _ φ ψ => φ.EpsFree ∧ ψ.EpsFree
  | .quant _ φ => φ.EpsFree
end

mutual
/-- 定义 0.1.3 所用：项的自由变元都小于 `k`。 -/
def ETerm.ClosedAt : ℕ → ETerm L → Prop
  | k, .var n => n < k
  | k, .func _ ts => ∀ i, (ts i).ClosedAt k
  | k, .eps φ => φ.ClosedAt (k + 1)
/-- 定义 0.1.3 所用：公式的自由变元都小于 `k`。 -/
def EFormula.ClosedAt : ℕ → EFormula L → Prop
  | k, .equal t u => t.ClosedAt k ∧ u.ClosedAt k
  | k, .rel _ ts => ∀ i, (ts i).ClosedAt k
  | k, .neg φ => φ.ClosedAt k
  | k, .bin _ φ ψ => φ.ClosedAt k ∧ ψ.ClosedAt k
  | k, .quant _ φ => φ.ClosedAt (k + 1)
end

/-- 定义 0.1.3：句子，即没有自由变元的公式。 -/
def EFormula.IsSentence (φ : EFormula L) : Prop := φ.ClosedAt 0

/-! ## 重言式与公理（定义 45.1） -/

/-- 定义 45.1 第 1 条所用：命题逻辑的式子：由命题字母 `letter n` 和联结词组成。 -/
inductive PForm
  | letter : ℕ → PForm
  | neg : PForm → PForm
  | bin : Conn → PForm → PForm → PForm

/-- 定义 0.1.7 第 2 条：二元联结词的真值。 -/
def Conn.eval : Conn → Prop → Prop → Prop
  | .and, p, q => p ∧ q
  | .or, p, q => p ∨ q
  | .imp, p, q => p → q
  | .iff, p, q => (p ↔ q)

/-- 命题逻辑的式子在真假指派 `a` 下的值，按定义 0.1.7 第 2 条。 -/
def PForm.eval (a : ℕ → Prop) : PForm → Prop
  | .letter n => a n
  | .neg P => ¬ P.eval a
  | .bin c P Q => c.eval (P.eval a) (Q.eval a)

/-- 定义 45.1 第 1 条：重言式，即对命题字母的每一种真假指派都取真的式子。 -/
def PForm.IsTaut (P : PForm) : Prop := ∀ a : ℕ → Prop, P.eval a

/-- 定义 45.1 第 1 条所用：把式子中的命题字母 `n` 换成公式 `s n`。 -/
def PForm.inst (s : ℕ → EFormula L) : PForm → EFormula L
  | .letter n => s n
  | .neg P => ¬ₑ (P.inst s)
  | .bin c P Q => .bin c (P.inst s) (Q.inst s)

/-- 定义 45.1 第 1 条：重言式的实例，即把重言式中的命题字母换成公式所得的公式。 -/
def IsTautInst (φ : EFormula L) : Prop := ∃ (P : PForm) (s : ℕ → EFormula L), P.IsTaut ∧ P.inst s = φ

/-- 定义 45.1 第 2 条：等词公理 `t = t` 和 `t = u → (φ(t) ↔ φ(u))`。 -/
def IsEqAxiom (φ : EFormula L) : Prop :=
  (∃ t : ETerm L, φ = t =ₑ t) ∨ ∃ (t u : ETerm L) (ψ : EFormula L), φ = (t =ₑ u) →ₑ (ψ.inst t ↔ₑ ψ.inst u)

/-- 定义 45.1 第 3 条：量词公理 `φ(t) → ∃x φ(x)` 和 `∀x φ(x) → φ(t)`。 -/
def IsQuantAxiom (φ : EFormula L) : Prop :=
  (∃ (ψ : EFormula L) (t : ETerm L), φ = ψ.inst t →ₑ ∃ₑ ψ) ∨
    ∃ (ψ : EFormula L) (t : ETerm L), φ = (∀ₑ ψ) →ₑ ψ.inst t

/-- 定义 45.1 第 4 条：临界公式 `φ(t) → φ(εx φ(x))`。 -/
def IsCritical (φ : EFormula L) : Prop :=
  ∃ (ψ : EFormula L) (t : ETerm L), φ = ψ.inst t →ₑ ψ.inst (εₑ ψ)

/-- 定义 45.1：ε 外延公理 `∀x (φ(x) ↔ ψ(x)) → εx φ(x) = εx ψ(x)`。 -/
def IsExtAxiom (φ : EFormula L) : Prop :=
  ∃ ψ χ : EFormula L, φ = (∀ₑ (ψ ↔ₑ χ)) →ₑ (εₑ ψ =ₑ εₑ χ)

/-- 定义 45.1：不含量词的 ε 演算中的 ε 外延公理 `(φ(e₀) ↔ ψ(e₀)) → εx φ(x) = εx ψ(x)`，
其中 `e₀ = εx ¬(φ(x) ↔ ψ(x))`。 -/
def IsQFExtAxiom (φ : EFormula L) : Prop :=
  ∃ ψ χ : EFormula L, φ = (ψ.inst (εₑ ¬ₑ (ψ ↔ₑ χ)) ↔ₑ χ.inst (εₑ ¬ₑ (ψ ↔ₑ χ))) →ₑ (εₑ ψ =ₑ εₑ χ)

/-- 定义 0.1.4：以 `Ax` 为逻辑公理、由 `Γ` 出发的形式证明，写成可证的公式组成的最小集合。推理规则是分离规则，
`qr = true` 时还有两条量词规则：由 `φ(x) → ψ` 得到 `∃x φ(x) → ψ`，由 `ψ → φ(x)` 得到 `ψ → ∀x φ(x)`，
`x` 不在 `ψ` 中自由出现。 -/
inductive Deriv (Ax : EFormula L → Prop) (qr : Bool) (Γ : Set (EFormula L)) : EFormula L → Prop
  | hyp {φ} : φ ∈ Γ → Deriv Ax qr Γ φ
  | ax {φ} : Ax φ → Deriv Ax qr Γ φ
  | mp {φ ψ} : Deriv Ax qr Γ φ → Deriv Ax qr Γ (φ →ₑ ψ) → Deriv Ax qr Γ ψ
  | exRule {φ ψ} : qr = true → Deriv Ax qr Γ (φ →ₑ ψ.lift) → Deriv Ax qr Γ ((∃ₑ φ) →ₑ ψ)
  | allRule {φ ψ} : qr = true → Deriv Ax qr Γ (ψ.lift →ₑ φ) → Deriv Ax qr Γ (ψ →ₑ ∀ₑ φ)

/-- 定义 45.1：ε 演算的逻辑公理，`ext = true` 时含 ε 外延公理。 -/
def EpsAxiom (ext : Bool) (φ : EFormula L) : Prop :=
  IsTautInst φ ∨ IsEqAxiom φ ∨ IsQuantAxiom φ ∨ IsCritical φ ∨ (ext = true ∧ IsExtAxiom φ)

/-- 定义 45.1：`Γ ⊢_ε φ`，在 ε 演算中由 `Γ` 推出 `φ`；`ext = false` 时不用 ε 外延公理。 -/
def EpsProvable (ext : Bool) (Γ : Set (EFormula L)) (φ : EFormula L) : Prop :=
  Deriv (EpsAxiom ext) true Γ φ

/-- 定义 45.1：不含量词的 ε 演算的公理：第 1、2、4 类中不含量词的公式，`ext = true` 时还有不含量词的形式的
ε 外延公理。 -/
def QFAxiom (ext : Bool) (φ : EFormula L) : Prop :=
  φ.QF ∧ (IsTautInst φ ∨ IsEqAxiom φ ∨ IsCritical φ ∨ (ext = true ∧ IsQFExtAxiom φ))

/-- 定义 45.1：在不含量词的 ε 演算中由 `Γ` 推出 `φ`，推理规则只有分离规则。 -/
def QFProvable (ext : Bool) (Γ : Set (EFormula L)) (φ : EFormula L) : Prop :=
  Deriv (QFAxiom ext) false Γ φ

/-- 定理 45.6 结论中的演算：语言 `L` 中不含量词的重言式和等词公理，推理规则只有分离规则。 -/
def ElemAxiom (φ : EFormula L) : Prop := φ.QF ∧ φ.EpsFree ∧ (IsTautInst φ ∨ IsEqAxiom φ)

/-- 定理 45.6 的结论：`φ` 只用重言式、等词公理和分离规则就可证。 -/
def ElemProvable (φ : EFormula L) : Prop := Deriv ElemAxiom false ∅ φ

/-- 定义 45.1：第 1 至 3 类公理中语言 `L` 的公式，即一阶逻辑的公理化演算的逻辑公理。 -/
def FOAxiom (φ : EFormula L) : Prop := φ.EpsFree ∧ (IsTautInst φ ∨ IsEqAxiom φ ∨ IsQuantAxiom φ)

/-- 定理 45.7 的结论：在一阶逻辑中 `Γ ⊢ φ`，用第 1 至 3 类公理和三条推理规则（第 0.1 节）。 -/
def FOProvable (Γ : Set (EFormula L)) (φ : EFormula L) : Prop := Deriv FOAxiom true Γ φ

/-! ## ε 翻译（定义 45.2） -/

mutual
/-- 定义 45.2：项的 ε 翻译。 -/
def ETerm.epsTr : ETerm L → ETerm L
  | .var n => .var n
  | .func f ts => .func f fun i => (ts i).epsTr
  | .eps φ => .eps φ.epsTr
/-- 定义 45.2：公式的 ε 翻译。`(∃x φ)^ε = φ^ε(εx φ^ε)`，`(∀x φ)^ε = φ^ε(εx ¬φ^ε)`。 -/
def EFormula.epsTr : EFormula L → EFormula L
  | .equal t u => .equal t.epsTr u.epsTr
  | .rel R ts => .rel R fun i => (ts i).epsTr
  | .neg φ => .neg φ.epsTr
  | .bin c φ ψ => .bin c φ.epsTr ψ.epsTr
  | .quant .ex φ => φ.epsTr.inst (εₑ φ.epsTr)
  | .quant .all φ => φ.epsTr.inst (εₑ ¬ₑ φ.epsTr)
end

/-! ## ε 结构（定义 45.3） -/

section Semantics

variable {M : Type w} [L.Structure M]

mutual
/-- 定义 45.3：ε 结构 `(M, Φ)` 中项在变元取值 `v` 下的值。ε 项 `εy ψ` 的值是 `Φ(X)`，
`X` 是让 `y` 取 `b` 时满足 `ψ` 的 `b` 组成的集合。 -/
def ETerm.eval (Φ : Set M → M) : ETerm L → (ℕ → M) → M
  | .var n, v => v n
  | .func f ts, v => Structure.funMap f fun i => (ts i).eval Φ v
  | .eps φ, v => Φ {b | scons b v ∈ φ.den Φ}
/-- 定义 45.3：满足公式 `φ` 的变元取值组成的集合，条款与定义 0.1.7 相同。 -/
def EFormula.den (Φ : Set M → M) : EFormula L → Set (ℕ → M)
  | .equal t u => {v | t.eval Φ v = u.eval Φ v}
  | .rel R ts => {v | Structure.RelMap R fun i => (ts i).eval Φ v}
  | .neg φ => {v | v ∉ φ.den Φ}
  | .bin c φ ψ => {v | c.eval (v ∈ φ.den Φ) (v ∈ ψ.den Φ)}
  | .quant .all φ => {v | ∀ b, scons b v ∈ φ.den Φ}
  | .quant .ex φ => {v | ∃ b, scons b v ∈ φ.den Φ}
end

/-- 定义 45.3：满足关系 `(M, Φ) ⊨ φ[v]`：变元取值 `v` 满足 `φ`。 -/
def EFormula.sat (Φ : Set M → M) (φ : EFormula L) (v : ℕ → M) : Prop := v ∈ φ.den Φ

/-- 定义 45.3：公式 `φ` 在 ε 结构 `(M, Φ)` 中成立：在变元的每一组取值下都成立。对句子，这就是 `φ` 在 `(M, Φ)` 中成立。 -/
def Holds (Φ : Set M → M) (φ : EFormula L) : Prop := ∀ v : ℕ → M, φ.sat Φ v

end Semantics

end AC.Ch45
