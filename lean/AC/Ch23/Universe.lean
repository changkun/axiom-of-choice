import AC.Ch23.Measurable
import AC.Ch23.Models

/-!
# 宇宙的初等嵌入与序数可定义集（定理 23.5、23.8、23.10 第 1 条、23.11、23.13 第 1、3 条、23.14）

本文件中正文的定理只写陈述，不含证明。它建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理
`Classical.choice`，所以这里 Lean 没有检查选择公理的使用。

陈述都在 Mathlib 的 `ZFSet` 中写出，与定理 23.6 一样，说的是 Lean 中造出的这一个 ZFC 的模型，
不是 ZFC 或 ZF 中的可证性。全体集合 `V` 是 `ZFSet`，写成结构 `(Set.univ : Set ZFSet)`；模型的类是
`ZFSet` 的子集，即 Mathlib 的 `ZFClass`；类函数是 Lean 的函数。Lean 的每个函数都满足含它的分离模式和
替换模式（`ZFSet.sep` 接受任何谓词，`ZFSet.range` 接受从集合的元素出发的任何函数），这正是正文对
ZFC(j) 中的 `j` 的要求。陈述对所有这样的 `j` 和 `M` 成立，不只对由公式定义的。

* `IsInnerModel`、`IsCrit`：定义 15.7 的内模型和定义 23.3 的临界点。初等嵌入是 Mathlib 的 `↪ₑ`，
  语言是 `setLanguage`。
* 定理 23.5：`MeasurableIffEmbedding`。
* 定义 23.5 和定理 23.8：`IsWoodin`、`WoodinMeasurablesBelow`、`WoodinInaccessible`。
* 定理 23.10 第 1 条：`KunenInconsistency`。定理 23.11：`SuzukiTheorem`。
* 定义 23.7、23.8 和定理 23.13 第 1、3 条：`IsOD`、`IsHOD`、`ODWellOrderDefinable`、`HODChoice`。
* 定义 23.9 和定理 23.14：`IsExtendible`、`HODDichotomy`。`HOD` 中的基数、奇异基数和可测基数写成
  `HOD` 的元素满足的条件：双射、函数和超滤子，以及超滤子所检验的子集和序列，都取 `HOD` 中的；
  余下的条件（是函数、是双射、包含、交、差）只含有界量词，对传递类 `HOD` 是绝对的。
  `isOD_toZFSet`（例 23.3 第 1 条）和 `isHOD_toZFSet` 证明序数属于 `OD` 和 `HOD`，由此 `HOD` 非空。
-/

namespace AC.Ch23

universe u

open scoped _root_.FirstOrder

section Embeddings

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 定理 23.5 和定义 23.5 所用（定义 15.7）：类 `M` 是内模型：传递，每个序数都属于 `M`，
并且 `(M, ∈)` 满足 ZF 的每条公理（Foundation 的 `𝗭𝗙`）。 -/
def IsInnerModel (M : Set ZFSet.{u}) : Prop :=
  (∀ x ∈ M, ∀ y ∈ x, y ∈ M) ∧ (∀ o : Ordinal.{u}, o.toZFSet ∈ M) ∧
    ∀ [Nonempty M], M↓[ℒₛₑₜ] ⊧* 𝗭𝗙

/-- 定义 23.3：初等嵌入 `j : V → M` 的临界点是 `κ`：小于 `κ` 的序数都被 `j` 映到自身，`κ` 不是。 -/
def IsCrit {M : Set ZFSet.{u}} (j : (Set.univ : Set ZFSet.{u}) ↪ₑ[setLanguage] M)
    (κ : Ordinal.{u}) : Prop :=
  (∀ o < κ, (j ⟨o.toZFSet, trivial⟩ : ZFSet) = o.toZFSet) ∧
    (j ⟨κ.toZFSet, trivial⟩ : ZFSet) ≠ κ.toZFSet

end Embeddings

/-- 定理 23.5（Scott、Keisler）的陈述：不可数基数 `κ` 是可测基数，当且仅当有内模型 `M` 和初等嵌入
`j : V → M`，使 `crit(j) = κ`。只有陈述，没有证明。 -/
def MeasurableIffEmbedding : Prop :=
  ∀ κ : Cardinal.{u}, Cardinal.aleph0 < κ →
    (IsMeasurable κ ↔ ∃ (M : Set ZFSet.{u}) (j : (Set.univ : Set ZFSet.{u}) ↪ₑ[setLanguage] M),
      IsInnerModel M ∧ IsCrit j κ.ord)

/-- 定义 23.5：基数 `δ` 是 Woodin 基数：对每个函数 `f : δ → δ`（`ZFSet.funs` 的元素），有 `κ < δ` 使
`f[κ] ⊆ κ`，并且有内模型 `M` 和初等嵌入 `j : V → M`，`crit(j) = κ`，`V_{j(f)(κ)} ⊆ M`。
`j(f)(κ) = η` 写成序对 `(κ, η)` 属于 `j(f)`。 -/
def IsWoodin (δ : Cardinal.{u}) : Prop :=
  ∀ f ∈ ZFSet.funs δ.ord.toZFSet δ.ord.toZFSet, ∃ κ < δ.ord,
    (∀ ξ < κ, ∀ η : Ordinal.{u}, ZFSet.pair ξ.toZFSet η.toZFSet ∈ f → η < κ) ∧
    ∃ (M : Set ZFSet.{u}) (j : (Set.univ : Set ZFSet.{u}) ↪ₑ[setLanguage] M),
      IsInnerModel M ∧ IsCrit j κ ∧
        ∀ η : Ordinal.{u}, ZFSet.pair κ.toZFSet η.toZFSet ∈ (j ⟨f, trivial⟩ : ZFSet) →
          ∀ x ∈ ZFSet.vonNeumann η, x ∈ M

/-- 定理 23.8 第 1 条的陈述：设 `δ` 是 Woodin 基数，则对每个 `α < δ`，有可测基数 `κ`
（定义 23.2）使 `α < κ < δ`。只有陈述，没有证明。 -/
def WoodinMeasurablesBelow : Prop :=
  ∀ δ : Cardinal.{u}, IsWoodin δ → ∀ α < δ.ord, ∃ κ : Cardinal.{u}, IsMeasurable κ ∧ α < κ.ord ∧ κ < δ

/-- 定理 23.8 第 2 条的陈述：Woodin 基数是不可达基数。只有陈述，没有证明。 -/
def WoodinInaccessible : Prop :=
  ∀ δ : Cardinal.{u}, IsWoodin δ → δ.IsInaccessible

/-- 定理 23.10 第 1 条的陈述：从 `V` 到自身的初等嵌入 `j` 都是恒等映射，即不存在非平凡的初等嵌入。
只有陈述，没有证明。 -/
def KunenInconsistency : Prop :=
  ∀ (j : (Set.univ : Set ZFSet.{u}) ↪ₑ[setLanguage] (Set.univ : Set ZFSet.{u})) (x : Set.univ),
    j x = x

/-- 定理 23.11（Suzuki）的陈述：设 `φ(x, y, z)` 是集合论语言中的公式，`p` 是集合。如果关系
`φ(·, ·, p)` 是初等嵌入 `j : V → V` 的图像，那么 `j` 是恒等映射。只有陈述，没有证明。 -/
def SuzukiTheorem : Prop :=
  ∀ (φ : setLanguage.Formula (Fin 3)) (p : ZFSet.{u})
    (j : (Set.univ : Set ZFSet.{u}) ↪ₑ[setLanguage] (Set.univ : Set ZFSet.{u})),
    (∀ x y : (Set.univ : Set ZFSet.{u}), φ.Realize ![x, y, ⟨p, trivial⟩] ↔ j x = y) →
      ∀ x, j x = x

/-- 定义 23.7：`x` 是序数可定义集：有序数 `γ`、公式 `φ(y, z₁, …, zₙ)` 和属于 `V_γ` 的序数
`α₁, …, αₙ`（即 `αᵢ < γ`），使 `x ∈ V_γ`，并且 `x` 是 `V_γ` 中唯一满足
`(V_γ, ∈) ⊨ φ(x, α₁, …, αₙ)` 的元素。 -/
def IsOD (x : ZFSet.{u}) : Prop :=
  ∃ (γ : Ordinal.{u}) (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1))) (α : Fin n → Ordinal.{u})
    (hα : ∀ i, (α i).toZFSet ∈ VStage γ),
    x ∈ VStage γ ∧
      ∀ y : VStage γ, φ.Realize (Fin.cons y fun i => ⟨(α i).toZFSet, hα i⟩) ↔ (y : ZFSet) = x

/-- 定义 23.8：`x` 是遗传序数可定义集：有包含 `x` 的传递集 `t`，它的元素都是序数可定义集。
包含 `{x}` 的最小传递集包含于每个这样的 `t`，所以这就是正文的定义。 -/
def IsHOD (x : ZFSet.{u}) : Prop :=
  ∃ t : ZFSet.{u}, t.IsTransitive ∧ x ∈ t ∧ ∀ y ∈ t, IsOD y

open _root_.FirstOrder.Language in
/-- 例 23.3 第 1 条：每个序数 `α` 是序数可定义集：它是 `V_{α+1}` 中唯一满足 `y = z` 的元素 `y`，
参数 `z` 取 `α`。 -/
theorem isOD_toZFSet (o : Ordinal.{u}) : IsOD o.toZFSet := by
  have hmem : o.toZFSet ∈ VStage (Order.succ o) := by
    show o.toZFSet ∈ ZFSet.vonNeumann (Order.succ o)
    rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
    exact Order.lt_succ o
  refine ⟨Order.succ o, 1, Term.equal (Term.var 0) (Term.var 1), ![o], fun i => by
    fin_cases i; exact hmem, hmem, fun y => ?_⟩
  rw [Formula.realize_equal, Term.realize_var, Term.realize_var, Subtype.ext_iff]
  rfl

/-- 定理 23.12 的证明思路：每个序数属于 `HOD`，传递集取 `α + 1`，它的元素都是序数。 -/
theorem isHOD_toZFSet (o : Ordinal.{u}) : IsHOD o.toZFSet := by
  refine ⟨(Order.succ o).toZFSet, (ZFSet.isOrdinal_toZFSet _).isTransitive,
    Ordinal.toZFSet_mem_toZFSet_iff.2 (Order.lt_succ o), fun y hy => ?_⟩
  obtain ⟨a, _, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
  exact isOD_toZFSet a

/-- 定理 23.13 第 3 条所用：`HOD` 非空，所以 `HODChoice` 中方括号里的条件总成立。 -/
theorem nonempty_hod : Nonempty {x : ZFSet.{u} | IsHOD x} := ⟨⟨_, isHOD_toZFSet 0⟩⟩

/-- 定理 23.13 第 1 条的陈述：有一个不含参数的公式 `φ(x, y)`，它定义的关系限制在 `OD` 上是良序。
只有陈述，没有证明。 -/
def ODWellOrderDefinable : Prop :=
  ∃ φ : setLanguage.Formula (Fin 2),
    IsWellOrder {x : ZFSet.{u} // IsOD x}
      fun x y => φ.Realize ![(⟨x.1, trivial⟩ : (Set.univ : Set ZFSet.{u})), ⟨y.1, trivial⟩]

/-! ### 定义 23.9 和定理 23.14 -/

/-- 定义 23.9：基数 `δ` 是可扩张基数：对每个 `η > δ`，有 `θ > η` 和从 `(V_{η+1}, ∈)` 到 `(V_{θ+1}, ∈)` 的
初等嵌入 `j`，小于 `δ` 的序数都被 `j` 映到自身，`j(δ)` 是大于 `η` 的序数。后一条推出 `j` 移动 `δ`，
所以这两条就是 `crit(j) = δ` 和 `j(δ) > η`。 -/
def IsExtendible (δ : Cardinal.{u}) : Prop :=
  ∀ η > δ.ord, ∃ θ > η, ∃ j : VStage (η + 1) ↪ₑ[setLanguage] VStage (θ + 1),
    (∀ x : VStage (η + 1), ∀ o < δ.ord, (x : ZFSet) = o.toZFSet → (j x : ZFSet) = x) ∧
    ∀ x : VStage (η + 1), (x : ZFSet) = δ.ord.toZFSet → ∃ o > η, (j x : ZFSet) = o.toZFSet

/-- 定理 23.14 所用：`f` 是从集合 `x` 到集合 `y` 的双射，函数是有序对的集合（`ZFSet.funs`）。 -/
def IsBijection (f x y : ZFSet.{u}) : Prop :=
  f ∈ ZFSet.funs x y ∧ (∀ b ∈ y, ∃ a ∈ x, ZFSet.pair a b ∈ f) ∧
    ∀ a ∈ x, ∀ a' ∈ x, ∀ b, ZFSet.pair a b ∈ f → ZFSet.pair a' b ∈ f → a = a'

/-- 定理 23.14 所用：序数 `ζ` 在 `HOD` 中是基数（初始序数）：`HOD` 中没有从更小的序数到 `ζ` 的双射。 -/
def IsHODCardinal (ζ : Ordinal.{u}) : Prop :=
  ∀ β < ζ, ∀ f : ZFSet.{u}, IsHOD f → ¬ IsBijection f β.toZFSet ζ.toZFSet

/-- 定理 23.14 所用：在 `HOD` 中 `γ` 是奇异基数（定义 19.2 相对于 `HOD`）：`γ` 无穷，在 `HOD` 中是基数，
并且 `HOD` 中有从某个 `β < γ` 到 `γ` 的函数，它的值在 `γ` 中无界，即 `γ` 在 `HOD` 中的共尾度小于 `γ`。 -/
def IsHODSingular (γ : Ordinal.{u}) : Prop :=
  Ordinal.omega0 ≤ γ ∧ IsHODCardinal γ ∧ ∃ β < γ, ∃ f : ZFSet.{u}, IsHOD f ∧
    f ∈ ZFSet.funs β.toZFSet γ.toZFSet ∧
      ∀ ξ < γ, ∃ a ζ : Ordinal.{u}, ξ ≤ ζ ∧ ZFSet.pair a.toZFSet ζ.toZFSet ∈ f

/-- 定理 23.14 所用：在 `HOD` 中 `ℓ` 是可测基数（定义 23.2 相对于 `HOD`）：`ℓ` 在 `HOD` 中是不可数基数，
并且有 `U ∈ HOD`，`HOD` 认为它是 `ℓ` 上 ℓ 完备的非主超滤子：`U` 的成员是 `ℓ` 的子集，`∅ ∉ U`，
`U` 对两个成员的交封闭，`HOD` 中的每个 `X ⊆ ℓ` 与它的补集有一个属于 `U`，
`HOD` 中包含 `U` 的成员的 `Y ⊆ ℓ` 属于 `U`，单元素集不属于 `U`，`HOD` 中由 `U` 的成员组成的序列 `(s ξ)_{ξ<γ}`（`0 < γ < ℓ`）的交属于 `U`。 -/
def IsHODMeasurable (ℓ : Ordinal.{u}) : Prop :=
  Ordinal.omega0 < ℓ ∧ IsHODCardinal ℓ ∧ ∃ U : ZFSet.{u}, IsHOD U ∧
    (∀ X ∈ U, X ⊆ ℓ.toZFSet) ∧ ∅ ∉ U ∧ (∀ X ∈ U, ∀ Y ∈ U, X ∩ Y ∈ U) ∧
    (∀ X : ZFSet.{u}, IsHOD X → X ⊆ ℓ.toZFSet → X ∈ U ∨ ℓ.toZFSet \ X ∈ U) ∧
    (∀ X ∈ U, ∀ Y : ZFSet.{u}, IsHOD Y → X ⊆ Y → Y ⊆ ℓ.toZFSet → Y ∈ U) ∧
    (∀ a : ZFSet.{u}, {a} ∉ U) ∧
    ∀ γ : Ordinal.{u}, γ ≠ 0 → γ < ℓ → ∀ s : ZFSet.{u}, IsHOD s → s ∈ ZFSet.funs γ.toZFSet U →
      ℓ.toZFSet.sep (fun x => ∀ a X, ZFSet.pair a X ∈ s → x ∈ X) ∈ U

/-- 定理 23.14（HOD 二分定理，Woodin）的陈述：设 `δ` 是可扩张基数，下面两条恰有一条成立（`Xor`）。
第 1 条：每个大于 `δ` 的奇异基数 `γ` 在 `HOD` 中也是奇异基数，并且在 `HOD` 中大于 `γ` 的最小基数是
`V` 中大于 `γ` 的最小基数 `Order.succ γ`。第 2 条：有 `κ > δ`，使每个大于 `κ` 的正则基数在 `HOD` 中
都是可测基数。只有陈述，没有证明。 -/
def HODDichotomy : Prop :=
  ∀ δ : Cardinal.{u}, IsExtendible δ →
    Xor (∀ γ : Cardinal.{u}, δ < γ → γ.IsSingular →
          IsHODSingular γ.ord ∧ IsLeast {ζ | γ.ord < ζ ∧ IsHODCardinal ζ} (Order.succ γ).ord)
      (∃ κ : Cardinal.{u}, δ < κ ∧ ∀ c : Cardinal.{u}, κ < c → c.IsRegular → IsHODMeasurable c.ord)

section HOD

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 定理 23.13 第 3 条的陈述：`(HOD, ∈)` 满足选择公理（Foundation 的 `𝗔𝗖`）。`HOD` 非空是 Foundation
谈论模型的前提，写成方括号中的条件（`nonempty_hod`）。只有陈述，没有证明。 -/
def HODChoice : Prop :=
  ∀ [Nonempty {x : ZFSet.{u} | IsHOD x}], {x : ZFSet.{u} | IsHOD x}↓[ℒₛₑₜ] ⊧* 𝗔𝗖

end HOD

end AC.Ch23
