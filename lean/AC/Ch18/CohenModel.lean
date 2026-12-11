import AC.Ch18.Symmetric
import AC.Ch18.Independence

/-!
# 基本 Cohen 模型（定义 18.10、定理 18.7、推论 18.2）

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

力迫偏序是 `Fn(ω × ω, 2)`。`ω` 的置换 `f` 按例 18.7 给出自同构 `rowPerm f`；`fixGroup M e` 由 `M` 中固定
`e` 的每个元素的置换给出的自同构组成，`e = ∅` 时它就是群 `𝒢`。定理 18.7 和推论 18.2 的四条写成值为命题
的定义，没有证明；推论 18.2 的四条用定理 18.8 的句子。
-/

namespace AC.Ch18

universe u

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 定义 18.10：力迫偏序 `Fn(ω × ω, 2)`。 -/
def cohenPoset : ForcingPoset.{u} := Fn (ZFSet.omega.prod ZFSet.omega)

/-- 例 18.7：`ω` 的置换 `f` 给出的 `Fn(ω × ω, 2)` 的自同构 `πp = {((f(n), m), i) : ((n, m), i) ∈ p}`，
即把第 `n` 行搬到第 `f(n)` 行。 -/
def rowPerm (f : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun p q => ∀ z, z ∈ q ↔ ∃ n n' m i, ZFSet.pair n n' ∈ f ∧
      ZFSet.pair (ZFSet.pair n m) i ∈ p ∧ z = ZFSet.pair (ZFSet.pair n' m) i)
    cohenPoset.carrier cohenPoset.carrier

/-- 定义 18.10：`fix(e)`：`M` 中使 `e` 的每个元素不动的 `ω` 的置换给出的自同构。`fixGroup M ∅` 是群 `𝒢`。 -/
def fixGroup (M e : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun π => ∃ f ∈ M, IsBijection ZFSet.omega ZFSet.omega f ∧ π = rowPerm f ∧
      ∀ n ∈ e, ZFSet.pair n n ∈ f)
    (ZFSet.powerset (cohenPoset.carrier.prod cohenPoset.carrier))

/-- 定义 18.10：`ℱ` 由 `M` 中 `𝒢` 的包含某个 `fix(e)` 的子群组成，`e` 是 `ω` 的有限子集。 -/
def cohenFilter (M : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun H => H ∈ M ∧ cohenPoset.IsAutGroup H ∧ ∃ e ⊆ ZFSet.omega,
      (e : Set ZFSet.{u}).Finite ∧ fixGroup M e ⊆ H)
    (ZFSet.powerset (fixGroup M ∅))

/-- 定义 18.10：`M` 上的脱殊滤子 `G` 给出的对称扩张 `N`，即基本 Cohen 模型。 -/
noncomputable def basicCohenModel (M G : ZFSet.{u}) : ZFSet.{u} :=
  cohenPoset.symExt M (fixGroup M ∅) (cohenFilter M) G

/-- 定理 18.7 所用：Cohen 实数的集合 `A = {c_n : n ∈ ω}`。 -/
noncomputable def cohenSet (G : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun n : ZFSet.omega.{u} => cohenReal G n.1

/-- 定理 18.7：设 `M` 是 ZFC 的可数传递模型，`N` 是 `M` 上的基本 Cohen 模型（`Fn(ω × ω, 2)` 和它的序属于
`M`），`A = {c_n : n ∈ ω}`。则 `A ∈ N`，`A ⊆ 𝒫(ω)`，并且在 `N` 中 `A` 是无穷集（`N` 中没有 `A` 与某个
自然数 `k` 之间的双射），没有从 `ω` 到 `A` 的单射。只有陈述，没有证明。 -/
def NoCountableSubsetInCohenModel : Prop :=
  ∀ M G : ZFSet.{u}, Ch15.IsCountableTransitiveModel 𝗭𝗙𝗖 M → cohenPoset.carrier ∈ M →
    cohenPoset.le ∈ M → cohenPoset.IsGeneric M G →
      cohenSet G ∈ basicCohenModel M G ∧ cohenSet G ⊆ ZFSet.powerset ZFSet.omega ∧
        (∀ k ∈ ZFSet.omega, ∀ f ∈ basicCohenModel M G, ¬IsBijection (cohenSet G) k f) ∧
        ∀ f ∈ basicCohenModel M G, ¬IsInjection ZFSet.omega (cohenSet G) f

/-- 推论 18.2 所用：句子 `σ` 在每个基本 Cohen 模型中成立：`M` 是 ZFC 的可数传递模型，`Fn(ω × ω, 2)` 和它的
序属于 `M`，`G` 是 `M` 上的脱殊滤子，`N` 非空并且 `(N, ∈)` 满足 `σ`。 -/
def HoldsInBasicCohenModels (σ : SetTheorySentence) : Prop :=
  ∀ M G : ZFSet.{u}, Ch15.IsCountableTransitiveModel 𝗭𝗙𝗖 M → cohenPoset.carrier ∈ M →
    cohenPoset.le ∈ M → cohenPoset.IsGeneric M G →
      (∃ x, x ∈ basicCohenModel M G) ∧
        ∀ [Nonempty (basicCohenModel M G : Set ZFSet.{u})],
          (basicCohenModel M G : Set ZFSet.{u})↓[ℒₛₑₜ] ⊧ σ

/-- 推论 18.2 第 1 条：在 `N` 中，`ℝ` 有一个 Dedekind 有限的无穷子集。由定理 2.7，Dedekind 有限就是没有从
`ω` 出发的单射。只有陈述，没有证明。 -/
def CohenModelDedekindFinite : Prop := HoldsInBasicCohenModels.{u} infiniteRealsWithoutCountable

/-- 推论 18.2 第 2 条：在 `N` 中，`ℝ` 不能良序化。只有陈述，没有证明。 -/
def CohenModelNotWellOrderable : Prop := HoldsInBasicCohenModels.{u} (∼realsWellOrderable)

/-- 推论 18.2 第 3 条：在 `N` 中，`AC_ω(ℝ)` 不成立。只有陈述，没有证明。 -/
def CohenModelNotACOmegaReals : Prop := HoldsInBasicCohenModels.{u} (∼acOmegaReals)

/-- 推论 18.2 第 4 条：在 `N` 中，选择公理不成立。只有陈述，没有证明。 -/
def CohenModelNotChoice : Prop := HoldsInBasicCohenModels.{u} (∼Axiom.choice)

end AC.Ch18
