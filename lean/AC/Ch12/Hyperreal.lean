import Mathlib.Order.Filter.FilterProduct
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import AC.Ch12.Ultrafilter

/-!
# 超实数与非标准分析（第 12 章 12.5 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 定义 12.4：语言 `L_ℝ` 是 `LR`，`ℝ` 按字面解释成为 `L_ℝ` 结构。`ℝ` 对 `𝓤` 的超幂
  `StarReal 𝓤` 是实数列按 `𝓤` 的等价类，即 Mathlib 的 `(𝓤 : Filter ℕ).Germ ℝ`；它与
  Mathlib 的超积 `(𝓤 : Filter ℕ).Product fun _ => ℝ` 是同一个类型（`starReal_eq_ultrapower`）。
  `funMap_add` 等几条说明 `L_ℝ` 中加法、乘法、绝对值、`<` 和函数 `f` 的符号在超幂中的解释
  就是 `Germ` 上逐项定义的运算，`*f` 是 `Germ.map f`。Mathlib 的 `Hyperreal` 是取定一个
  非主超滤子 `hyperfilter ℕ` 时的同一个构造；本章的定理对任意非主超滤子 `𝓤` 陈述。
* 命题 12.2：Mathlib 的 `IsField` 只对半环陈述，所以加法逆元单独写成一项。有序域的公理中除
  "非零元有乘法逆元"以外的各条，引用 Mathlib 为 `Germ` 给出的实例：半环 `Filter.Germ.instSemiring`，
  乘法交换律所用的 `Filter.Germ.instNonUnitalCommRing`，顺序 `Filter.Germ.instPartialOrder`、
  `Filter.Germ.instLinearOrder` 和 `Filter.Germ.instIsStrictOrderedRing`，它们逐项验证，即正文的
  "不含量词的句子传到超幂"；加法逆元也逐项验证；乘法逆元照正文直接写出；正的无穷小照例 12.6。
* 定理 12.5、命题 12.3：照正文证明。这两条的证明不用非主的假设，假设的名字以下划线开头。
-/

namespace AC.Ch12

open Filter FirstOrder FirstOrder.Language Structure

/-! ### 语言 `L_ℝ` 与超实数（定义 12.4） -/

/-- 定义 12.4 之前的语言 `L_ℝ`：`n` 元函数符号是函数 `ℝⁿ → ℝ`，`0` 元的就是实数的常元；
`n` 元关系符号（`n ≥ 1`）是 `ℝⁿ` 的子集。 -/
def LR : Language.{0, 0} := ⟨fun n => (Fin n → ℝ) → ℝ, fun n => {_R : Set (Fin n → ℝ) // n ≠ 0}⟩

/-- 定义 12.4 之前：把每个符号解释为它所代表的对象，`ℝ` 成为 `L_ℝ` 结构。 -/
instance : LR.Structure ℝ where
  funMap F x := F x
  RelMap R x := x ∈ R.1

/-- 定义 12.4：`ℝ` 对 `ℕ` 上的超滤子 `𝓤` 的超幂，即实数列按 `𝓤` 的等价类，写成 Mathlib 的
`Germ`。 -/
abbrev StarReal (𝓤 : Ultrafilter ℕ) : Type := (𝓤 : Filter ℕ).Germ ℝ

/-- 定义 12.4：`StarReal 𝓤` 就是 `L_ℝ` 结构 `ℝ` 对 `𝓤` 的超幂（Mathlib 的超积 `Filter.Product`）。 -/
theorem starReal_eq_ultrapower (𝓤 : Ultrafilter ℕ) :
    StarReal 𝓤 = (𝓤 : Filter ℕ).Product fun _ : ℕ => ℝ :=
  rfl

variable {𝓤 : Ultrafilter ℕ}

/-- 定义 12.4：超幂中把符号 `F` 解释为逐项作用 `F`；用于下面几条。 -/
theorem funMap_ultrapower {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℕ → ℝ) :
    funMap (L := LR) (M := (𝓤 : Filter ℕ).Product fun _ : ℕ => ℝ) F
        (fun k => ((x k : ℕ → ℝ) : (𝓤 : Filter ℕ).Product fun _ : ℕ => ℝ)) =
      ((fun i => F fun k => x k i : ℕ → ℝ) : (𝓤 : Filter ℕ).Product fun _ : ℕ => ℝ) :=
  Ultraproduct.funMap_cast (L := LR) F x

/-- 定义 12.4 的验证用到：两个元素 `[f]`、`[g]` 组成的二元组。 -/
theorem vec2_eq (f g : ℕ → ℝ) :
    (![(f : StarReal 𝓤), (g : StarReal 𝓤)] : Fin 2 → (𝓤 : Filter ℕ).Product fun _ : ℕ => ℝ) =
      fun k => (((![f, g] : Fin 2 → ℕ → ℝ) k : ℕ → ℝ) : (𝓤 : Filter ℕ).Product fun _ : ℕ => ℝ) := by
  ext k
  fin_cases k <;> rfl

/-- 定义 12.4 的验证用到：一个元素 `[g]` 组成的一元组。 -/
theorem vec1_eq (g : ℕ → ℝ) :
    (![(g : StarReal 𝓤)] : Fin 1 → (𝓤 : Filter ℕ).Product fun _ : ℕ => ℝ) =
      fun k => (((![g] : Fin 1 → ℕ → ℝ) k : ℕ → ℝ) : (𝓤 : Filter ℕ).Product fun _ : ℕ => ℝ) := by
  ext k
  fin_cases k
  rfl

/-- 定义 12.4：加法的符号在超幂中的解释是 `StarReal 𝓤` 的加法。 -/
theorem funMap_add (x y : StarReal 𝓤) :
    funMap (L := LR) (M := (𝓤 : Filter ℕ).Product fun _ : ℕ => ℝ)
      (fun v : Fin 2 → ℝ => v 0 + v 1) ![x, y] = x + y := by
  induction x using Germ.inductionOn with | h f =>
  induction y using Germ.inductionOn with | h g =>
  rw [vec2_eq, funMap_ultrapower]
  rfl

/-- 定义 12.4：乘法的符号在超幂中的解释是 `StarReal 𝓤` 的乘法。 -/
theorem funMap_mul (x y : StarReal 𝓤) :
    funMap (L := LR) (M := (𝓤 : Filter ℕ).Product fun _ : ℕ => ℝ)
      (fun v : Fin 2 → ℝ => v 0 * v 1) ![x, y] = x * y := by
  induction x using Germ.inductionOn with | h f =>
  induction y using Germ.inductionOn with | h g =>
  rw [vec2_eq, funMap_ultrapower]
  rfl

/-- 定义 12.4：函数 `f : ℝ → ℝ` 的符号在超幂中的解释 `*f` 是 `Germ.map f`，即逐项作用 `f`。 -/
theorem funMap_unary (f : ℝ → ℝ) (x : StarReal 𝓤) :
    funMap (L := LR) (M := (𝓤 : Filter ℕ).Product fun _ : ℕ => ℝ)
      (fun v : Fin 1 → ℝ => f (v 0)) ![x] = Germ.map f x := by
  induction x using Germ.inductionOn with | h g =>
  rw [vec1_eq, funMap_ultrapower]
  rfl

/-- 定义 12.4：绝对值的符号在超幂中的解释是 `StarReal 𝓤` 的绝对值。 -/
theorem funMap_abs (x : StarReal 𝓤) :
    funMap (L := LR) (M := (𝓤 : Filter ℕ).Product fun _ : ℕ => ℝ)
      (fun v : Fin 1 → ℝ => |v 0|) ![x] = |x| := by
  rw [funMap_unary, Germ.abs_def]

/-- 定义 12.4：实数 `r` 的常元在超幂中的解释是 `[c_r]`，即 `r` 在 `StarReal 𝓤` 中的像。 -/
theorem funMap_const (r : ℝ) :
    funMap (L := LR) (M := (𝓤 : Filter ℕ).Product fun _ : ℕ => ℝ)
      (fun _ : Fin 0 → ℝ => r) ![] = ((r : ℝ) : StarReal 𝓤) := by
  rw [show (![] : Fin 0 → (𝓤 : Filter ℕ).Product fun _ : ℕ => ℝ) =
      fun k => (((![] : Fin 0 → ℕ → ℝ) k : ℕ → ℝ) : (𝓤 : Filter ℕ).Product fun _ : ℕ => ℝ) from
    funext fun k => k.elim0, funMap_ultrapower]
  rfl

/-- 定义 12.4：关系 `<` 的符号在超幂中的解释是 `StarReal 𝓤` 的顺序：`[f] < [g]` 当且仅当
`{n | f n < g n} ∈ 𝓤`。 -/
theorem relMap_lt (x y : StarReal 𝓤) :
    RelMap (L := LR) (M := (𝓤 : Filter ℕ).Product fun _ : ℕ => ℝ)
      (⟨{v : Fin 2 → ℝ | v 0 < v 1}, two_ne_zero⟩ : LR.Relations 2) ![x, y] ↔ x < y := by
  induction x using Germ.inductionOn with | h f =>
  induction y using Germ.inductionOn with | h g =>
  rw [Germ.coe_lt]
  rw [vec2_eq]
  exact relMap_quotient_mk' (L := LR) (s := (𝓤 : Filter ℕ).productSetoid fun _ : ℕ => ℝ)
    (⟨{v : Fin 2 → ℝ | v 0 < v 1}, two_ne_zero⟩ : LR.Relations 2) ![f, g]

/-! ### 无穷小、有限与无穷接近（定义 12.4） -/

/-- 定义 12.4：超实数 `x` 是无穷小，即对每个实数 `r > 0` 都有 `|x| < r`。 -/
def IsInfinitesimal (x : StarReal 𝓤) : Prop := ∀ r : ℝ, 0 < r → |x| < (r : StarReal 𝓤)

/-- 定义 12.4：超实数 `x` 是有限的，即有实数 `r` 使 `|x| < r`。 -/
def IsFiniteHyperreal (x : StarReal 𝓤) : Prop := ∃ r : ℝ, |x| < (r : StarReal 𝓤)

/-- 定义 12.4：两个超实数无穷接近，即它们的差是无穷小。 -/
def InfClose (x y : StarReal 𝓤) : Prop := IsInfinitesimal (x - y)

/-! ### 命题 12.2 -/

/-- 命题 12.2 的证明：`[f] ≠ 0` 时，`f(n) ≠ 0` 的 `n` 组成 `𝓤` 的成员。 -/
theorem eventually_ne_zero_of_ne_zero {f : ℕ → ℝ} (hf : (f : StarReal 𝓤) ≠ 0) :
    ∀ᶠ n in (𝓤 : Filter ℕ), f n ≠ 0 := by
  refine Ultrafilter.eventually_not.2 fun h => hf ?_
  exact Germ.coe_eq.2 h

/-- 命题 12.2：设 `𝓤` 是 `ℕ` 上的非主超滤子。则 `*ℝ` 在 `+`、`·`、`<` 下是有序域：`0 ≠ 1`、
乘法交换、非零元有乘法逆元（`IsField`，Mathlib 只对半环陈述它），每个元素有加法逆元，加法和乘法与顺序
相容（`IsStrictOrderedRing`），顺序满足三歧性；实数之间的加法、乘法和顺序与在 `*ℝ` 中计算的
结果一致；`*ℝ` 含有正的无穷小。 -/
theorem starReal_orderedField (𝓤 : Ultrafilter ℕ) (h𝓤 : ¬ IsPrincipal 𝓤) :
    IsField (StarReal 𝓤) ∧ (∀ x : StarReal 𝓤, x + -x = 0) ∧ IsStrictOrderedRing (StarReal 𝓤) ∧
      (∀ x y : StarReal 𝓤, x < y ∨ x = y ∨ y < x) ∧
      (∀ r s : ℝ, ((r + s : ℝ) : StarReal 𝓤) = r + s) ∧
      (∀ r s : ℝ, ((r * s : ℝ) : StarReal 𝓤) = r * s) ∧
      (∀ r s : ℝ, (r : StarReal 𝓤) < s ↔ r < s) ∧
      ∃ η : StarReal 𝓤, 0 < η ∧ IsInfinitesimal η := by
  refine ⟨⟨⟨0, 1, ?_⟩, mul_comm, ?_⟩, ?_, inferInstance, lt_trichotomy, fun r s => rfl,
    fun r s => rfl, fun r s => Germ.const_lt_iff, ?_⟩
  · -- `0 ≠ 1`：`{n | 0 = 1}` 是空集，不属于 `𝓤`。
    exact (Germ.const_inj (l := (𝓤 : Filter ℕ))).not.2 zero_ne_one
  · -- 逆元直接写出：`f(n) ≠ 0` 时 `g(n) = 1 / f(n)`，否则 `g(n) = 0`。
    intro a ha
    induction a using Germ.inductionOn with | h f =>
    refine ⟨((fun n => if f n = 0 then 0 else 1 / f n : ℕ → ℝ) : StarReal 𝓤), ?_⟩
    -- `{n | f(n) g(n) = 1}` 包含 `{n | f(n) ≠ 0}`，后者属于 `𝓤`。
    refine Germ.coe_eq.2 ((eventually_ne_zero_of_ne_zero ha).mono fun n hn => ?_)
    simp [hn]
  · -- 加法逆元：`x + (-x) = 0` 在 `ℝ` 中逐项成立，所以在超幂中成立。
    intro x
    induction x using Germ.inductionOn with | h f =>
    exact Germ.coe_eq.2 (Eventually.of_forall fun n => add_neg_cancel (f n))
  · -- 正的无穷小 `η = [n ↦ 1/(n+1)]`（例 12.6）。
    refine ⟨((fun n : ℕ => 1 / ((n : ℝ) + 1) : ℕ → ℝ) : StarReal 𝓤), ?_, ?_⟩
    · -- `{n | 1/(n+1) > 0} = ℕ`。
      exact Germ.coe_pos.2 (Eventually.of_forall fun n => by positivity)
    · -- 对 `r > 0`，`{n | 1/(n+1) < r}` 是余有限集，由定理 12.1 第 3 条属于 `𝓤`。
      intro r hr
      rw [Germ.abs_def, Germ.map_coe]
      refine Germ.coe_lt.2 (mem_of_compl_finite 𝓤 h𝓤 ?_)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
      refine (Set.finite_lt_nat (N + 1)).subset fun n hn => ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Function.comp_apply, not_lt] at hn
      by_contra hnN
      simp only [Set.mem_ofPred_eq, not_lt] at hnN
      have h₁ : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        gcongr
        exact_mod_cast (Nat.le_of_succ_le hnN)
      rw [abs_of_pos (by positivity)] at hn
      linarith

/-! ### 定理 12.5 -/

/-- 定理 12.5：设 `𝓤` 是 `ℕ` 上的非主超滤子。则每个有限的超实数 `x` 恰与一个实数无穷接近，
这个实数是 `x` 的标准部分。证明照正文，没有用到非主的假设。 -/
theorem existsUnique_standardPart (𝓤 : Ultrafilter ℕ) (_h𝓤 : ¬ IsPrincipal 𝓤) (x : StarReal 𝓤)
    (hx : IsFiniteHyperreal x) : ∃! t : ℝ, InfClose x t := by
  -- 实数的嵌入保持减法和绝对值，在实数上反映顺序。
  have hsub : ∀ a b : ℝ, ((a - b : ℝ) : StarReal 𝓤) = a - b := fun _ _ => rfl
  have habs : ∀ a : ℝ, ((|a| : ℝ) : StarReal 𝓤) = |(a : StarReal 𝓤)| := Germ.const_abs
  have hlt : ∀ a b : ℝ, (a : StarReal 𝓤) < b ↔ a < b := fun _ _ => Germ.const_lt_iff
  have hle : ∀ a b : ℝ, (a : StarReal 𝓤) ≤ b ↔ a ≤ b := fun _ _ => Germ.const_le_iff
  obtain ⟨ρ, hρ⟩ := hx
  -- 存在性：`A = {s | s < x}`，`t = sup A`。
  set A : Set ℝ := {s : ℝ | (s : StarReal 𝓤) < x} with hA
  set t := sSup A
  rw [abs_lt] at hρ
  -- `-ρ ∈ A`，`ρ` 是 `A` 的上界。由定理 0.4.6，`A` 有上确界 `t`。
  have hne : A.Nonempty := ⟨-ρ, by
    show ((-ρ : ℝ) : StarReal 𝓤) < x
    exact lt_of_eq_of_lt rfl hρ.1⟩
  have hbdd : BddAbove A := ⟨ρ, fun s hs => ((hlt s ρ).1 (hs.trans hρ.2)).le⟩
  -- 对每个实数 `δ > 0`，`|x - t| ≤ δ`。
  have hδ : ∀ δ : ℝ, 0 < δ → |x - (t : StarReal 𝓤)| ≤ (δ : StarReal 𝓤) := by
    intro δ hδ
    -- `t + δ ∉ A`，即 `x ≤ t + δ`。
    have h₁ : x ≤ ((t + δ : ℝ) : StarReal 𝓤) := by
      have : t + δ ∉ A := notMem_of_csSup_lt (by linarith) hbdd
      simpa [hA] using this
    -- `t - δ` 不是 `A` 的上界，所以有 `s ∈ A` 使 `t - δ < s < x`。
    obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup hne (show t - δ < t by linarith)
    have h₂ : ((t - δ : ℝ) : StarReal 𝓤) < x := ((hlt _ _).2 hts).trans hs
    rw [abs_le]
    constructor
    · rw [hsub] at h₂
      have : -(δ : StarReal 𝓤) = ((-δ : ℝ) : StarReal 𝓤) := rfl
      linarith
    · have : ((t + δ : ℝ) : StarReal 𝓤) = (t : StarReal 𝓤) + δ := rfl
      linarith
  -- 把 `δ` 换成 `δ/2`，得到 `|x - t| < δ`，所以 `x` 与 `t` 无穷接近。
  have hxt : InfClose x t := by
    intro δ hδ0
    calc |x - (t : StarReal 𝓤)| ≤ ((δ / 2 : ℝ) : StarReal 𝓤) := hδ (δ / 2) (by linarith)
      _ < (δ : StarReal 𝓤) := (hlt _ _).2 (by linarith)
  refine ⟨t, hxt, fun r hr => ?_⟩
  -- 唯一性：`r - t = (x - t) - (x - r)` 是两个无穷小的差。如果 `r ≠ t`，取 `ρ' = |r - t|`，
  -- 得到 `|r - t| < |r - t|`。
  by_contra hrt
  have hpos : 0 < |r - t| := abs_pos.2 (sub_ne_zero.2 hrt)
  have h₁ := hr (|r - t| / 2) (by linarith)
  have h₂ := hxt (|r - t| / 2) (by linarith)
  have h₃ : |((r - t : ℝ) : StarReal 𝓤)| < ((|r - t| / 2 + |r - t| / 2 : ℝ) : StarReal 𝓤) := by
    calc |((r - t : ℝ) : StarReal 𝓤)| = |(x - t) - (x - r)| := by rw [hsub]; ring_nf
      _ ≤ |x - t| + |x - r| := abs_sub _ _
      _ < _ := by
        have : ((|r - t| / 2 + |r - t| / 2 : ℝ) : StarReal 𝓤) =
          ((|r - t| / 2 : ℝ) : StarReal 𝓤) + ((|r - t| / 2 : ℝ) : StarReal 𝓤) := rfl
        rw [this]
        exact add_lt_add h₂ h₁
  rw [← habs, hlt] at h₃
  linarith

/-! ### 命题 12.3 -/

/-- 命题 12.3：设 `𝓤` 是 `ℕ` 上的非主超滤子，`f : ℝ → ℝ`，`a ∈ ℝ`。如果 `f` 在 `a` 处满足
ε–δ 条件，那么对每个无穷小 `dx`，`*f(a + dx)` 与 `f(a)` 无穷接近。`*f` 是 `Germ.map f`
（`funMap_unary`）。证明照正文，没有用到非主的假设。 -/
theorem infClose_map_of_continuousAt (𝓤 : Ultrafilter ℕ) (_h𝓤 : ¬ IsPrincipal 𝓤) (f : ℝ → ℝ)
    (a : ℝ) (hf : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - a| < δ → |f x - f a| < ε)
    (dx : StarReal 𝓤) (hdx : IsInfinitesimal dx) :
    InfClose (Germ.map f ((a : StarReal 𝓤) + dx)) (f a : StarReal 𝓤) := by
  induction dx using Germ.inductionOn with | h h =>
  intro ε hε
  -- 按假设取实数 `δ`。
  obtain ⟨δ, hδ, hfδ⟩ := hf ε hε
  -- `dx` 是无穷小，所以 `|dx| < δ`，即 `D = {n | |h(n)| < δ} ∈ 𝓤`。
  have hD : ∀ᶠ n in (𝓤 : Filter ℕ), |h n| < δ := by
    have := hdx δ hδ
    rw [Germ.abs_def, Germ.map_coe] at this
    exact Germ.coe_lt.1 this
  -- 对 `n ∈ D`，`|f(a + h(n)) - f(a)| < ε`，由超幂中运算和顺序的定义即得。
  have : Germ.map f ((a : StarReal 𝓤) + (h : StarReal 𝓤)) - (f a : StarReal 𝓤) =
      ((fun n => f (a + h n) - f a : ℕ → ℝ) : StarReal 𝓤) := rfl
  rw [this, Germ.abs_def, Germ.map_coe]
  refine Germ.coe_lt.2 (hD.mono fun n hn => ?_)
  exact hfδ (a + h n) (by simpa using hn)

end AC.Ch12
