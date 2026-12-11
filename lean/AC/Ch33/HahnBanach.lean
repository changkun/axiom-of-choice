import AC.Ch09.HahnBanach
import AC.Ch33.Basic

/-!
# Hahn–Banach 定理的无点形式与达到范数的泛函（定理 33.6、推论 33.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 定理 33.6：`PointfreeHahnBanach`，只有陈述。Mathlib 没有由生成元和关系给出框架的构造，
  框架 `𝐅𝐧(E)` 由正文所说的性质刻画（`IsFnFrame`）：四条关系 `FnRelations` 成立，并且对每个
  满足四条关系的 `g` 恰有一个框架同态。
* 推论 33.1：`exists_norm_attaining_of_ultrafilterLemma`，以超滤子引理为假设，照推论 9.1 的路线
  由第 9 章的 `AC.Ch09.exists_dual_vector_of_ultrafilterLemma` 得到，不经过 `𝐅𝐧(E)`。
-/

namespace AC.Ch33

universe u v

open Order

/-- 33.5 节：框架 `F` 中的一族元素 `gen y q`（正文的 `[λy<q]`，`y ∈ E`，`q` 是有理数）满足
`𝐅𝐧(E)` 的四条关系，其中 `[q<λy]` 是 `[λ(-y)<-q]`。 -/
def FnRelations {E : Type u} [NormedAddCommGroup E] {F : Type v} [Frame F] (gen : E → ℚ → F) :
    Prop :=
  (∀ y (q : ℚ), gen y q ⊓ gen (-y) (-q) = ⊥) ∧
    (∀ y z (r s : ℚ), gen (y + z) (r + s) ≤ gen y r ⊔ gen z s) ∧
    (∀ y, ‖y‖ < 1 → gen y 1 = ⊤) ∧
    ∀ y (q : ℚ), gen y q = ⨆ (q' : ℚ) (_ : q' < q), gen y q'

/-- 33.5 节：框架 `F` 连同 `gen` 是由生成元 `[λy<q]` 和四条关系给出的框架 `𝐅𝐧(E)`：四条关系
成立，并且对 `Type z` 中的每个框架 `M` 和满足四条关系的 `g`，恰有一个框架同态 `h : F → M`
使 `h ∘ gen = g`。 -/
def IsFnFrame.{z, u', v'} {E : Type u'} [NormedAddCommGroup E] {F : Type v'} [Frame F]
    (gen : E → ℚ → F) : Prop :=
  FnRelations gen ∧ ∀ (M : Type z) [Frame M] (g : E → ℚ → M), FnRelations g →
    ∃! h : FrameHom F M, ∀ y q, h (gen y q) = g y q

/-- 定理 33.6（Hahn–Banach 定理的无点形式）：设 `E` 是实赋范空间。以 `𝐅𝐧(E)` 为框架的 locale
是紧的，`𝐅𝐧(E)` 是正则的；对 `y ∈ E` 和有理数 `q`，`[λy<q] = 1` 当且仅当 `‖y‖ < q`。 -/
def PointfreeHahnBanach : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Type u) [Frame F]
    (gen : E → ℚ → F), IsFnFrame.{u} gen →
      IsCompactElement (⊤ : F) ∧ IsRegular F ∧ ∀ y (q : ℚ), gen y q = ⊤ ↔ ‖y‖ < q

/-- 推论 33.1：设超滤子引理成立，`E` 是实赋范空间，`x ∈ E`。则有范数不超过 `1` 的有界线性泛函
`f` 使 `f(x) = ‖x‖`。`x ≠ 0` 时由推论 9.1（第 9 章的 `exists_dual_vector_of_ultrafilterLemma`，
超滤子引理经 Hahn–Banach 定理），`x = 0` 时取 `f = 0`。 -/
theorem exists_norm_attaining_of_ultrafilterLemma (hUL : UltrafilterLemma.{u}) {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    ∃ f : E →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ f x = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨0, by simp, by simp [hx]⟩
  · obtain ⟨f, hf, hfx⟩ := AC.Ch09.exists_dual_vector_of_ultrafilterLemma hUL x hx
    exact ⟨f, hf.le, hfx⟩

end AC.Ch33
