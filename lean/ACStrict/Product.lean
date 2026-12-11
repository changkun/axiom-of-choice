import ACStrict.Basic

/-!
# 选择公理与"非空集合的乘积非空"等价（定理 1.3）

集合 `A i` 写成类型。乘积 `∏ i, A i`（定义 1.2）的元素是一个函数，它在每个 `i` 处
取 `A i` 中的一个值。按本库的约定，这个函数以图像给出：`F i a` 表示它在 `i` 处取值 `a`。

* `productNonempty_of_ac`：定理 1.3。并集 `⋃ i, A i` 写成不交并 `Σ i, A i`，
  对它的子集族 `{x | x.1 = i}` 用选择公理。
* `ac_of_productNonempty`：定理 1.3 的反方向。取 `A i = {x // S i x}`，
  乘积的一个元素就是选择函数。

两个方向都不用排中律。
-/

namespace ACStrict

universe u

/-- 定理 1.3 的命题（乘积非空）：若每个 `A i` 非空，则乘积 `∏ i, A i` 中有一个元素。
这个元素以图像给出：对每个 `i` 恰有一个 `a : A i` 使 `F i a` 成立。 -/
def ProductNonempty : Prop :=
  ∀ (I : Type u) (A : I → Type u), (∀ i, Nonempty (A i)) →
    ∃ F : (i : I) → A i → Prop, ∀ i, ∃ a, F i a ∧ ∀ a', F i a' → a' = a

/-- 定理 1.3（乘积非空）：选择公理推出非空集合的乘积非空。
把选择公理用于不交并 `Σ i, A i` 中的集合族 `S i = {x | x.1 = i}`。 -/
theorem productNonempty_of_ac (hAC : AxiomOfChoice.{u}) : ProductNonempty.{u} := by
  intro I A hA
  obtain ⟨F, hFg, hFS⟩ := hAC I (Sigma A) (fun i x => x.1 = i)
    (fun i => match hA i with | ⟨a⟩ => ⟨⟨i, a⟩, rfl⟩)
  refine ⟨fun i a => F i ⟨i, a⟩, ?_⟩
  intro i
  obtain ⟨⟨j, a⟩, hF, hu⟩ := hFg i
  have hj : j = i := hFS i ⟨j, a⟩ hF
  subst hj
  refine ⟨a, hF, ?_⟩
  intro a' ha'
  have h := hu ⟨j, a'⟩ ha'
  cases h
  rfl

/-- info: 'ACStrict.productNonempty_of_ac' does not depend on any axioms -/
#guard_msgs in #print axioms productNonempty_of_ac

/-- 定理 1.3 反方向：非空集合的乘积非空推出选择公理。
取 `A i = {x // S i x}`，乘积中的元素就是一个选择函数。 -/
theorem ac_of_productNonempty (hP : ProductNonempty.{u}) : AxiomOfChoice.{u} := by
  intro I α S hS
  obtain ⟨F, hF⟩ := hP I (fun i => {x : α // S i x})
    (fun i => match hS i with | ⟨x, hx⟩ => ⟨⟨x, hx⟩⟩)
  refine ⟨fun i x => ∃ hx : S i x, F i ⟨x, hx⟩, ?_, ?_⟩
  · intro i
    obtain ⟨⟨x, hx⟩, hFx, hu⟩ := hF i
    refine ⟨x, ⟨hx, hFx⟩, ?_⟩
    intro y ⟨hy, hFy⟩
    exact congrArg Subtype.val (hu ⟨y, hy⟩ hFy)
  · intro i x ⟨hx, _⟩
    exact hx

/-- info: 'ACStrict.ac_of_productNonempty' does not depend on any axioms -/
#guard_msgs in #print axioms ac_of_productNonempty

/-- 定理 1.3 与它的反方向：选择公理与"非空集合的乘积非空"等价。 -/
theorem ac_iff_productNonempty : AxiomOfChoice.{u} ↔ ProductNonempty.{u} :=
  ⟨productNonempty_of_ac, ac_of_productNonempty⟩

/-- info: 'ACStrict.ac_iff_productNonempty' does not depend on any axioms -/
#guard_msgs in #print axioms ac_iff_productNonempty

end ACStrict
