import ACStrict.Basic

/-!
# Diaconescu 定理（定理 30.1）

本库的其他文件把排中律写成假设 `em`；这里排中律是结论。定理的假设是 `ACStrict.Basic`
的选择公理 `AxiomOfChoice`，证明照书中的论证，每一步都不用排中律。书中理论 `T` 的公理
在 Lean 中由下面的原理承担：

* 集合 `2 = {0, 1}`：类型 `ULift Bool` 中两个不同的元素 `z`、`o` 组成的集合，写成谓词。
  `z ≠ o` 由 `Bool` 的两个构造子不同得到，不用公理。
* 分离模式：集合 `A`、`B` 直接写成谓词，在类型论中不需要公理。
* 配对公理：`X = {A, B}` 写成子类型 `{S // S = A ∨ S = B}`，它的元素是 `A` 和 `B`。
* 外延公理：两个谓词在每一点等价则相等，由命题外延性 `propext` 和函数外延性 `funext`
  得到；Lean 由 `Quot.sound` 证明 `funext`。所以公理报告是 `propext` 和 `Quot.sound`。
* 选择函数的单值性：`IsGraph` 中的唯一性。

Lean 自己的排中律 `Classical.em` 用同样的论证由 `Classical.choice` 推出。这里的选择
不是 Lean 的内置算子，而是关于函数图像的假设 `AxiomOfChoice`。
-/

namespace ACStrict

universe u

/-- 定理 30.1（Diaconescu 定理）：选择公理推出排中律，对每个命题 `p` 有 `p ∨ ¬p`。 -/
theorem diaconescu (hAC : AxiomOfChoice.{u}) (p : Prop) : p ∨ ¬p := by
  -- 引理 30.1 的 `0`、`1`：类型 `ULift Bool` 中两个不同的元素。
  let z : ULift.{u} Bool := ⟨false⟩
  let o : ULift.{u} Bool := ⟨true⟩
  have hzo : z ≠ o := fun h => Bool.noConfusion (congrArg ULift.down h)
  -- (1) 由分离模式：`A = {x ∈ 2 : x = 0 ∨ p}`，`B = {x ∈ 2 : x = 1 ∨ p}`。
  let A : ULift.{u} Bool → Prop := fun x => (x = z ∨ x = o) ∧ (x = z ∨ p)
  let B : ULift.{u} Bool → Prop := fun x => (x = z ∨ x = o) ∧ (x = o ∨ p)
  -- (2) 由配对公理：`X = {A, B}`，它的元素都非空。
  let X := {S : ULift.{u} Bool → Prop // S = A ∨ S = B}
  have hne : ∀ S : X, ∃ x, S.1 x := by
    intro S
    obtain ⟨S, hS⟩ := S
    cases hS with
    | inl h =>
      subst h
      exact ⟨z, Or.inl rfl, Or.inl rfl⟩
    | inr h =>
      subst h
      exact ⟨o, Or.inr rfl, Or.inl rfl⟩
  -- (3) 由选择公理：`X` 上的选择函数 `f`，以图像 `F` 给出。
  obtain ⟨F, hF, hFS⟩ := hAC X (ULift.{u} Bool) (fun S x => S.1 x) hne
  let a : X := ⟨A, Or.inl rfl⟩
  let b : X := ⟨B, Or.inr rfl⟩
  obtain ⟨fa, hfa, _⟩ := hF a
  obtain ⟨fb, hfb, hfbu⟩ := hF b
  -- (4) `f(A) ∈ A`，`f(B) ∈ B`。
  have hA : fa = z ∨ p := (hFS a fa hfa).2
  have hB : fb = o ∨ p := (hFS b fb hfb).2
  cases hA with
  | inr hp => exact Or.inl hp -- (5) `p` 成立。
  | inl hA =>
    cases hB with
    | inr hp => exact Or.inl hp -- (5) `p` 成立。
    | inl hB =>
      -- (6) `f(A) = 0`，`f(B) = 1`。下面证明 `¬p`。
      refine Or.inr fun hp => ?_
      -- 外延公理：`p` 成立时 `A` 与 `B` 的元素相同，所以 `A = B`。
      have hAB : A = B :=
        funext fun x => propext ⟨fun h => ⟨h.1, Or.inr hp⟩, fun h => ⟨h.1, Or.inr hp⟩⟩
      have hab : a = b := Subtype.ext hAB
      -- 单值性：`f(A) = f(B)`，即 `0 = 1`，矛盾。
      have hfa' : F b fa := hab ▸ hfa
      exact hzo (hA.symm.trans ((hfbu fa hfa').trans hB))

/-- info: 'ACStrict.diaconescu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms diaconescu

end ACStrict
