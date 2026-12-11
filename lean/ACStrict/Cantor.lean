import ACStrict.Basic

/-!
# Cantor 定理（定理 0.5.7）

集合 `X` 的子集写成谓词 `S : X → Prop`，幂集 `𝒫(X)` 写成谓词的类型 `X → Prop`。
函数写成图像，与 `ACStrict.Basic` 相同；这里另外定义单射和双射的图像，
两边的类型可以在不同的层。

* `IsInjection`、`IsBijection`：从 `X` 到 `Y` 的单射、双射，以图像给出。
  `CantorBernstein.lean` 也用它们。
* `cantor`：定理 0.5.7 第 1 条，没有从 `X` 到 `𝒫(X)` 的满射。
* `cantor_lt`：定理 0.5.7 第 2 条，`|X| < |𝒫(X)|`。

对角线集合 `D` 由 `F` 用一个公式写出，证明不用排中律。
-/

namespace ACStrict

universe u v

/-- 定义 0.5.1 中的单射，以图像给出：`F` 是从 `X` 到 `Y` 的函数的图像
（每个 `x` 恰有一个 `y` 使 `F x y`），并且不同的 `x` 对应不同的 `y`。 -/
def IsInjection {X : Type u} {Y : Type v} (F : X → Y → Prop) : Prop :=
  (∀ x, ∃ y, F x y ∧ ∀ y', F x y' → y' = y) ∧ ∀ x x' y, F x y → F x' y → x = x'

/-- 定义 0.5.1 中的双射，以图像给出：`F` 是单射，并且每个 `y` 都是某个 `x` 的值。 -/
def IsBijection {X : Type u} {Y : Type v} (F : X → Y → Prop) : Prop :=
  IsInjection F ∧ ∀ y, ∃ x, F x y

/-- 定理 0.5.7 第 1 条（Cantor 定理）：没有从 `X` 到 `𝒫(X)` 的满射。
`F` 是函数的图像，`F x S` 读作 `f(x) = S`；对角线集合是 `D = {x | x ∉ f(x)}`。 -/
theorem cantor (X : Type u) :
    ¬ ∃ F : X → (X → Prop) → Prop, IsGraph F ∧ ∀ S, ∃ x, F x S := by
  intro ⟨F, hF, hsurj⟩
  -- `D x`：`x` 不属于 `f(x)`。
  let D : X → Prop := fun x => ∀ S, F x S → ¬ S x
  obtain ⟨d, hd⟩ := hsurj D
  -- `f(d) = D`，所以 `d ∈ D` 推出 `d ∉ D`。
  have hnot : ¬ D d := fun hD => hD D hd hD
  -- 反过来，`d ∉ D` 推出 `d ∈ D`：`f(d)` 的每个值都等于 `D`。
  have hyes : D d := by
    intro S hS hSd
    obtain ⟨T, _, huniq⟩ := hF d
    have hST : S = D := (huniq S hS).trans (huniq D hd).symm
    subst hST
    exact hnot hSd
  exact hnot hyes

/-- info: 'ACStrict.cantor' does not depend on any axioms -/
#guard_msgs in #print axioms cantor

/-- 定理 0.5.7 第 2 条（Cantor 定理）：`|X| < |𝒫(X)|`。`x ↦ {x}` 是单射，
`{x}` 写成谓词 `fun y => y = x`；由第 1 条，没有从 `X` 到 `𝒫(X)` 的双射。 -/
theorem cantor_lt (X : Type u) :
    (∃ F : X → (X → Prop) → Prop, IsInjection F) ∧
      ¬ ∃ F : X → (X → Prop) → Prop, IsBijection F := by
  refine ⟨⟨fun x S => S = fun y => y = x, ?_, ?_⟩, ?_⟩
  · intro x
    exact ⟨fun y => y = x, rfl, fun _ h => h⟩
  · -- `{x} = {x'}` 推出 `x = x'`：在 `x` 处比较两个谓词。
    intro x x' S hx hx'
    have h : (fun y => y = x) = (fun y => y = x') := hx.symm.trans hx'
    exact cast (congrFun h x) rfl
  · intro ⟨F, ⟨hgraph, _⟩, hsurj⟩
    exact cantor X ⟨F, hgraph, hsurj⟩

/-- info: 'ACStrict.cantor_lt' does not depend on any axioms -/
#guard_msgs in #print axioms cantor_lt

end ACStrict
