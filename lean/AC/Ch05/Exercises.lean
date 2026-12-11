import AC.Ch05.Cardinals

/-!
# 第 5 章的 Lean 题（习题 5.8）的解答

两个命题只用定理 5.12 的 `AC.Ch05.hartogs_spec`，不展开 `hartogs` 的定义。第一个是习题 5.6 的第一句，
第二个由第一个推出：等势的集合有相同的 Hartogs 数。
-/

namespace AC.Ch05.Exercises

universe u

open AC.Ch05

/-- 习题 5.8 第 1 题（习题 5.6 第一句）：存在从 `X` 到 `Y` 的单射时，`ℵ(X) ≤ ℵ(Y)`。 -/
theorem hartogs_mono {X Y : Type u} (f : X ↪ Y) : hartogs X ≤ hartogs Y := by
  -- 比 `ℵ(X)` 小的序数能单射进 `X`，再经 `f` 单射进 `Y`，所以也比 `ℵ(Y)` 小。
  refine le_of_forall_lt fun o ho => ?_
  obtain ⟨g⟩ := ((hartogs_spec X).1 o).1 ho
  exact ((hartogs_spec Y).1 o).2 ⟨g.trans f⟩

/-- 习题 5.8 第 2 题：等势的集合有相同的 Hartogs 数。 -/
theorem hartogs_congr {X Y : Type u} (e : X ≃ Y) : hartogs X = hartogs Y :=
  le_antisymm (hartogs_mono e.toEmbedding) (hartogs_mono e.symm.toEmbedding)

end AC.Ch05.Exercises
