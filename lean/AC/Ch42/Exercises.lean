import AC.Ch42.Ultrafilter

/-!
# 第 42 章的 Lean 题（习题 42.9）

习题 42.3 第 (2) 问的 Lean 形式：`𝓤` 是 `ℕ` 上的非主超滤子时，两个偏好组合只在有限多个选民处
不同，`F_𝓤` 给出同样的集体偏好。
-/

namespace AC.Ch42.Exercises

open Set Filter

/-- 习题 42.9（习题 42.3 第 (2) 问）：`𝓤` 是 `ℕ` 上的非主超滤子，偏好组合 `P`、`Q` 只在有限多个选民处
不同，则 `F_𝓤(P) = F_𝓤(Q)`。 -/
theorem swfOf_eq_of_finite {X : Type*} (U : Ultrafilter ℕ) (hU : ¬ Ch12.IsPrincipal U)
    (P Q : ℕ → LO X) (h : {i | P i ≠ Q i}.Finite) : swfOf U P = swfOf U Q := by
  -- 由定理 12.1 第 3 条，两个组合相同的选民组成的集合 `D` 属于 `𝓤`。
  have hD : {i | P i = Q i} ∈ U := by
    refine Ch12.mem_of_compl_finite U hU (h.subset fun i hi => ?_)
    simpa using hi
  -- `I_P(x, y) ∩ D ⊆ I_Q(x, y)`，反过来也一样。
  refine LO.ext (funext fun x => funext fun y => propext ?_)
  show voters P x y ∈ U ↔ voters Q x y ∈ U
  constructor
  · intro hP
    refine mem_of_superset (inter_mem hP hD) ?_
    rintro i ⟨hi, he⟩
    show (Q i).rel x y
    rw [← show P i = Q i from he]
    exact hi
  · intro hQ
    refine mem_of_superset (inter_mem hQ hD) ?_
    rintro i ⟨hi, he⟩
    show (P i).rel x y
    rw [show P i = Q i from he]
    exact hi

end AC.Ch42.Exercises
