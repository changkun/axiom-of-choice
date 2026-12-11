import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Data.Set.Card

/-!
# 第 0.6 节 线性代数与抽象代数（定理 0.6.1 至 0.6.3）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。本文件的三个定理在正文中都是〔ZF〕。

* 定理 0.6.1：按正文的证明，在张成 `V` 的子集中取元素个数最小的一个。基写成第 6 章的样子：
  子集 `B` 线性无关（`LinearIndepOn K id B`）并且张成 `V`（`Submodule.span K B = ⊤`）。
* 定理 0.6.2：字是 `List (X × Bool)`，`(x, true)` 和 `(x, false)` 代表 `x` 和 `x⁻¹`。
  一步消去是 Mathlib 的 `FreeGroup.Red.Step`，反复消去是 `FreeGroup.Red`，约化字是
  `FreeGroup.IsReduced`。引用 Mathlib 的 `FreeGroup.Red.church_rosser`、`FreeGroup.toWord`
  和 `FreeGroup.lift`。约化字的群 `ReducedWord X` 由约化字与 `FreeGroup X` 之间的双射得到。
* 定理 0.6.3：按正文的证明。
-/

namespace AC.Sec06

universe u v

open Submodule in
/-- 定理 0.6.1：域 `K` 上的向量空间 `V` 由有限集 `S` 张成，则 `S` 有一个子集 `B` 是 `V` 的基。 -/
theorem exists_basis_subset_of_finite {K : Type u} {V : Type v} [Field K] [AddCommGroup V]
    [Module K V] (S : Set V) (hS : S.Finite) (hspan : span K S = ⊤) :
    ∃ B ⊆ S, LinearIndepOn K id B ∧ span K B = ⊤ := by
  classical
  -- `P n`：`S` 有一个张成 `V` 的子集，恰有 `n` 个元素。`S` 本身是一个。
  let P : ℕ → Prop := fun n => ∃ B ⊆ S, span K B = ⊤ ∧ B.ncard = n
  have hP : ∃ n, P n := ⟨S.ncard, S, subset_rfl, hspan, rfl⟩
  -- 取元素个数最小的一个 `B`。
  obtain ⟨B, hBS, hBspan, hBn⟩ := Nat.find_spec hP
  refine ⟨B, hBS, ?_, hBspan⟩
  -- 设 `B` 线性相关：有 `v ∈ B` 是 `B \ {v}` 中向量的线性组合。
  rw [linearIndepOn_iff_notMem_span]
  intro v hv hvspan
  change v ∈ span K (id '' (B \ {v})) at hvspan
  rw [Set.image_id] at hvspan
  -- 于是 `B \ {v}` 也张成 `V`，元素却更少，矛盾。
  have hspan' : span K (B \ {v}) = ⊤ := by
    rw [← hBspan, ← span_insert_eq_span hvspan, Set.insert_sdiff_singleton,
      Set.insert_eq_of_mem hv]
  have hlt : (B \ {v}).ncard < Nat.find hP :=
    hBn ▸ Set.ncard_sdiff_singleton_lt_of_mem hv (hS.subset hBS)
  exact Nat.find_min hP hlt ⟨B \ {v}, Set.sdiff_subset.trans hBS, hspan', rfl⟩

/-- 定理 0.6.2 第 1 条前半：每个字反复消去到不能再消去为止，不论按什么次序，得到的约化字只有一个。 -/
theorem exists_unique_reduced {X : Type u} (L : List (X × Bool)) :
    ∃! L', FreeGroup.Red L L' ∧ FreeGroup.IsReduced L' := by
  classical
  have hred : FreeGroup.IsReduced (FreeGroup.reduce L) :=
    FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem
  refine ⟨FreeGroup.reduce L, ⟨FreeGroup.reduce.red, hred⟩, ?_⟩
  rintro L' ⟨hL', hL'red⟩
  -- 两种消去的结果可以再消去到同一个字；约化字不能再消去，所以两者相等。
  obtain ⟨L'', h1, h2⟩ := FreeGroup.Red.church_rosser hL' FreeGroup.reduce.red
  rw [hL'red.red_iff_eq] at h1
  rw [hred.red_iff_eq] at h2
  exact h1.symm.trans h2

/-- 第 0.6 节：集合 `X` 上的约化字，即不含相邻的 `x x⁻¹` 或 `x⁻¹ x` 的字。 -/
def ReducedWord (X : Type u) : Type u := {L : List (X × Bool) // FreeGroup.IsReduced L}

/-- 定理 0.6.2 的证明所用：约化字与 Mathlib 的自由群 `FreeGroup X` 之间的双射。 -/
noncomputable def reducedWordEquiv (X : Type u) : ReducedWord X ≃ FreeGroup X := by
  classical
  exact
    { toFun := fun w => FreeGroup.mk w.1
      invFun := fun g => ⟨g.toWord, FreeGroup.isReduced_toWord⟩
      left_inv := fun w => Subtype.ext (by
        change (FreeGroup.mk w.1).toWord = w.1
        rw [FreeGroup.toWord_mk, w.2.reduce_eq])
      right_inv := fun _ => FreeGroup.mk_toWord }

/-- 定理 0.6.2 第 1 条：约化字全体组成群，乘法和单位元见 `ReducedWord.red_mul`、`ReducedWord.one_val`。 -/
noncomputable instance ReducedWord.instGroup (X : Type u) : Group (ReducedWord X) :=
  (reducedWordEquiv X).group

/-- 定理 0.6.2 第 1 条：两个约化字的乘积是把它们连写、再反复消去得到的约化字。 -/
theorem ReducedWord.red_mul {X : Type u} (u v : ReducedWord X) :
    FreeGroup.Red (u.1 ++ v.1) (u * v).1 := by
  classical
  have h : (u * v).1 = FreeGroup.toWord (FreeGroup.mk u.1 * FreeGroup.mk v.1) := rfl
  rw [h, FreeGroup.mul_mk, FreeGroup.toWord_mk]
  exact FreeGroup.reduce.red

/-- 定理 0.6.2 第 1 条：这个群的单位元是空字。 -/
theorem ReducedWord.one_val {X : Type u} : (1 : ReducedWord X).1 = [] := by
  classical
  exact FreeGroup.toWord_one

/-- 定理 0.6.2 第 2 条中的单字母约化字 `x`。 -/
def ReducedWord.of {X : Type u} (x : X) : ReducedWord X := ⟨[(x, true)], FreeGroup.IsReduced.singleton⟩

/-- 定理 0.6.2 第 2 条：对群 `G` 和 `g : X → G`，恰有一个同态 `h` 使每个 `x` 满足 `h x = g x`。 -/
theorem ReducedWord.exists_unique_hom {X : Type u} {G : Type v} [Group G] (g : X → G) :
    ∃! h : ReducedWord X →* G, ∀ x, h (ReducedWord.of x) = g x := by
  -- 约化字的群与 `FreeGroup X` 同构。
  let e : ReducedWord X ≃* FreeGroup X :=
    { reducedWordEquiv X with
      map_mul' := fun u v => (reducedWordEquiv X).apply_symm_apply _ }
  have he : ∀ x, e (ReducedWord.of x) = FreeGroup.of x := fun _ => rfl
  refine ⟨(FreeGroup.lift g).comp e.toMonoidHom, fun x => ?_, fun h hh => ?_⟩
  · simp [he]
  · ext w
    -- `h` 与 `e` 的逆复合，在每个 `FreeGroup.of x` 上取值 `g x`，所以就是 `FreeGroup.lift g`。
    have := FreeGroup.lift_unique (f := g) (h.comp e.symm.toMonoidHom)
      (fun x => by simp [← he, hh]) (x := e w)
    simpa using this

/-- 定理 0.6.3：交换环 `R` 的极大理想 `M` 是素理想。 -/
theorem isPrime_of_isMaximal {R : Type u} [CommRing R] (M : Ideal R) (hM : M.IsMaximal) :
    M.IsPrime := by
  refine ⟨hM.ne_top, fun {a b} hab => ?_⟩
  by_cases ha : a ∈ M
  · exact Or.inl ha
  right
  -- `J = {m + r a}` 是包含 `M` 和 `a` 的理想，真包含 `M`，所以 `1 ∈ J`。
  have hJ : M ⊔ Ideal.span {a} = ⊤ := by
    refine hM.out.2 _ (lt_of_le_of_ne le_sup_left fun h => ha ?_)
    rw [h]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
  have h1 : (1 : R) ∈ M ⊔ Ideal.span {a} := hJ ▸ Submodule.mem_top
  obtain ⟨m, hm, y, hy, hmy⟩ := Submodule.mem_sup.1 h1
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  -- `b = m b + r (a b)`，两项都属于 `M`。
  have hb : b = b * m + r * (a * b) := by
    calc b = b * (m + r * a) := by rw [hmy, mul_one]
      _ = b * m + r * (a * b) := by ring
  rw [hb]
  exact M.add_mem (M.mul_mem_left b hm) (M.mul_mem_left r hab)

end AC.Sec06
