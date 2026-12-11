import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import AC.Defs
import AC.Ch12.Ultrafilter
import AC.Sec06.Topology
import AC.Sec06.Measure
import AC.Ch10.Vitali
import AC.Ch38.Ultrafilter

/-!
# 代际公平（第 42 章 42.5 节：定义 42.4，定理 42.5 至 42.7）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 定义 42.4：效用流的取值写成带顺序的类型 `Y`，效用流是 `ℕ → Y`。正文的 `ℝ^ℕ` 取 `Y = ℝ`；
  `{0,1}^ℕ` 取 `Y = Bool`，`false`、`true` 是 `0`、`1`，`false < true`，与第 22、38 章的
  `ℕ → Bool` 是同一个空间；`[0,1]^ℕ` 取 `Y` 为实数的子类型 `Set.Icc (0 : ℝ) 1`。
  `IsSWO`、`Strict`、`StrongPareto`、`WeakPareto`、`IsFinitePerm`、`Anonymous` 照正文写。
* 定理 42.5：超滤子引理是显式假设，`ℕ` 上的非主超滤子由第 12 章的 `Ch12.exists_nonprincipal_nat`
  从它得到，证明照正文比较部分和。
* 定理 42.6：照正文的证明，`k(α)` 和 `f(α)` 都取满足条件的最小编号（`Nat.find`）。
* 定理 42.7：三条只有陈述，以依赖选择公理 `AC.DependentChoice` 为前提。
* 文件末尾的两个 `…_builtin` 声明（连同它们之间的 `countLE` 和 `odd_countLE_iff`）说明第 1、2 条的命题在 `AC` 中不用前提、也不用 `⪰` 就能证明：
  第 1 条取第 10 章的 Vitali 集，第 2 条取 Lean 中的一个非主超滤子。表中各行都不用它们。
-/

namespace AC.Ch42

open Set Function Filter

/-! ### 定义 42.4 -/

section Def

variable {Y : Type*} [Preorder Y]

/-- 定义 42.4：`ℕ → Y` 上的关系 `R`（`R x y` 读作 `x ⪰ y`）是社会福利序：自反、传递，任意两个
效用流可以比较。 -/
def IsSWO (R : (ℕ → Y) → (ℕ → Y) → Prop) : Prop :=
  (∀ x, R x x) ∧ (∀ x y z, R x y → R y z → R x z) ∧ ∀ x y, R x y ∨ R y x

/-- 定义 42.4：`x ≻ y`，即 `x ⪰ y` 而 `y ⪰ x` 不成立。 -/
def Strict {α : Type*} (R : α → α → Prop) (x y : α) : Prop := R x y ∧ ¬ R y x

/-- 定义 42.4：强形式的 Pareto 条件：每一项都有 `x_n ≥ y_n` 并且 `x ≠ y` 时 `x ≻ y`。 -/
def StrongPareto (R : (ℕ → Y) → (ℕ → Y) → Prop) : Prop :=
  ∀ x y : ℕ → Y, (∀ n, y n ≤ x n) → x ≠ y → Strict R x y

/-- 定义 42.4：弱形式的 Pareto 条件：每一项都有 `x_n > y_n` 时 `x ≻ y`。 -/
def WeakPareto (R : (ℕ → Y) → (ℕ → Y) → Prop) : Prop :=
  ∀ x y : ℕ → Y, (∀ n, y n < x n) → Strict R x y

/-- 定义 42.4：有限置换，即只改变有限多个点的双射 `π : ℕ → ℕ`。 -/
def IsFinitePerm (π : Equiv.Perm ℕ) : Prop := {n | π n ≠ n}.Finite

/-- 定义 42.4：匿名性：对每个效用流 `x` 和每个有限置换 `π`，`x ∘ π ∼ x`。`(x ∘ π) n = x (π n)`。 -/
def Anonymous (R : (ℕ → Y) → (ℕ → Y) → Prop) : Prop :=
  ∀ (x : ℕ → Y) (π : Equiv.Perm ℕ), IsFinitePerm π → R (x ∘ π) x ∧ R x (x ∘ π)

end Def

/-! ### 定理 42.5 -/

/-- 定理 42.5 的证明：部分和 `s_n(x) = x_0 + ⋯ + x_n`。 -/
def psum (n : ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range (n + 1), x i

/-- 定理 42.5 的证明：有限置换 `π` 只移动小于 `N` 的点时，`n ≥ N` 的部分和不变。 -/
theorem psum_comp_perm {π : Equiv.Perm ℕ} {N : ℕ} (hN : ∀ k, π k ≠ k → k < N) (x : ℕ → ℝ)
    {n : ℕ} (hn : N ≤ n) : psum n (x ∘ π) = psum n x :=
  Equiv.Perm.sum_comp π _ x fun k hk => Finset.mem_range.2 (by have := hN k hk; omega)

/-- 定理 42.5（满足代际公平的社会福利序）：设超滤子引理成立，则在 `ℝ^ℕ` 上存在满足匿名性和
强形式的 Pareto 条件的社会福利序。取 `ℕ` 上的非主超滤子 `𝓤`，`x ⪰ y` 当且仅当
`{n : s_n(x) ≥ s_n(y)} ∈ 𝓤`。 -/
theorem exists_equitable_swo (hUL : UltrafilterLemma.{0}) :
    ∃ R : (ℕ → ℝ) → (ℕ → ℝ) → Prop, IsSWO R ∧ Anonymous R ∧ StrongPareto R := by
  -- 由定理 12.2，取 `ℕ` 上的非主超滤子 `𝓤`。这是唯一用到假设的一步。
  obtain ⟨U, hU⟩ := Ch12.exists_nonprincipal_nat hUL
  refine ⟨fun x y => {n | psum n y ≤ psum n x} ∈ U, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- 自反：这个集合是 `ℕ`。
    intro x
    show {n | psum n x ≤ psum n x} ∈ U
    simp only [le_refl, ofPred_true]
    exact univ_mem
  · -- 传递：两个集合的交集包含于第三个。
    intro x y z h₁ h₂
    exact mem_of_superset (inter_mem h₁ h₂) fun n hn =>
      show psum n z ≤ psum n x from le_trans hn.2 hn.1
  · -- 任意两个效用流可比较：两个集合的并是 `ℕ`，由定理 12.1 第 1 条，至少一个属于 `𝓤`。
    intro x y
    refine Ch12.mem_or_mem_of_union_mem U ?_
    have : {n | psum n y ≤ psum n x} ∪ {n | psum n x ≤ psum n y} = univ :=
      eq_univ_of_forall fun n => le_total (psum n y) (psum n x)
    rw [this]
    exact univ_mem
  · -- 匿名性：`π` 只移动小于 `N` 的点，`n ≥ N` 时 `s_n(x ∘ π) = s_n(x)`；两个集合都包含补集
    -- 有限的集合 `{n : n ≥ N}`，由定理 12.1 第 3 条都属于 `𝓤`。
    intro x π hπ
    obtain ⟨M, hM⟩ := hπ.bddAbove
    have hN : ∀ k, π k ≠ k → k < M + 1 := fun k hk => Nat.lt_succ_of_le (hM hk)
    have hcof : {n | M + 1 ≤ n} ∈ U := by
      refine Ch12.mem_of_compl_finite U hU ((Set.finite_lt_nat (M + 1)).subset fun n hn => ?_)
      simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hn
      exact hn
    constructor
    · exact mem_of_superset hcof fun n hn =>
        show psum n x ≤ psum n (x ∘ π) from (psum_comp_perm hN x hn).ge
    · exact mem_of_superset hcof fun n hn =>
        show psum n (x ∘ π) ≤ psum n x from (psum_comp_perm hN x hn).le
  · -- 强形式的 Pareto 条件。
    intro x y hle hne
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
      by_contra h
      push Not at h
      exact hne (funext h)
    have hlt : y k < x k := lt_of_le_of_ne (hle k) (Ne.symm hk)
    refine ⟨?_, fun h => ?_⟩
    · -- 每个 `n` 都有 `s_n(x) ≥ s_n(y)`。
      show {n | psum n y ≤ psum n x} ∈ U
      have : {n | psum n y ≤ psum n x} = univ :=
        eq_univ_of_forall fun n => Finset.sum_le_sum fun i _ => hle i
      rw [this]
      exact univ_mem
    · -- `n ≥ k` 时 `s_n(x) > s_n(y)`，所以 `{n : s_n(y) ≥ s_n(x)}` 包含于有限集 `{0, …, k-1}`，
      -- 由定理 12.1 第 2 条，它不属于非主超滤子 `𝓤`。
      have hsub : {n | psum n x ≤ psum n y} ⊆ {n | n < k} := by
        intro n hn
        show n < k
        by_contra hnk
        push Not at hnk
        have hlt' : psum n y < psum n x :=
          Finset.sum_lt_sum (fun i _ => hle i) ⟨k, Finset.mem_range.2 (by omega), hlt⟩
        exact (not_le.2 hlt') hn
      exact hU (Ch12.isPrincipal_of_finite_mem U (Set.finite_lt_nat k) (mem_of_superset h hsub))

/-! ### 定理 42.6 -/

set_option linter.unusedVariables false in
/-- 定理 42.6（没有实值表示）：设 `⪰` 是 `{0,1}^ℕ` 上满足匿名性和强形式的 Pareto 条件的社会福利序，
则没有函数 `W : {0,1}^ℕ → ℝ` 使 `x ⪰ y` 当且仅当 `W(x) ≥ W(y)`。 -/
theorem no_real_representation (R : (ℕ → Bool) → (ℕ → Bool) → Prop) (hR : IsSWO R)
    (hA : Anonymous R) (hP : StrongPareto R) :
    ¬ ∃ W : (ℕ → Bool) → ℝ, ∀ x y, R x y ↔ W y ≤ W x := by
  rintro ⟨W, hW⟩
  -- 取定开区间 `(0, 1)` 中有理数的一个排列 `r`。
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℚ, {q : ℚ | 0 < q ∧ q < 1} = range r :=
    (Set.to_countable _).exists_eq_range ⟨1 / 2, by norm_num, by norm_num⟩
  have hr_mem : ∀ q : ℚ, 0 < q → q < 1 → ∃ n, r n = q := fun q h₀ h₁ => by
    have hq : q ∈ range r := hr ▸ ⟨h₀, h₁⟩
    exact hq
  -- 有理数在 `(α, β)` 中，它也在 `(0, 1)` 中，是某个 `r_j`。
  have hbtw : ∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 → ∃ j, α < r j ∧ (r j : ℝ) < β := by
    intro α β hα hαβ hβ
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hαβ
    obtain ⟨j, rfl⟩ := hr_mem q (by exact_mod_cast hα.trans_lt hq₁) (by exact_mod_cast hq₂.trans_le hβ)
    exact ⟨j, hq₁, hq₂⟩
  -- `x(α)_n = 1` 当且仅当 `r_n < α`。
  let xs : ℝ → ℕ → Bool := fun α n => decide ((r n : ℝ) < α)
  -- `k(α)` 是使 `r_k > α` 的最小的 `k`。
  have hk : ∀ α : Ioo (0 : ℝ) 1, ∃ k, (α : ℝ) < r k := fun α => by
    obtain ⟨j, hj, -⟩ := hbtw α 1 α.2.1.le α.2.2 le_rfl
    exact ⟨j, hj⟩
  let k : Ioo (0 : ℝ) 1 → ℕ := fun α => Nat.find (hk α)
  have hkα : ∀ α : Ioo (0 : ℝ) 1, (α : ℝ) < r (k α) := fun α => Nat.find_spec (hk α)
  -- `y(α)` 把 `x(α)` 的第 `k(α)` 项从 `0` 改成 `1`。
  let ys : Ioo (0 : ℝ) 1 → ℕ → Bool := fun α => update (xs α) (k α) true
  have hxs_k : ∀ α : Ioo (0 : ℝ) 1, xs α (k α) = false := fun α => by
    simp only [xs, decide_eq_false_iff_not, not_lt]
    exact (hkα α).le
  -- 由强形式的 Pareto 条件，`W(x(α)) < W(y(α))`。
  have hJ : ∀ α : Ioo (0 : ℝ) 1, W (xs α) < W (ys α) := by
    intro α
    have hle : ∀ n, xs α n ≤ ys α n := fun n => by
      by_cases hn : n = k α
      · subst hn; simp [ys]
      · simp [ys, hn]
    have hne : ys α ≠ xs α := fun h => by
      have := congrFun h (k α)
      simp [ys, hxs_k α] at this
    obtain ⟨-, h⟩ := hP (ys α) (xs α) hle hne
    rw [hW] at h
    exact not_le.1 h
  -- 若 `x ≤ y` 逐项成立，则 `W(x) ≤ W(y)`。
  have hmono : ∀ x y : ℕ → Bool, (∀ n, x n ≤ y n) → W x ≤ W y := by
    intro x y hxy
    by_cases h : y = x
    · rw [h]
    · exact (hW y x).1 (hP y x hxy h).1
  -- `α < β` 时 `W(y(α)) ≤ W(x(β))`。
  have hsep : ∀ α β : Ioo (0 : ℝ) 1, (α : ℝ) < β → W (ys α) ≤ W (xs β) := by
    intro α β hαβ
    -- 取 `j` 使 `α < r_j < β`，`z` 是把 `x(α)` 的第 `j` 项改成 `1` 所得的效用流。
    obtain ⟨j, hj₁, hj₂⟩ := hbtw α β α.2.1.le hαβ β.2.2.le
    let z : ℕ → Bool := update (xs α) j true
    -- `z` 的每一项不大于 `x(β)` 的对应项。
    have hzβ : W z ≤ W (xs β) := by
      refine hmono z (xs β) fun n => ?_
      by_cases hn : n = j
      · subst hn
        simp [z, xs, hj₂]
      · simp only [z, update_of_ne hn, xs]
        by_cases hα : (r n : ℝ) < α
        · simp [hα, hα.trans hαβ]
        · simp [hα]
    -- `W(y(α)) = W(z)`：`j = k(α)` 时 `z = y(α)`，否则交换第 `j` 项和第 `k(α)` 项的有限置换
    -- 把 `z` 变成 `y(α)`，用匿名性。
    have hyz : W (ys α) = W z := by
      by_cases hjk : j = k α
      · simp only [ys, z, hjk]
      · let π : Equiv.Perm ℕ := Equiv.swap j (k α)
        have hπ : IsFinitePerm π := by
          refine (Set.toFinite ({j, k α} : Set ℕ)).subset fun n hn => ?_
          by_contra h
          simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
          exact hn (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
        have hxj : xs α j = false := by
          simp only [xs, decide_eq_false_iff_not, not_lt]
          exact hj₁.le
        have hcomp : ys α = z ∘ π := by
          funext n
          simp only [comp_apply, π]
          by_cases hn₁ : n = k α
          · subst hn₁
            simp [ys, z, Equiv.swap_apply_right]
          · by_cases hn₂ : n = j
            · subst hn₂
              simp [ys, z, Equiv.swap_apply_left, update_of_ne hn₁, update_of_ne (Ne.symm hjk),
                hxs_k α, hxj]
            · simp [ys, z, Equiv.swap_apply_of_ne_of_ne hn₂ hn₁, update_of_ne hn₁, update_of_ne hn₂]
        obtain ⟨h₁, h₂⟩ := hA z π hπ
        rw [hcomp]
        exact le_antisymm ((hW _ _).1 h₂) ((hW _ _).1 h₁)
    exact hyz ▸ hzβ
  -- 取定有理数的一个排列 `q`，`f(α)` 是其中第一个落在 `J_α = (W(x(α)), W(y(α)))` 中的有理数。
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  have hf : ∀ α : Ioo (0 : ℝ) 1, ∃ n, W (xs α) < q n ∧ (q n : ℝ) < W (ys α) := fun α => by
    obtain ⟨t, ht₁, ht₂⟩ := exists_rat_btwn (hJ α)
    obtain ⟨n, rfl⟩ := hq t
    exact ⟨n, ht₁, ht₂⟩
  let f : Ioo (0 : ℝ) 1 → ℚ := fun α => q (Nat.find (hf α))
  have hf₁ : ∀ α : Ioo (0 : ℝ) 1, W (xs α) < f α := fun α => (Nat.find_spec (hf α)).1
  have hf₂ : ∀ α : Ioo (0 : ℝ) 1, (f α : ℝ) < W (ys α) := fun α => (Nat.find_spec (hf α)).2
  -- `α < β` 时 `J_α` 整个在 `J_β` 的左边，所以 `f` 是单射。
  have hlt : ∀ α β : Ioo (0 : ℝ) 1, (α : ℝ) < β → f α < f β := fun α β h => by
    have : (f α : ℝ) < f β := (hf₂ α).trans ((hsep α β h).trans_lt (hf₁ β))
    exact_mod_cast this
  have hinj : Injective f := by
    intro α β hαβ
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Subtype.ext h) : (α : ℝ) ≠ β) with h | h
    · exact (hlt α β h).ne hαβ
    · exact (hlt β α h).ne hαβ.symm
  -- 与区间 `(0, 1)` 不可数矛盾。
  have hcount : (Ioo (0 : ℝ) 1).Countable := Set.countable_coe_iff.1 hinj.countable
  rw [Cardinal.Real.Ioo_countable_iff] at hcount
  norm_num at hcount

/-! ### 定理 42.7 -/

/-- 定理 42.7 第 2 条用到：由 `ℕ` 的无穷子集组成的集合 `𝒩` 没有 Ramsey 性质：对 `ℕ` 的每个无穷
子集 `H`，`H` 的无穷子集中既有属于 `𝒩` 的，也有不属于 `𝒩` 的。 -/
def NoRamseyProperty (𝒩 : Set (Set ℕ)) : Prop :=
  (∀ S ∈ 𝒩, S.Infinite) ∧
    ∀ H : Set ℕ, H.Infinite → (∃ S ⊆ H, S.Infinite ∧ S ∈ 𝒩) ∧ ∃ S ⊆ H, S.Infinite ∧ S ∉ 𝒩

/-- 定理 42.7 第 1 条（Zame）：设依赖选择公理成立，`⪰` 是 `[0,1]^ℕ` 上满足匿名性和弱形式的
Pareto 条件的社会福利序，则有 Lebesgue 不可测的实数集。只有陈述。 -/
def EquitySWONonMeasurable : Prop :=
  DependentChoice.{0} →
    ∀ R : (ℕ → Icc (0 : ℝ) 1) → (ℕ → Icc (0 : ℝ) 1) → Prop, IsSWO R → Anonymous R → WeakPareto R →
      ∃ A : Set ℝ, ¬ Sec06.IsLebesgueMeasurable A

/-- 定理 42.7 第 2 条（Lauwers）：设依赖选择公理成立，`⪰` 是 `{0,1}^ℕ` 上满足匿名性的社会福利序，
`x` 的每一项不大于 `y` 的对应项时 `x ⪯ y`，若还在无穷多项上严格小于则 `x ≺ y`，则有没有 Ramsey
性质的集合。只有陈述。 -/
def EquitySWONonRamsey : Prop :=
  DependentChoice.{0} →
    ∀ R : (ℕ → Bool) → (ℕ → Bool) → Prop, IsSWO R → Anonymous R →
      (∀ x y : ℕ → Bool, (∀ n, x n ≤ y n) → R y x) →
      (∀ x y : ℕ → Bool, (∀ n, x n ≤ y n) → {n | x n < y n}.Infinite → Strict R y x) →
      ∃ 𝒩 : Set (Set ℕ), NoRamseyProperty 𝒩

/-- 定理 42.7 第 3 条用到：`{(x, y) : x ≻ y}` 与 `{(x, y) : y ≻ x}` 中至少有一个没有 Baire 性质
（第 0.6 节），空间是 `(ℕ → Y) × (ℕ → Y)`，带乘积拓扑。 -/
def StrictPairsIrregular {Y : Type*} [TopologicalSpace Y] (R : (ℕ → Y) → (ℕ → Y) → Prop) : Prop :=
  ¬ Sec06.HasBaireProperty {p : (ℕ → Y) × (ℕ → Y) | Strict R p.1 p.2} ∨
    ¬ Sec06.HasBaireProperty {p : (ℕ → Y) × (ℕ → Y) | Strict R p.2 p.1}

/-- 定理 42.7 第 3 条（Dubey 和 Laguzzi）：设依赖选择公理成立，`⪰` 是 `{0,1}^ℕ` 或 `[0,1]^ℕ` 上满足
匿名性和强形式的 Pareto 条件的社会福利序，则 `{(x, y) : x ≻ y}` 与 `{(x, y) : y ≻ x}` 中至少有一个
没有 Baire 性质。只有陈述。 -/
def EquitySWONonBaire : Prop :=
  DependentChoice.{0} →
    (∀ R : (ℕ → Bool) → (ℕ → Bool) → Prop, IsSWO R → Anonymous R → StrongPareto R →
      StrictPairsIrregular R) ∧
    (∀ R : (ℕ → Icc (0 : ℝ) 1) → (ℕ → Icc (0 : ℝ) 1) → Prop, IsSWO R → Anonymous R →
      StrongPareto R → StrictPairsIrregular R)

/-! ### 定理 42.7 第 1、2 条的命题在 `AC` 中可证

下面的两个 `…_builtin` 声明（中间是第二个所用的 `countLE` 和 `odd_countLE_iff`）说明：定理 42.7 第 1、2 条的 Lean 命题只说存在不可测的实数集、存在没有 Ramsey 性质的集合，
在 `AC` 中由 Lean 内置的选择公理就能证明，不用依赖选择公理的前提，也不用社会福利序。本章表中的各行
都不用它们。 -/

/-- 定理 42.7 第 1 条的说明：`EquitySWONonMeasurable` 在 `AC` 中可证。选择公理和可数选择公理由 Lean 内置的
选择公理直接得到（`Set.Nonempty.some`），不可测集是第 10 章的 Vitali 集（定理 10.1）。 -/
theorem equitySWONonMeasurable_builtin : EquitySWONonMeasurable := by
  intro _ _ _ _ _
  have hAC : AxiomOfChoice.{0} := fun S hS => ⟨fun i => (hS i).some, fun i => (hS i).some_mem⟩
  have hCC : CountableChoice.{0} := fun S hS => ⟨fun n => (hS n).some, fun n => (hS n).some_mem⟩
  obtain ⟨V, hV⟩ := Ch10.exists_vitali hAC
  exact ⟨V, hV.not_lebesgueMeasurable hCC⟩

open Classical in
/-- 定理 42.7 第 2 条的说明：`S` 中不超过 `m` 的元素的个数 `c(S, m)`。 -/
noncomputable def countLE (S : Set ℕ) (m : ℕ) : ℕ := ((Finset.range (m + 1)).filter (· ∈ S)).card

/-- 定理 42.7 第 2 条的说明：`a ∈ S`、`a ≤ m` 时 `c(S, m) = c(S \ {a}, m) + 1`，两者奇偶性相反。 -/
theorem odd_countLE_iff {S : Set ℕ} {a m : ℕ} (ha : a ∈ S) (ham : a ≤ m) :
    Odd (countLE S m) ↔ ¬ Odd (countLE (S \ {a}) m) := by
  classical
  have hmem : a ∈ (Finset.range (m + 1)).filter (· ∈ S) :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ha⟩
  have hcard : countLE S m = countLE (S \ {a}) m + 1 := by
    unfold countLE
    rw [← Finset.card_erase_add_one hmem]
    congr 2
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Set.mem_sdiff,
      mem_singleton_iff]
    tauto
  rw [hcard, Nat.odd_add_one]

/-- 定理 42.7 第 2 条的说明：`EquitySWONonRamsey` 在 `AC` 中可证。取 Lean 中 `ℕ` 上的非主超滤子 `𝓤`（第 38 章的
`AC.Ch38.exists_nonprincipal_ultrafilter`），`𝒩` 由使 `{m : c(S, m) 是奇数} ∈ 𝓤` 的无穷集 `S` 组成。对无穷集 `H`
和 `a ∈ H`，`H` 与 `H \ {a}` 恰有一个属于 `𝒩`。 -/
theorem equitySWONonRamsey_builtin : EquitySWONonRamsey := by
  intro _ _ _ _ _ _
  obtain ⟨U, hU⟩ := Ch38.exists_nonprincipal_ultrafilter
  refine ⟨{S | S.Infinite ∧ {m | Odd (countLE S m)} ∈ U}, fun S hS => hS.1, fun H hH => ?_⟩
  obtain ⟨a, ha⟩ := hH.nonempty
  have hT : (H \ {a}).Infinite := hH.sdiff (Set.finite_singleton a)
  have hcof : {m | a ≤ m} ∈ U := by
    refine Ch12.mem_of_compl_finite U hU ((Set.finite_lt_nat a).subset fun m hm => ?_)
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hm
    exact hm
  by_cases hf : {m | Odd (countLE H m)} ∈ U
  · -- `H ∈ 𝒩`，`H \ {a} ∉ 𝒩`。
    refine ⟨⟨H, subset_rfl, hH, hH, hf⟩, H \ {a}, sdiff_subset, hT, fun h => U.empty_notMem ?_⟩
    have h₀ := inter_mem (inter_mem hf h.2) hcof
    have hempty : {m | Odd (countLE H m)} ∩ {m | Odd (countLE (H \ {a}) m)} ∩ {m | a ≤ m} = ∅ := by
      ext m
      simp only [mem_empty_iff_false, iff_false, mem_inter_iff, mem_ofPred_eq]
      rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact (odd_countLE_iff ha h₃).1 h₁ h₂
    rw [hempty] at h₀
    exact h₀
  · -- `H ∉ 𝒩`，`H \ {a} ∈ 𝒩`。
    refine ⟨⟨H \ {a}, sdiff_subset, hT, hT, ?_⟩, H, subset_rfl, hH, fun h => hf h.2⟩
    refine mem_of_superset (inter_mem (U.compl_mem_iff_notMem.2 hf) hcof) fun m hm => ?_
    simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq] at hm
    by_contra h'
    exact hm.1 ((odd_countLE_iff ha hm.2).2 h')

end AC.Ch42
