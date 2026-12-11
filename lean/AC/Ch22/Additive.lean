import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import AC.Ch22.Baire

/-!
# `ℕ` 的子集上的有限可加函数（定理 22.4）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

`ℕ` 的子集 `K` 与 `{0,1}^ℕ` 中的点对应，点 `χ` 对应的子集是 `toSet χ = {n | χ n = true}`。
证明按正文的证明思路，"第二个事实"写成相对于基本开集 `N_s` 的形式：

* `exists_blocks`：设 `U k` 是一列稠密开集。把 `[l, ∞)` 分成一段一段，每一段分给 `r` 个集合中的
  一个，在这一段上它的值自由选取，使它的前缀落进下一个 `U k`；其余集合在这一段上的值由一个
  固定的规则 `R` 给出。这样得到的 `r` 个点都在 `N_s` 中并且属于每个 `U k`。每一步的有限串
  这里用 `choose` 取定，这一步经过 Lean 的选择公理；在 ZF 中可以取编号最小的有限串。
* `exists_decomposition`（`r = 4`）：`A ∩ [l, ∞)` 是 `b₀' \ b₀` 与 `b₁' \ b₁` 的不相交并，
  `b₀ ⊆ b₀'`、`b₁ ⊆ b₁'` 都属于每个 `U k`。`exists_disjoint`：`r` 个在 `[l, ∞)` 上两两不相交的集合。
* 于是若 `E` 有 Baire 性质而不是贫集，它在某个 `N_s` 中只差一个贫集（`exists_cylinder_comeager`），
  上面的集合都可以取在 `E` 中。正文先用翻转把 `E` 搬到补集为贫集的集合上，这里直接在 `N_s` 中
  构造，`[0, l)` 上的有限部分单独估计。
* 三步照正文：(1) `ν` 有界；`∑ |ν {n}| ≤ 2 sup |ν|`；(2) `μ A = ν A - ∑_{n ∈ A} ν {n}` 有界、
  有限可加、在有限集上取 `0`，`{μ ≥ ε}` 和 `{μ ≤ -ε}` 都是贫集，所以 `μ = 0` 的点组成的集合
  的补集是贫集，再由第二个事实 `μ = 0`。

可数选择公理用在两处："可数多个贫集的并是贫集"（第 0.6 节的 `AC.Sec06.isMeagerSet_iUnion_of_countableChoice`），
以及由此得到的"`{0,1}^ℕ` 不是可数多个贫集的并"。
-/

namespace AC.Ch22

open Set Filter Topology
open AC.Sec06 (IsMeagerSet HasBaireProperty isMeagerSet_iUnion_of_countableChoice)

/-- 定理 22.4 的条件：`ν` 有限可加，即 `A ∩ B = ∅` 时 `ν (A ∪ B) = ν A + ν B`。 -/
def FinitelyAdditive (ν : Set ℕ → ℝ) : Prop :=
  ∀ A B : Set ℕ, Disjoint A B → ν (A ∪ B) = ν A + ν B

/-- 22.5 节：`{0,1}^ℕ` 中的点 `χ` 对应的 `ℕ` 的子集 `{n | χ n = true}`。 -/
def toSet (χ : ℕ → Bool) : Set ℕ := {n | χ n = true}

/-! ### 有限可加函数的初等性质 -/

section Additive

variable {ν : Set ℕ → ℝ}

/-- 定理 22.4 的证明：`ν ∅ = 0`。 -/
theorem FinitelyAdditive.empty (h : FinitelyAdditive ν) : ν ∅ = 0 := by
  have := h ∅ ∅ (disjoint_empty _)
  rw [union_empty] at this
  linarith

/-- 定理 22.4 的证明：`A ⊆ B` 时 `ν (B \ A) = ν B - ν A`。 -/
theorem FinitelyAdditive.diff (h : FinitelyAdditive ν) {A B : Set ℕ} (hAB : A ⊆ B) :
    ν (B \ A) = ν B - ν A := by
  have := h A (B \ A) disjoint_sdiff_right
  rw [union_sdiff_cancel hAB] at this
  linarith

/-- 定理 22.4 的证明：有限集 `F` 满足 `ν F = ∑_{n ∈ F} ν {n}`。 -/
theorem FinitelyAdditive.finset (h : FinitelyAdditive ν) (F : Finset ℕ) :
    ν (F : Set ℕ) = ∑ n ∈ F, ν {n} := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [h.empty]
  | insert a F ha ih =>
    rw [Finset.coe_insert, Finset.sum_insert ha, ← ih, insert_eq,
      h _ _ (disjoint_singleton_left.2 (by simpa using ha))]

/-- 定理 22.4 的证明：两两不相交的有限多个集合，`ν` 在它们的并上的值是各个值的和。 -/
theorem FinitelyAdditive.biUnion (h : FinitelyAdditive ν) {r : ℕ} (D : Fin r → Set ℕ)
    (hD : Pairwise fun j j' => Disjoint (D j) (D j')) (s : Finset (Fin r)) :
    ν (⋃ j ∈ s, D j) = ∑ j ∈ s, ν (D j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih]
    refine h _ _ (disjoint_iUnion₂_right.2 fun j hj => hD ?_)
    rintro rfl
    exact ha hj

/-- 定理 22.4 的证明：`ν A = ν (A ∩ [0, l)) + ν (A ∩ [l, ∞))`。 -/
theorem FinitelyAdditive.split (h : FinitelyAdditive ν) (A : Set ℕ) (l : ℕ) :
    ν A = ν (A ∩ {i | i < l}) + ν (A ∩ {i | l ≤ i}) := by
  rw [← h _ _ (disjoint_left.2 fun i hi hi' =>
    absurd (show l ≤ i from hi'.2) (not_le.2 (show i < l from hi.2)))]
  congr 1
  ext i
  simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro hi
    rcases lt_or_ge i l with h' | h'
    · exact Or.inl ⟨hi, h'⟩
    · exact Or.inr ⟨hi, h'⟩
  · rintro (⟨hi, -⟩ | ⟨hi, -⟩) <;> exact hi

/-- 定理 22.4 的证明：`A ∩ [0, l)` 是有限集 `{n < l : n ∈ A}`。 -/
theorem inter_lt_eq_finset (A : Set ℕ) (l : ℕ) [DecidablePred (· ∈ A)] :
    A ∩ {i | i < l} = ↑((Finset.range l).filter (· ∈ A)) := by
  ext i
  simp [and_comm]

end Additive

/-! ### 第二个事实：在 `N_s` 中构造集合 -/

/-- 定理 22.4 的证明：`U` 是稠密开集，`y` 是一个点，则有与 `y` 前 `n` 个坐标相同的点 `z` 和
`n' > n`，使 `N(z, n') ⊆ U`。 -/
theorem exists_extend {U : Set (ℕ → Bool)} (hUo : IsOpen U) (hUd : Dense U) (y : ℕ → Bool)
    (n : ℕ) : ∃ p : ℕ × (ℕ → Bool), n < p.1 ∧ (∀ i < n, p.2 i = y i) ∧
      PiNat.cylinder p.2 p.1 ⊆ U := by
  obtain ⟨z, hzc, hzU⟩ := hUd.inter_open_nonempty _ (PiNat.isOpen_cylinder _ y n)
    ⟨y, PiNat.self_mem_cylinder y n⟩
  obtain ⟨l', hl'⟩ := exists_cylinder_subset ((PiNat.isOpen_cylinder _ y n).inter hUo) ⟨hzc, hzU⟩
  refine ⟨(max l' (n + 1), z), by simp, fun i hi => hzc i hi, ?_⟩
  exact (PiNat.cylinder_anti z (le_max_left _ _)).trans (hl'.trans inter_subset_right)

/-- 定理 22.4 的证明（第二个事实的构造）：`U k` 是一列稠密开集，`s` 是一个点，`l` 是自然数，
`R i t j w` 是第 `j` 个集合在位置 `i` 上的值，那时这个位置所在的段分给第 `t` 个集合，自由的值是
`w`，并且 `R i t t w = w`。则有段的分配 `β` 和自由的值 `ω`，使 `r` 个点
`i ↦ (i < l 时 s i，否则 R i (β i) j (ω i))` 都属于每个 `U k`。 -/
theorem exists_blocks {r : ℕ} (hr : 0 < r) (U : ℕ → Set (ℕ → Bool)) (hUo : ∀ k, IsOpen (U k))
    (hUd : ∀ k, Dense (U k)) (s : ℕ → Bool) (l : ℕ) (R : ℕ → Fin r → Fin r → Bool → Bool)
    (hR : ∀ i t w, R i t t w = w) :
    ∃ (β : ℕ → Fin r) (ω : ℕ → Bool), ∀ (j : Fin r) (k : ℕ),
      (fun i => if i < l then s i else R i (β i) j (ω i)) ∈ U k := by
  classical
  -- 每一步的扩张：取定 `z` 和 `n'`（在 ZF 中可以取编号最小的有限串）。
  choose ext hext1 hext2 hext3 using fun k y n => exists_extend (hUo k) (hUd k) y n
  let X : (ℕ → Fin r) → (ℕ → Bool) → Fin r → ℕ → Bool := fun β ω j i =>
    if i < l then s i else R i (β i) j (ω i)
  -- 第 `m` 步处理第 `m % r` 个集合和第 `m / r` 个稠密开集。
  let task : ℕ → Fin r := fun m => ⟨m % r, Nat.mod_lt _ hr⟩
  let step : ℕ → ℕ × (ℕ → Fin r) × (ℕ → Bool) → ℕ × (ℕ → Fin r) × (ℕ → Bool) := fun m st =>
    ((ext (m / r) (X st.2.1 st.2.2 (task m)) st.1).1,
      fun i => if st.1 ≤ i ∧ i < (ext (m / r) (X st.2.1 st.2.2 (task m)) st.1).1 then task m
        else st.2.1 i,
      fun i => if st.1 ≤ i ∧ i < (ext (m / r) (X st.2.1 st.2.2 (task m)) st.1).1
        then (ext (m / r) (X st.2.1 st.2.2 (task m)) st.1).2 i else st.2.2 i)
  -- 由递归定理得到各步的状态：已经定下的长度 `n`，段的分配和自由的值。
  let state : ℕ → ℕ × (ℕ → Fin r) × (ℕ → Bool) := fun m =>
    Nat.rec (motive := fun _ => ℕ × (ℕ → Fin r) × (ℕ → Bool)) (l, fun _ => ⟨0, hr⟩, fun _ => false)
      (fun m st => step m st) m
  have hsucc : ∀ m, state (m + 1) = step m (state m) := fun _ => rfl
  have hn_succ : ∀ m, (state m).1 < (state (m + 1)).1 := fun m => by
    rw [hsucc]; exact hext1 _ _ _
  have hn_ge : ∀ m, l + m ≤ (state m).1 := by
    intro m
    induction m with
    | zero => exact le_refl _
    | succ m ih => have := hn_succ m; omega
  have hn_mono : Monotone fun m => (state m).1 := monotone_nat_of_le_succ fun m => (hn_succ m).le
  -- 定下的位置以后不再改变。
  have hstab : ∀ m d, ∀ i < (state m).1,
      (state (m + d)).2.1 i = (state m).2.1 i ∧ (state (m + d)).2.2 i = (state m).2.2 i := by
    intro m d
    induction d with
    | zero => intro i _; exact ⟨rfl, rfl⟩
    | succ d ih =>
      intro i hi
      have hle : (state m).1 ≤ (state (m + d)).1 := hn_mono (Nat.le_add_right m d)
      have h1 : ¬ (state (m + d)).1 ≤ i := by omega
      rw [show m + (d + 1) = (m + d) + 1 by ring, hsucc]
      simp only [step, h1, false_and, ↓reduceIte]
      exact ih i hi
  -- 第 `m` 步之后，第 `m % r` 个点的前 `n_{m+1}` 个坐标与取定的 `z` 相同，`N(z, n_{m+1}) ⊆ U (m / r)`。
  have hstep : ∀ m, ∀ i < (state (m + 1)).1, X (state (m + 1)).2.1 (state (m + 1)).2.2 (task m) i =
      (ext (m / r) (X (state m).2.1 (state m).2.2 (task m)) (state m).1).2 i := by
    intro m i hi
    have hl : l ≤ (state m).1 := le_trans (Nat.le_add_right l m) (hn_ge m)
    rw [hsucc] at hi ⊢
    simp only [step] at hi ⊢
    by_cases hin : (state m).1 ≤ i
    · have hc : (state m).1 ≤ i ∧ i < (ext (m / r) (X (state m).2.1 (state m).2.2 (task m))
          (state m).1).1 := ⟨hin, hi⟩
      have hil : ¬ i < l := by omega
      simp only [X, hil, hc, and_self, ↓reduceIte, hR]
    · have hlt : i < (state m).1 := not_le.1 hin
      have hnc : ¬ ((state m).1 ≤ i ∧ i < (ext (m / r) (X (state m).2.1 (state m).2.2 (task m))
          (state m).1).1) := fun h => hin h.1
      rw [hext2 _ _ _ i hlt]
      simp only [X, hnc, ↓reduceIte]
  -- 最终的分配：位置 `i` 在第 `i + 1` 步时已经定下。
  let β : ℕ → Fin r := fun i => (state (i + 1)).2.1 i
  let ω : ℕ → Bool := fun i => (state (i + 1)).2.2 i
  have hfinal : ∀ m, ∀ i < (state m).1, β i = (state m).2.1 i ∧ ω i = (state m).2.2 i := by
    intro m i hi
    have hi' : i < (state (i + 1)).1 := by have := hn_ge (i + 1); omega
    rcases le_total m (i + 1) with h | h
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
      show (state (i + 1)).2.1 i = _ ∧ (state (i + 1)).2.2 i = _
      rw [hd]
      exact hstab m d i hi
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
      rw [hd]
      obtain ⟨h1, h2⟩ := hstab (i + 1) d i hi'
      exact ⟨h1.symm, h2.symm⟩
  refine ⟨β, ω, fun j k => ?_⟩
  -- 第 `k r + j` 步处理第 `j` 个点和 `U k`。
  set m := k * r + j.val with hm
  have htask : task m = j := Fin.ext (by
    show (k * r + j.val) % r = j.val
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt])
  have hdiv : m / r = k := by
    show (k * r + j.val) / r = k
    rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt j.isLt, add_zero]
  apply hext3 (m / r) _ _ |>.trans (by rw [hdiv])
  -- 最终的点与第 `m + 1` 步的点在前 `n_{m+1}` 个坐标上相同。
  intro i hi
  rw [← hstep m i hi, htask]
  obtain ⟨h1, h2⟩ := hfinal (m + 1) i hi
  show (if i < l then s i else R i (β i) j (ω i)) = _
  simp only [X, h1, h2]

/-- 定理 22.4 的证明（第二个事实）：`U k` 是一列稠密开集，`A ⊆ ℕ`，则有四个点
`b₀, b₀', b₁, b₁'`，前 `l` 个坐标与 `s` 相同，属于每个 `U k`，`b₀ ⊆ b₀'`、`b₁ ⊆ b₁'`，并且
`A ∩ [l, ∞)` 是 `b₀' \ b₀` 与 `b₁' \ b₁` 的不相交并。 -/
theorem exists_decomposition (U : ℕ → Set (ℕ → Bool)) (hUo : ∀ k, IsOpen (U k))
    (hUd : ∀ k, Dense (U k)) (s : ℕ → Bool) (l : ℕ) (A : Set ℕ) :
    ∃ x : Fin 4 → ℕ → Bool, (∀ j, x j ∈ PiNat.cylinder s l ∧ ∀ k, x j ∈ U k) ∧
      toSet (x 0) ⊆ toSet (x 1) ∧ toSet (x 2) ⊆ toSet (x 3) ∧
      Disjoint (toSet (x 1) \ toSet (x 0)) (toSet (x 3) \ toSet (x 2)) ∧
      (toSet (x 1) \ toSet (x 0)) ∪ (toSet (x 3) \ toSet (x 2)) = A ∩ {i | l ≤ i} := by
  classical
  -- 分给第 0、1 个点的段上：`b₀ = b₀' = w`，`b₁ = 0`，`b₁' = χ_A`；
  -- 分给第 2、3 个点的段上：`b₁ = b₁' = w`，`b₀ = 0`，`b₀' = χ_A`。
  let R : ℕ → Fin 4 → Fin 4 → Bool → Bool := fun i t j w =>
    if t.val < 2 then (if j.val < 2 then w else if j.val = 2 then false else decide (i ∈ A))
    else (if 2 ≤ j.val then w else if j.val = 0 then false else decide (i ∈ A))
  have hR : ∀ i t w, R i t t w = w := by
    intro i t w
    fin_cases t <;> simp [R]
  obtain ⟨β, ω, hx⟩ := exists_blocks (by norm_num) U hUo hUd s l R hR
  let x : Fin 4 → ℕ → Bool := fun j i => if i < l then s i else R i (β i) j (ω i)
  have hcyl : ∀ j, x j ∈ PiNat.cylinder s l := fun j i hi => by simp [x, hi]
  -- 逐个位置验证。
  have hval : ∀ i, l ≤ i → (x 0 i = true → x 1 i = true) ∧ (x 2 i = true → x 3 i = true) ∧
      ¬ ((x 1 i = true ∧ x 0 i ≠ true) ∧ (x 3 i = true ∧ x 2 i ≠ true)) ∧
      ((x 1 i = true ∧ x 0 i ≠ true) ∨ (x 3 i = true ∧ x 2 i ≠ true) ↔ i ∈ A) := by
    intro i hi
    have hil : ¬ i < l := not_lt.2 hi
    simp only [x, hil, ↓reduceIte]
    generalize β i = b
    generalize ω i = w
    fin_cases b <;> cases w <;> by_cases hA : i ∈ A <;> simp [R, hA]
  have hlow : ∀ i, i < l → ∀ j j', x j i = x j' i := fun i hi j j' => by simp [x, hi]
  refine ⟨x, fun j => ⟨hcyl j, hx j⟩, fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · rcases lt_or_ge i l with h | h
    · show x 1 i = true; rw [hlow i h 1 0]; exact hi
    · exact (hval i h).1 hi
  · rcases lt_or_ge i l with h | h
    · show x 3 i = true; rw [hlow i h 3 2]; exact hi
    · exact (hval i h).2.1 hi
  · refine disjoint_left.2 fun i h1 h2 => ?_
    rcases lt_or_ge i l with h | h
    · exact h1.2 (by show x 0 i = true; rw [hlow i h 0 1]; exact h1.1)
    · exact (hval i h).2.2.1 ⟨⟨h1.1, h1.2⟩, ⟨h2.1, h2.2⟩⟩
  · ext i
    simp only [mem_union, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, toSet]
    rcases lt_or_ge i l with h | h
    · have h0 := hlow i h 0 1
      have h2 := hlow i h 2 3
      constructor
      · rintro (⟨a, b⟩ | ⟨a, b⟩)
        · exact absurd (h0 ▸ a) b
        · exact absurd (h2 ▸ a) b
      · rintro ⟨-, h'⟩
        exact absurd h' (not_le.2 h)
    · rw [(hval i h).2.2.2]
      exact ⟨fun hA => ⟨hA, h⟩, fun h' => h'.1⟩

/-- 定理 22.4 的证明（第二个事实）：`U k` 是一列稠密开集，则有 `r` 个点，前 `l` 个坐标与 `s`
相同，属于每个 `U k`，它们对应的集合在 `[l, ∞)` 上两两不相交。 -/
theorem exists_disjoint (U : ℕ → Set (ℕ → Bool)) (hUo : ∀ k, IsOpen (U k))
    (hUd : ∀ k, Dense (U k)) (s : ℕ → Bool) (l r : ℕ) (hr : 0 < r) :
    ∃ x : Fin r → ℕ → Bool, (∀ j, x j ∈ PiNat.cylinder s l ∧ ∀ k, x j ∈ U k) ∧
      Pairwise fun j j' => Disjoint (toSet (x j) ∩ {i | l ≤ i}) (toSet (x j') ∩ {i | l ≤ i}) := by
  classical
  -- 每一段上只有分到这一段的那个集合可以取 `1`。
  let R : ℕ → Fin r → Fin r → Bool → Bool := fun _ t j w => if t = j then w else false
  obtain ⟨β, ω, hx⟩ := exists_blocks hr U hUo hUd s l R fun i t w => by simp [R]
  refine ⟨fun j i => if i < l then s i else R i (β i) j (ω i), fun j => ⟨fun i hi => by simp [hi],
    hx j⟩, fun j j' hjj' => disjoint_left.2 fun i h1 h2 => ?_⟩
  have hil : ¬ i < l := not_lt.2 h1.2
  have e1 := h1.1
  have e2 := h2.1
  simp only [toSet, mem_ofPred_eq, hil, ↓reduceIte, R] at e1 e2
  split_ifs at e1 e2 with ha hb
  · exact hjj' (ha.symm.trans hb)

/-! ### Baire 性质的两个推论 -/

/-- 定理 22.4 的证明：有 Baire 性质而不是贫集的 `E`，在某个基本开集 `N_s` 中只差一个贫集：有一列
稠密开集 `U k`，`N_s` 中属于每个 `U k` 的点都属于 `E`。 -/
theorem exists_cylinder_comeager {E : Set (ℕ → Bool)} (hE : HasBaireProperty E)
    (hm : ¬ IsMeagerSet E) : ∃ (s : ℕ → Bool) (l : ℕ) (U : ℕ → Set (ℕ → Bool)),
      (∀ k, IsOpen (U k)) ∧ (∀ k, Dense (U k)) ∧
      ∀ χ ∈ PiNat.cylinder s l, (∀ k, χ ∈ U k) → χ ∈ E := by
  obtain ⟨V, hVo, N, hN, hEV⟩ := hE
  -- `V` 非空，否则 `E` 是贫集。
  obtain ⟨χ₀, hχ₀⟩ : V.Nonempty := by
    rcases V.eq_empty_or_nonempty with rfl | h
    · exact absurd ⟨N, hN, by simpa using hEV⟩ hm
    · exact h
  obtain ⟨l, hl⟩ := exists_cylinder_subset hVo hχ₀
  refine ⟨χ₀, l, fun k => (closure (N k))ᶜ, fun k => isClosed_closure.isOpen_compl,
    fun k => interior_eq_empty_iff_dense_compl.1 (hN k), fun χ hχ hU => ?_⟩
  -- 否则 `χ ∈ V \ E`，属于某个 `N k`。
  by_contra hχE
  have : χ ∈ ⋃ k, N k := hEV ▸ Or.inr ⟨hl hχ, hχE⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 this
  exact hU k (subset_closure hk)

/-- 定理 22.4 的证明：贫集 `Z` 的补集包含一列稠密开集的交。 -/
theorem exists_dense_open_of_isMeagerSet {Z : Set (ℕ → Bool)} (hZ : IsMeagerSet Z) :
    ∃ U : ℕ → Set (ℕ → Bool), (∀ k, IsOpen (U k)) ∧ (∀ k, Dense (U k)) ∧
      ∀ χ, (∀ k, χ ∈ U k) → χ ∉ Z := by
  obtain ⟨N, hN, rfl⟩ := hZ
  refine ⟨fun k => (closure (N k))ᶜ, fun k => isClosed_closure.isOpen_compl,
    fun k => interior_eq_empty_iff_dense_compl.1 (hN k), fun χ hU hχ => ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hχ
  exact hU k (subset_closure hk)

/-- 定理 22.4 的证明：设可数选择公理成立，`E m` 的并是 `{0,1}^ℕ`，则有某个 `E m` 不是贫集。
可数多个贫集的并是贫集，而由定理 0.6.5，`{0,1}^ℕ` 不是贫集。 -/
theorem exists_not_isMeagerSet (hCC : CountableChoice.{0}) (E : ℕ → Set (ℕ → Bool))
    (hE : ⋃ m, E m = univ) : ∃ m, ¬ IsMeagerSet (E m) := by
  by_contra h
  push Not at h
  have hU := isMeagerSet_iUnion_of_countableChoice hCC E h
  rw [hE] at hU
  exact not_isMeagerSet_of_isOpen isOpen_univ ⟨fun _ => false, trivial⟩ hU

/-! ### 定理 22.4 的三步 -/

/-- 定理 22.4 的证明第 (1) 步：在定理 22.4 的条件下，`ν` 有界。 -/
theorem exists_bound_of_cantorBaire (hCC : CountableChoice.{0}) (hBP : CantorBaire)
    {ν : Set ℕ → ℝ} (hν : FinitelyAdditive ν) : ∃ B, ∀ A, |ν A| ≤ B := by
  classical
  -- 集合 `{A : |ν A| ≤ m}` 的并是全体子集，其中有一个不是贫集。
  obtain ⟨m, hm⟩ := exists_not_isMeagerSet hCC (fun m : ℕ => {χ | |ν (toSet χ)| ≤ m})
    (eq_univ_of_forall fun χ => mem_iUnion.2 ⟨⌈|ν (toSet χ)|⌉₊,
      show |ν (toSet χ)| ≤ ((⌈|ν (toSet χ)|⌉₊ : ℕ) : ℝ) from Nat.le_ceil _⟩)
  -- 它在某个 `N_s` 中只差一个贫集。
  obtain ⟨s, l, U, hUo, hUd, hsub⟩ := exists_cylinder_comeager (hBP _) hm
  refine ⟨∑ n ∈ Finset.range l, |ν {n}| + 4 * m, fun A => ?_⟩
  -- 由第二个事实分解 `A ∩ [l, ∞)`。
  obtain ⟨x, hx, h01, h23, hdisj, hunion⟩ := exists_decomposition U hUo hUd s l A
  have hxm : ∀ j, |ν (toSet (x j))| ≤ m := fun j => hsub _ (hx j).1 (hx j).2
  have h1 : ν (A ∩ {i | l ≤ i}) = (ν (toSet (x 1)) - ν (toSet (x 0))) +
      (ν (toSet (x 3)) - ν (toSet (x 2))) := by
    rw [← hunion, hν _ _ hdisj, hν.diff h01, hν.diff h23]
  -- `A ∩ [0, l)` 是有限集。
  have h2 : |ν (A ∩ {i | i < l})| ≤ ∑ n ∈ Finset.range l, |ν {n}| := by
    rw [inter_lt_eq_finset, hν.finset]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _)
  rw [hν.split A l, h1]
  have := hxm 0
  have := hxm 1
  have := hxm 2
  have := hxm 3
  calc |ν (A ∩ {i | i < l}) + (ν (toSet (x 1)) - ν (toSet (x 0)) +
        (ν (toSet (x 3)) - ν (toSet (x 2))))|
      ≤ |ν (A ∩ {i | i < l})| + (|ν (toSet (x 1))| + |ν (toSet (x 0))| +
          (|ν (toSet (x 3))| + |ν (toSet (x 2))|)) := by
        refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans
          (add_le_add (abs_sub _ _) (abs_sub _ _))))
    _ ≤ ∑ n ∈ Finset.range l, |ν {n}| + 4 * m := by linarith

/-- 定理 22.4 的证明：`ν` 有界时 `∑ |ν {n}| ≤ 2 sup |ν|`，序列 `ν {n}` 属于 `ℓ¹`。 -/
theorem summable_of_bound {ν : Set ℕ → ℝ} (hν : FinitelyAdditive ν) {B : ℝ}
    (hB : ∀ A, |ν A| ≤ B) : Summable fun n => |ν {n}| := by
  classical
  refine summable_of_sum_range_le (c := 2 * B) (fun n => abs_nonneg _) fun N => ?_
  -- 前 `N` 项中 `ν {n} ≥ 0` 的组成 `P`，其余组成 `Q`。
  let P := (Finset.range N).filter fun n => 0 ≤ ν {n}
  let Q := (Finset.range N).filter fun n => ¬ 0 ≤ ν {n}
  have hP : ∑ n ∈ P, |ν {n}| = ν P := by
    rw [hν.finset]
    exact Finset.sum_congr rfl fun n hn => abs_of_nonneg (Finset.mem_filter.1 hn).2
  have hQ : ∑ n ∈ Q, |ν {n}| = -ν Q := by
    rw [hν.finset, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n hn => abs_of_neg (not_le.1 (Finset.mem_filter.1 hn).2)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n => 0 ≤ ν {n})]
  change ∑ n ∈ P, |ν {n}| + ∑ n ∈ Q, |ν {n}| ≤ 2 * B
  rw [hP, hQ]
  linarith [le_abs_self (ν P), neg_abs_le (ν Q), hB P, hB Q]

/-- 定理 22.4 的证明第 (2) 步：`μ` 有限可加、有界，去掉有限多个元素不改变它的值，则对 `ε > 0`，
`{A : μ A ≥ ε}` 是贫集。否则它在某个 `N_s` 中只差一个贫集，其中有 `r` 个在 `[l, ∞)` 上两两不相交
的集合，`μ` 在它们的并上不小于 `r ε`。 -/
theorem isMeagerSet_ge (hBP : CantorBaire) {μ : Set ℕ → ℝ} (hμ : FinitelyAdditive μ) {M : ℝ}
    (hM : ∀ A, |μ A| ≤ M) (htail : ∀ K l, μ (K ∩ {i | l ≤ i}) = μ K) {ε : ℝ} (hε : 0 < ε) :
    IsMeagerSet {χ | ε ≤ μ (toSet χ)} := by
  by_contra hm
  obtain ⟨s, l, U, hUo, hUd, hsub⟩ := exists_cylinder_comeager (hBP _) hm
  obtain ⟨r, hr⟩ := exists_nat_gt (M / ε)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ∅)
  have hr0 : 0 < r := by
    have : (0 : ℝ) < r := lt_of_le_of_lt (div_nonneg hM0 hε.le) hr
    exact_mod_cast this
  obtain ⟨x, hx, hdisj⟩ := exists_disjoint U hUo hUd s l r hr0
  let D : Fin r → Set ℕ := fun j => toSet (x j) ∩ {i | l ≤ i}
  have hD : ∀ j, ε ≤ μ (D j) := fun j => by
    show ε ≤ μ (toSet (x j) ∩ {i | l ≤ i})
    rw [htail]
    exact hsub _ (hx j).1 (hx j).2
  have hsum := hμ.biUnion D hdisj Finset.univ
  have hge : (r : ℝ) * ε ≤ μ (⋃ j ∈ (Finset.univ : Finset (Fin r)), D j) := by
    rw [hsum]
    calc (r : ℝ) * ε = ∑ _j : Fin r, ε := by simp
      _ ≤ ∑ j : Fin r, μ (D j) := Finset.sum_le_sum fun j _ => hD j
  have hle := (le_abs_self _).trans (hM (⋃ j ∈ (Finset.univ : Finset (Fin r)), D j))
  rw [div_lt_iff₀ hε] at hr
  linarith

/-- 定理 22.4：设可数选择公理成立，`{0,1}^ℕ` 的每个子集都有 Baire 性质，`ν` 在 `ℕ` 的子集上
有限可加，则序列 `ν {n}` 属于 `ℓ¹`，并且每个 `A ⊆ ℕ` 满足 `ν A = ∑_{n ∈ A} ν {n}`。 -/
theorem finitelyAdditive_of_cantorBaire (hCC : CountableChoice.{0}) (hBP : CantorBaire)
    (ν : Set ℕ → ℝ) (hν : FinitelyAdditive ν) :
    Summable (fun n => |ν {n}|) ∧ ∀ A : Set ℕ, ν A = ∑' n, A.indicator (fun n => ν {n}) n := by
  classical
  -- (1) `ν` 有界，`∑ |ν {n}| ≤ 2 sup |ν|`。
  obtain ⟨B, hB⟩ := exists_bound_of_cantorBaire hCC hBP hν
  have hsum := summable_of_bound hν hB
  refine ⟨hsum, fun A => ?_⟩
  let c : ℕ → ℝ := fun n => ν {n}
  have hc : Summable c := hsum.of_abs
  -- (3) `μ A = ν A - ∑_{n ∈ A} ν {n}`。
  let μ : Set ℕ → ℝ := fun A => ν A - ∑' n, A.indicator c n
  have hμ : FinitelyAdditive μ := fun A B h => by
    have hind : (A ∪ B).indicator c = fun n => A.indicator c n + B.indicator c n :=
      funext fun n => by rw [indicator_union_of_disjoint h]
    simp only [μ, hν A B h, hind, (hc.indicator A).tsum_add (hc.indicator B)]
    ring
  -- `μ {n} = 0`，所以 `μ` 在有限集上取 `0`，去掉有限多个元素不改变 `μ` 的值。
  have hμ1 : ∀ n, μ {n} = 0 := fun n => by
    show ν {n} - ∑' m, ({n} : Set ℕ).indicator c m = 0
    rw [tsum_eq_single n fun m hm => by simp [hm]]
    simp [c]
  have hμfin : ∀ F : Finset ℕ, μ F = 0 := fun F => by
    rw [hμ.finset]
    simp [hμ1]
  have htail : ∀ K l, μ (K ∩ {i | l ≤ i}) = μ K := fun K l => by
    rw [hμ.split K l, inter_lt_eq_finset, hμfin, zero_add]
  -- `μ` 有界：`|∑_{n ∈ A} ν {n}| ≤ ∑ |ν {n}|`。
  have hS : ∀ A : Set ℕ, |∑' n, A.indicator c n| ≤ ∑' n, |c n| := fun A => by
    have hn : Summable fun n => ‖A.indicator c n‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => (norm_indicator_le_norm_self c n).trans (Real.norm_eq_abs _).le) hsum
    calc |∑' n, A.indicator c n| = ‖∑' n, A.indicator c n‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n, ‖A.indicator c n‖ := norm_tsum_le_tsum_norm hn
      _ ≤ ∑' n, |c n| := Summable.tsum_le_tsum
          (fun n => (norm_indicator_le_norm_self c n).trans (Real.norm_eq_abs _).le) hn hsum
  have hM : ∀ A, |μ A| ≤ B + ∑' n, |c n| := fun A =>
    (abs_sub _ _).trans (add_le_add (hB A) (hS A))
  -- (2) 对 `ε > 0`，`{μ ≥ ε}` 和 `{μ ≤ -ε}` 都是贫集。
  have hμneg : FinitelyAdditive fun A => -μ A := fun A B h => by
    simp only [hμ A B h]
    ring
  have hP : ∀ j : ℕ, IsMeagerSet {χ | 1 / ((j : ℝ) + 1) ≤ μ (toSet χ)} := fun j =>
    isMeagerSet_ge hBP hμ hM htail (by positivity)
  have hQ : ∀ j : ℕ, IsMeagerSet {χ | 1 / ((j : ℝ) + 1) ≤ -μ (toSet χ)} := fun j =>
    isMeagerSet_ge hBP hμneg (M := B + ∑' n, |c n|) (fun A => by rw [abs_neg]; exact hM A)
      (fun K l => by simp only [htail]) (by positivity)
  -- 可数选择公理：它们的并 `Z` 是贫集，`μ ≠ 0` 的点都属于 `Z`。
  have hZ := isMeagerSet_iUnion_of_countableChoice hCC _ fun j => (hP j).union (hQ j)
  obtain ⟨U, hUo, hUd, hUZ⟩ := exists_dense_open_of_isMeagerSet hZ
  have hzero : ∀ χ, (∀ k, χ ∈ U k) → μ (toSet χ) = 0 := by
    intro χ hχ
    by_contra hne
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (abs_pos.2 hne)
    refine hUZ χ hχ (mem_iUnion.2 ⟨j, ?_⟩)
    rcases le_or_gt 0 (μ (toSet χ)) with h | h
    · exact Or.inl (show _ ≤ _ by rw [abs_of_nonneg h] at hj; exact hj.le)
    · exact Or.inr (show _ ≤ _ by rw [abs_of_neg h] at hj; exact hj.le)
  -- 由第二个事实（`l = 0`），`A` 是 `b₀' \ b₀` 与 `b₁' \ b₁` 的不相交并，四个集合上 `μ = 0`。
  obtain ⟨x, hx, h01, h23, hdisj, hunion⟩ := exists_decomposition U hUo hUd (fun _ => false) 0 A
  have hA : A ∩ {i | 0 ≤ i} = A := by ext i; simp
  have hμA : μ A = 0 := by
    rw [← hA, ← hunion, hμ _ _ hdisj, hμ.diff h01, hμ.diff h23, hzero _ (hx 0).2,
      hzero _ (hx 1).2, hzero _ (hx 2).2, hzero _ (hx 3).2]
    ring
  have : ν A - ∑' n, A.indicator c n = 0 := hμA
  linarith

end AC.Ch22
