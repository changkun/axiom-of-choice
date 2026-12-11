import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.SetTheory.Ordinal.Family
import AC.Ch14.Games

/-!
# 开博弈与闭博弈（定理 24.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 招的集合 `M` 带离散拓扑（`[DiscreteTopology M]`），`ℕ → M` 带 Mathlib 的乘积拓扑；
  `isOpen_iff_basicOpen` 说明它的开集就是正文用基本开集 `N_s`（`basicOpen s`）定义的开集。
  证明所用的拓扑基是 Mathlib 的柱集 `PiNat.cylinder`。
* 定理 24.1 按正文的证明：赢下的对局组成开集 `U` 的一方 P 的出招时刻是 `PT`，
  `stage U PT α` 是 `W_α`，沿序数用 `WellFounded.fix` 递归定义；`winSet` 是 `W`，`rank` 是秩 `ρ`。
  两个策略写成定义在全体局面上的规则 `ruleP`、`ruleQ`，取良序下的最小元
  （`WellFounded.min`）。正文的 (ii) 中比每个 `ρ(s⌢a)` 都大的序数取
  `⨆ a, ρ(s⌢a) + 1`，它存在由 Mathlib 的 `Ordinal.le_iSup` 保证。
-/

namespace AC.Ch24

open AC.Ch14

universe u

variable {M : Type u}

/-! ## 基本开集与开集 -/

/-- 24.2 节：基本开集 `N_s`，即以 `s` 开头的全体无穷序列。 -/
def basicOpen (s : List M) : Set (ℕ → M) := {x | restrict x s.length = s}

/-- 24.2 节：`x↾n = y↾n` 当且仅当 `x` 与 `y` 的前 `n` 项相同。 -/
theorem restrict_eq_iff {x y : ℕ → M} {n : ℕ} :
    restrict y n = restrict x n ↔ ∀ i, i < n → y i = x i := by
  constructor
  · intro h i hi
    have := congrArg (fun l : List M => l[i]?) h
    simpa [restrict, List.getElem?_map, List.getElem?_range hi] using this
  · exact restrict_congr

/-- 24.2 节：对局 `x` 属于基本开集 `N_{x↾n}`。 -/
theorem mem_basicOpen_restrict (x : ℕ → M) (n : ℕ) : x ∈ basicOpen (restrict x n) := by
  simp [basicOpen]

/-- 24.2 节：`N_{x↾n}` 就是 Mathlib 的柱集 `PiNat.cylinder x n`。 -/
theorem basicOpen_restrict (x : ℕ → M) (n : ℕ) :
    basicOpen (restrict x n) = PiNat.cylinder x n := by
  ext y
  simp only [basicOpen, length_restrict, Set.mem_ofPred_eq, PiNat.mem_cylinder_iff]
  exact restrict_eq_iff

/-- 24.2 节：`M` 取离散拓扑时，`M^ℕ` 的乘积拓扑中的开集就是正文的开集：对每个 `x ∈ A` 都有 `n`
使 `N_{x↾n} ⊆ A`。 -/
theorem isOpen_iff_basicOpen [TopologicalSpace M] [DiscreteTopology M] {A : Set (ℕ → M)} :
    IsOpen A ↔ ∀ x ∈ A, ∃ n, basicOpen (restrict x n) ⊆ A := by
  rw [(PiNat.isTopologicalBasis_cylinders fun _ : ℕ => M).isOpen_iff]
  constructor
  · rintro h x hx
    obtain ⟨_, ⟨y, n, rfl⟩, hxy, hsub⟩ := h x hx
    refine ⟨n, ?_⟩
    rw [basicOpen_restrict, PiNat.mem_cylinder_iff_eq.1 hxy]
    exact hsub
  · intro h x hx
    obtain ⟨n, hn⟩ := h x hx
    exact ⟨_, ⟨x, n, rfl⟩, PiNat.self_mem_cylinder x n, by rwa [← basicOpen_restrict]⟩

/-! ## 定理 24.1 的证明：局面的集合 `W_α` 和秩 -/

section Rank

variable (U : Set (ℕ → M)) (PT : ℕ → Prop)

/-- 定理 24.1 的证明：条件 (a)，`N_s ⊆ U`。 -/
def Base (s : List M) : Prop := basicOpen s ⊆ U

/-- 定理 24.1 的证明：沿全体序数递归定义的局面的集合 `W_α`。`PT n` 说长度为 `n` 的局面轮到 P。 -/
noncomputable def stage : Ordinal.{u} → Set (List M) :=
  wellFounded_lt.fix fun α rec => {s | Base U s ∨
    (PT s.length ∧ ∃ a, ∃ β, ∃ h : β < α, s ++ [a] ∈ rec β h) ∨
    (¬ PT s.length ∧ ∀ a, ∃ β, ∃ h : β < α, s ++ [a] ∈ rec β h)}

/-- 定理 24.1 的证明：`W`，属于某个 `W_α` 的局面全体。 -/
def winSet : Set (List M) := {s | ∃ α, s ∈ stage U PT α}

/-- 定理 24.1 的证明：`s ∈ W` 的秩 `ρ(s)`，使 `s ∈ W_α` 的最小序数 `α`。 -/
noncomputable def rank (s : List M) : Ordinal.{u} := sInf {α | s ∈ stage U PT α}

variable {U PT}

/-- 定理 24.1 的证明：`s ∈ W_α` 当且仅当 (a)、(b)、(c) 之一成立。 -/
theorem mem_stage {α : Ordinal.{u}} {s : List M} :
    s ∈ stage U PT α ↔ Base U s ∨
      (PT s.length ∧ ∃ a, ∃ β < α, s ++ [a] ∈ stage U PT β) ∨
      (¬ PT s.length ∧ ∀ a, ∃ β < α, s ++ [a] ∈ stage U PT β) := by
  rw [stage, WellFounded.fix_eq]
  simp only [Set.mem_ofPred_eq, exists_prop]

/-- 定理 24.1 的证明：`s ∈ W` 时 `s ∈ W_{ρ(s)}`。 -/
theorem rank_mem {s : List M} (h : s ∈ winSet U PT) : s ∈ stage U PT (rank U PT s) :=
  csInf_mem h

/-- 定理 24.1 的证明：`s ∈ W_α` 时 `ρ(s) ≤ α`。 -/
theorem rank_le {s : List M} {α : Ordinal.{u}} (h : s ∈ stage U PT α) : rank U PT s ≤ α :=
  csInf_le' h

/-- 定理 24.1 的证明：(a) 成立的局面属于 `W_0`。 -/
theorem mem_winSet_of_base {s : List M} (h : Base U s) : s ∈ winSet U PT :=
  ⟨0, mem_stage.2 (Or.inl h)⟩

/-- 定理 24.1 的证明：`ρ(s) = 0` 当且仅当 `N_s ⊆ U`。 -/
theorem rank_eq_zero_iff [Nonempty M] {s : List M} (h : s ∈ winSet U PT) :
    rank U PT s = 0 ↔ Base U s := by
  constructor
  · intro h0
    have hs := rank_mem h
    rw [h0, mem_stage] at hs
    rcases hs with hb | ⟨-, -, β, hβ, -⟩ | ⟨-, hall⟩
    · exact hb
    · exact (not_lt_zero hβ).elim
    · obtain ⟨β, hβ, -⟩ := hall (Classical.arbitrary M)
      exact (not_lt_zero hβ).elim
  · intro hb
    exact le_antisymm (rank_le (α := 0) (mem_stage.2 (Or.inl hb))) zero_le

/-- 定理 24.1 的证明：`ρ(s) > 0` 时，在 `s` 处轮到 P，有 `a` 使 `s⌢a ∈ W` 并且 `ρ(s⌢a) < ρ(s)`；
轮到 Q，对每个 `a` 都有 `s⌢a ∈ W` 并且 `ρ(s⌢a) < ρ(s)`。 -/
theorem rank_descent {s : List M} (h : s ∈ winSet U PT) (hpos : 0 < rank U PT s) :
    (PT s.length → ∃ a, s ++ [a] ∈ winSet U PT ∧ rank U PT (s ++ [a]) < rank U PT s) ∧
      (¬ PT s.length → ∀ a, s ++ [a] ∈ winSet U PT ∧ rank U PT (s ++ [a]) < rank U PT s) := by
  have hs := rank_mem h
  rw [mem_stage] at hs
  rcases hs with hb | ⟨hp, a, β, hβ, hmem⟩ | ⟨hq, hall⟩
  · -- (a) 成立时 `ρ(s) = 0`。
    exact absurd (rank_le (α := 0) (mem_stage.2 (Or.inl hb))) (not_le.2 hpos)
  · exact ⟨fun _ => ⟨a, ⟨β, hmem⟩, (rank_le hmem).trans_lt hβ⟩, fun hq => absurd hp hq⟩
  · refine ⟨fun hp => absurd hp hq, fun _ a => ?_⟩
    obtain ⟨β, hβ, hmem⟩ := hall a
    exact ⟨⟨β, hmem⟩, (rank_le hmem).trans_lt hβ⟩

/-- 定理 24.1 的证明，封闭性质 (i)：在 `s` 处轮到 P，如果有 `a` 使 `s⌢a ∈ W`，那么 `s ∈ W`。 -/
theorem mem_winSet_of_P {s : List M} (hp : PT s.length) {a : M} (h : s ++ [a] ∈ winSet U PT) :
    s ∈ winSet U PT :=
  ⟨rank U PT (s ++ [a]) + 1, mem_stage.2 (Or.inr (Or.inl
    ⟨hp, a, rank U PT (s ++ [a]), lt_add_one _, rank_mem h⟩))⟩

/-- 定理 24.1 的证明，封闭性质 (ii)：在 `s` 处轮到 Q，如果对每个 `a` 都有 `s⌢a ∈ W`，那么 `s ∈ W`。
比每个 `ρ(s⌢a)` 都大的序数取 `⨆ a, ρ(s⌢a) + 1`。 -/
theorem mem_winSet_of_Q {s : List M} (hq : ¬ PT s.length) (h : ∀ a, s ++ [a] ∈ winSet U PT) :
    s ∈ winSet U PT :=
  ⟨⨆ a, (rank U PT (s ++ [a]) + 1), mem_stage.2 (Or.inr (Or.inr ⟨hq, fun a =>
    ⟨rank U PT (s ++ [a]), (lt_add_one _).trans_le (Ordinal.le_iSup _ a), rank_mem (h a)⟩⟩))⟩

end Rank

/-! ## 定理 24.1 的证明：两个策略 -/

section Strategies

variable (U : Set (ℕ → M)) (PT : ℕ → Prop) {r : M → M → Prop} (hr : WellFounded r) [Nonempty M]

open Classical in
/-- 定理 24.1 的证明，情形一中 P 的规则：`s ∈ W` 并且 `ρ(s) > 0` 时，出使 `s⌢a ∈ W` 并且
`ρ(s⌢a) < ρ(s)` 的最小的招 `a`；其他情形出 `M` 的最小元。 -/
noncomputable def ruleP (s : List M) : M :=
  if h : s ∈ winSet U PT ∧ 0 < rank U PT s ∧
      {a | s ++ [a] ∈ winSet U PT ∧ rank U PT (s ++ [a]) < rank U PT s}.Nonempty then
    hr.min _ h.2.2
  else hr.min Set.univ Set.univ_nonempty

open Classical in
/-- 定理 24.1 的证明，情形二中 Q 的规则：`s ∉ W` 时，出使 `s⌢a ∉ W` 的最小的招 `a`；
其他情形出 `M` 的最小元。 -/
noncomputable def ruleQ (s : List M) : M :=
  if h : s ∉ winSet U PT ∧ {a | s ++ [a] ∉ winSet U PT}.Nonempty then hr.min _ h.2
  else hr.min Set.univ Set.univ_nonempty

variable {U PT hr}

/-- 定理 24.1 的证明，情形一：`⟨⟩ ∈ W` 时，P 在每一步都按 `ruleP` 出招的对局属于 `U`。 -/
theorem ruleP_wins (h0 : ([] : List M) ∈ winSet U PT) (x : ℕ → M)
    (hx : ∀ n, PT n → x n = ruleP U PT hr (restrict x n)) : x ∈ U := by
  -- 只要 `x↾n ∈ W` 并且 `ρ(x↾n) > 0`，不论轮到谁，都有 `x↾(n+1) ∈ W` 并且秩变小。
  have step : ∀ n, restrict x n ∈ winSet U PT → 0 < rank U PT (restrict x n) →
      restrict x (n + 1) ∈ winSet U PT ∧
        rank U PT (restrict x (n + 1)) < rank U PT (restrict x n) := by
    intro n hn hpos
    have hd := rank_descent hn hpos
    rw [length_restrict] at hd
    rw [restrict_succ]
    by_cases hp : PT n
    · obtain ⟨a, ha⟩ := hd.1 hp
      have hne : {a | restrict x n ++ [a] ∈ winSet U PT ∧
          rank U PT (restrict x n ++ [a]) < rank U PT (restrict x n)}.Nonempty := ⟨a, ha⟩
      rw [hx n hp, ruleP, dite_eq_left ⟨hn, hpos, hne⟩]
      exact hr.min_mem _ hne
    · exact hd.2 hp _
  -- 不存在无穷的严格递减的序数序列，所以有 `n` 使 `x↾n ∈ W` 并且 `ρ(x↾n) = 0`。
  obtain ⟨n, hn, h0n⟩ : ∃ n, restrict x n ∈ winSet U PT ∧ rank U PT (restrict x n) = 0 := by
    by_contra hall
    push Not at hall
    have hW : ∀ n, restrict x n ∈ winSet U PT := by
      intro n
      induction n with
      | zero => exact h0
      | succ n ih => exact (step n ih (pos_iff_ne_zero.2 (hall n ih))).1
    let f : ℕ → Ordinal.{u} := fun n => rank U PT (restrict x n)
    obtain ⟨m, hm⟩ := csInf_mem (Set.range_nonempty f)
    have hlt : f (m + 1) < f m :=
      (step m (hW m) (pos_iff_ne_zero.2 (hall m (hW m)))).2
    rw [hm] at hlt
    exact not_lt.2 (csInf_le' (s := Set.range f) ⟨m + 1, rfl⟩) hlt
  -- 这时 `N_{x↾n} ⊆ U`，从而 `x ∈ U`。
  exact (rank_eq_zero_iff hn).1 h0n (mem_basicOpen_restrict x n)

/-- 定理 24.1 的证明，情形二：`⟨⟩ ∉ W` 时，Q 在每一步都按 `ruleQ` 出招的对局不属于 `U`。 -/
theorem ruleQ_wins (h0 : ([] : List M) ∉ winSet U PT)
    (hU : ∀ x ∈ U, ∃ n, basicOpen (restrict x n) ⊆ U) (x : ℕ → M)
    (hx : ∀ n, ¬ PT n → x n = ruleQ U PT hr (restrict x n)) : x ∉ U := by
  -- 对 `n` 归纳，`x↾n ∉ W`。
  have hW : ∀ n, restrict x n ∉ winSet U PT := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [restrict_succ]
      by_cases hp : PT n
      · -- 轮到 P 时，由 (i)，P 出任何招都不进入 `W`。
        exact fun h => ih (mem_winSet_of_P (by rwa [length_restrict]) h)
      · -- 轮到 Q 时由规则；由 (ii)，这样的招存在。
        have hne : {a | restrict x n ++ [a] ∉ winSet U PT}.Nonempty := by
          by_contra hne
          rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hne
          exact ih (mem_winSet_of_Q (by rwa [length_restrict]) fun a => not_not.1 (hne a))
        rw [hx n hp, ruleQ, dite_eq_left ⟨ih, hne⟩]
        exact hr.min_mem _ hne
  -- 如果 `x ∈ U`，有 `n` 使 `N_{x↾n} ⊆ U`，即 `x↾n ∈ W_0 ⊆ W`，矛盾。
  intro hxU
  obtain ⟨n, hn⟩ := hU x hxU
  exact hW n (mem_winSet_of_base hn)

end Strategies

/-! ## 定理 24.1 -/

/-- 定理 24.1 的证明所用：对局服从 I 的策略 `σ s = rule s` 时，它的每个偶数项都是 `rule`
在它前面那一段上的值。 -/
theorem followsI_rule {rule : List M → M} {x : ℕ → M}
    (hx : FollowsI (fun p : PosI M => rule p.1) x) : ∀ n, Even n → x n = rule (restrict x n) := by
  rintro n ⟨k, rfl⟩
  rw [← two_mul]
  exact hx k

/-- 定理 24.1 的证明所用：对局服从 II 的策略 `τ s = rule s` 时，它的每个奇数项都是 `rule`
在它前面那一段上的值。 -/
theorem followsII_rule {rule : List M → M} {x : ℕ → M}
    (hx : FollowsII (fun p : PosII M => rule p.1) x) : ∀ n, Odd n → x n = rule (restrict x n) := by
  rintro n ⟨k, rfl⟩
  exact hx k

/-- 定理 24.1：设 `M` 是非空集合，`M` 上有良序，`A ⊆ M^ℕ` 是开集或闭集（`M` 取离散拓扑，
`M^ℕ` 取乘积拓扑）。则招取自 `M` 的博弈 `G(A)` 是决定的。 -/
theorem isDetermined_of_isOpen_or_isClosed [TopologicalSpace M] [DiscreteTopology M] [Nonempty M]
    (hwo : ∃ r : M → M → Prop, IsWellOrder M r) {A : Set (ℕ → M)} (hA : IsOpen A ∨ IsClosed A) :
    IsDetermined A := by
  obtain ⟨r, hr⟩ := hwo
  have hwf : WellFounded r := hr.wf
  rcases hA with hA | hA
  · -- `A` 是开集：P 是 I，`U = A`，P 在长度为偶数的局面出招。
    have hU := isOpen_iff_basicOpen.1 hA
    by_cases h0 : ([] : List M) ∈ winSet A Even
    · exact Or.inl ⟨fun p => ruleP A Even hwf p.1,
        fun x hx => ruleP_wins h0 x (followsI_rule hx)⟩
    · exact Or.inr ⟨fun p => ruleQ A Even hwf p.1, fun x hx => ruleQ_wins h0 hU x
        fun n hn => followsII_rule hx n (Nat.not_even_iff_odd.1 hn)⟩
  · -- `A` 是闭集：P 是 II，`U = M^ℕ \ A`，P 在长度为奇数的局面出招。
    have hU := isOpen_iff_basicOpen.1 hA.isOpen_compl
    by_cases h0 : ([] : List M) ∈ winSet Aᶜ Odd
    · exact Or.inr ⟨fun p => ruleP Aᶜ Odd hwf p.1,
        fun x hx => ruleP_wins h0 x (followsII_rule hx)⟩
    · exact Or.inl ⟨fun p => ruleQ Aᶜ Odd hwf p.1, fun x hx => not_not.1 (ruleQ_wins h0 hU x
        fun n hn => followsI_rule hx n (Nat.not_odd_iff_even.1 hn))⟩

/-- 定理 24.1 第二句：`ℕ^ℕ` 的每个开子集和每个闭子集都是决定的。良序取自然数的通常顺序。 -/
theorem isDetermined_nat_of_isOpen_or_isClosed {A : Set (ℕ → ℕ)} (hA : IsOpen A ∨ IsClosed A) :
    IsDetermined A :=
  isDetermined_of_isOpen_or_isClosed ⟨(· < ·), inferInstance⟩ hA

end AC.Ch24
