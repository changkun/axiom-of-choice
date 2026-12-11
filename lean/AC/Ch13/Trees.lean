import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import AC.Defs

/-!
# 图与树（13.1 节：定义 13.1 至 13.4，引理 13.1、13.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 图是 Mathlib 的 `SimpleGraph V`：顶点集是类型 `V`，`G.Adj x y` 说 `{x, y}` 是边。
  它与定义 13.1 的 `E ⊆ [X]²` 是一回事，`G.edgeSet` 是边组成的集合。
* 路是 Mathlib 的 `Walk` 加上 `IsPath`（各项互不相同），圈是 `IsCycle`，连通是
  `Connected`，树是 `IsTree`（连通并且不含圈）。Mathlib 的连通图和树都要求至少有一个顶点。
* 有限分支 `FinitelyBranching`，子顶点 `IsChild`，枝 `IsBranch` 照正文写。层 `level` 写成
  从根出发的距离，`length_eq_level` 说明在树中它就是从根出发的路的长度；`isChild_iff` 说明
  子顶点就是相邻并且层大 `1` 的顶点。
* 引理 13.1 引用 Mathlib 的 `IsTree.existsUnique_path`；引理 13.2 按正文的证明。
-/

namespace AC.Ch13

open SimpleGraph

universe u

variable {V : Type u}

/-! ## 定义 13.1 至 13.4 -/

/-- 定义 13.1：图 `G` 有限分支：每个顶点只与有限多个顶点相邻。 -/
def FinitelyBranching (G : SimpleGraph V) : Prop := ∀ v, (G.neighborSet v).Finite

/-- 引理 13.1：树 `T` 的任意两个顶点之间恰有一条路。引用 Mathlib 的 `IsTree.existsUnique_path`。 -/
theorem existsUnique_path {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    ∃! p : T.Walk u v, p.IsPath :=
  hT.existsUnique_path u v

/-- 13.1 节：有根树 `(T, r)` 中顶点 `v` 的层，即从 `r` 到 `v` 的路的长度
（`length_eq_level`）。这里写成 `r` 与 `v` 的距离。 -/
noncomputable def level (T : SimpleGraph V) (r v : V) : ℕ := T.dist r v

/-- 13.1 节：有根树 `(T, r)` 中 `w` 是 `v` 的子顶点（`v` 是 `w` 的父顶点）：从 `r` 到 `w`
的路 `(x₀, …, xₘ)` 有 `m ≥ 1`，并且 `xₘ₋₁ = v`。由引理 13.1，这样的路只有一条。 -/
def IsChild (T : SimpleGraph V) (r v w : V) : Prop :=
  ∃ p : T.Walk r w, p.IsPath ∧ ¬ p.Nil ∧ p.penultimate = v

/-- 定义 13.4：有根树 `(T, r)` 的枝：定义在 `ℕ` 上的函数 `n ↦ f n`，`f 0 = r`，
并且每个 `f (n + 1)` 是 `f n` 的子顶点。 -/
def IsBranch (T : SimpleGraph V) (r : V) (f : ℕ → V) : Prop :=
  f 0 = r ∧ ∀ n, IsChild T r (f n) (f (n + 1))

/-! ## 层与子顶点 -/

section Levels

variable {T : SimpleGraph V} {r : V}

/-- 13.1 节：在树中，从 `r` 到 `v` 的每条路的长度都是 `v` 的层。 -/
theorem length_eq_level (hT : T.IsTree) {v : V} {p : T.Walk r v} (hp : p.IsPath) :
    p.length = level T r v := by
  obtain ⟨q, hq, hql⟩ := hT.connected.exists_path_of_dist r v
  have := (hT.existsUnique_path r v).unique hp hq
  subst this
  exact hql

/-- 13.1 节：根的层是 `0`，并且只有根的层是 `0`。 -/
theorem level_eq_zero_iff (hT : T.IsTree) {v : V} : level T r v = 0 ↔ v = r := by
  rw [level, hT.connected.dist_eq_zero_iff]
  exact eq_comm

/-- 13.1 节：在树中，`w` 是 `v` 的子顶点，当且仅当 `w` 与 `v` 相邻并且层比 `v` 大 `1`。 -/
theorem isChild_iff (hT : T.IsTree) {v w : V} :
    IsChild T r v w ↔ T.Adj v w ∧ level T r w = level T r v + 1 := by
  classical
  constructor
  · rintro ⟨p, hp, hnil, rfl⟩
    have hadj : T.Adj p.penultimate w := p.adj_penultimate hnil
    refine ⟨hadj, ?_⟩
    have hw : level T r w = p.length := (length_eq_level hT hp).symm
    have hv : level T r p.penultimate ≤ p.length - 1 := by
      rw [← p.length_dropLast]
      exact dist_le _
    have hpos : 0 < p.length := by
      rw [← Walk.not_nil_iff_lt_length] at *
      exact hnil
    rcases hT.dist_eq_dist_add_one_of_adj r hadj with h | h
    · exfalso
      change level T r p.penultimate = level T r w + 1 at h
      omega
    · exact h
  · rintro ⟨hadj, hlev⟩
    obtain ⟨q, hq, hql⟩ := hT.connected.exists_path_of_dist r v
    have hw : w ∉ q.support := by
      intro hw
      have h1 : level T r w ≤ (q.takeUntil w hw).length := dist_le _
      have h2 := q.length_takeUntil_le_length hw
      change q.length = level T r v at hql
      omega
    refine ⟨q.concat hadj, hq.concat hw hadj, ?_, ?_⟩
    · rw [← Walk.length_eq_zero_iff, Walk.length_concat]
      omega
    · exact Walk.penultimate_concat q hadj

/-- 13.1 节：根以外的每个顶点都有父顶点。 -/
theorem exists_parent (hT : T.IsTree) {w : V} (hw : w ≠ r) : ∃ v, IsChild T r v w := by
  obtain ⟨p, hp, -⟩ := hT.connected.exists_path_of_dist r w
  exact ⟨p.penultimate, p, hp, Walk.not_nil_of_ne (Ne.symm hw), rfl⟩

/-- 13.1 节：父顶点是唯一的。 -/
theorem IsChild.unique (hT : T.IsTree) {v v' w : V} (h : IsChild T r v w)
    (h' : IsChild T r v' w) : v = v' := by
  obtain ⟨p, hp, -, rfl⟩ := h
  obtain ⟨p', hp', -, rfl⟩ := h'
  rw [(hT.existsUnique_path r w).unique hp hp']

/-- 定义 13.4 之后：枝上的 `f n` 在第 `n` 层。 -/
theorem IsBranch.level_eq (hT : T.IsTree) {f : ℕ → V} (hf : IsBranch T r f) (n : ℕ) :
    level T r (f n) = n := by
  induction n with
  | zero => rw [hf.1]; exact (level_eq_zero_iff hT).2 rfl
  | succ n ih => rw [((isChild_iff hT).1 (hf.2 n)).2, ih]

/-- 13.1 节：有根树的子顶点都与它相邻，所以有限分支的树中每个顶点只有有限多个子顶点。 -/
theorem finite_children (hT : T.IsTree) (hfb : FinitelyBranching T) (v : V) :
    {w | IsChild T r v w}.Finite :=
  (hfb v).subset fun _ hw => ((isChild_iff hT).1 hw).1

/-- 13.1 节：层不小于 `n` 的顶点存在时，第 `n` 层非空。 -/
theorem exists_level_eq (hT : T.IsTree) {v : V} {n : ℕ} (hn : n ≤ level T r v) :
    ∃ w, level T r w = n := by
  generalize hm : level T r v = m at hn
  induction m generalizing v with
  | zero => exact ⟨v, by omega⟩
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h | h
    · have hv : v ≠ r := fun hv => by
        rw [hv, (level_eq_zero_iff hT).2 rfl] at hm
        omega
      obtain ⟨w, hw⟩ := exists_parent hT hv
      have := ((isChild_iff hT).1 hw).2
      exact ih (v := w) (by omega) (by omega)
    · exact ⟨v, by omega⟩

end Levels

/-! ## 引理 13.2 -/

section Parent

variable (r : V) (p : V → V)

/-- 引理 13.2 的图：顶点集是 `V`，边是全体 `{v, p v}`，`v ≠ r`。`p r` 不用。 -/
def parentGraph : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ v, v ≠ r ∧ e = s(v, p v)}

variable {r p}

/-- 引理 13.2 的图：`a` 与 `b` 相邻，当且仅当 `a ≠ b`，并且 `b = p a`（`a ≠ r`）或
`a = p b`（`b ≠ r`）。 -/
theorem parentGraph_adj {a b : V} :
    (parentGraph r p).Adj a b ↔ a ≠ b ∧ ((a ≠ r ∧ p a = b) ∨ (b ≠ r ∧ p b = a)) := by
  simp only [parentGraph, fromEdgeSet_adj, Set.mem_ofPred_eq, Sym2.eq_iff]
  constructor
  · rintro ⟨⟨v, hv, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩, hne⟩
    · exact ⟨hne, Or.inl ⟨hv, rfl⟩⟩
    · exact ⟨hne, Or.inr ⟨hv, rfl⟩⟩
  · rintro ⟨hne, (⟨ha, rfl⟩ | ⟨hb, rfl⟩)⟩
    · exact ⟨⟨a, ha, Or.inl ⟨rfl, rfl⟩⟩, hne⟩
    · exact ⟨⟨b, hb, Or.inr ⟨rfl, rfl⟩⟩, hne⟩

/-- 引理 13.2：设 `ℓ v = 0` 当且仅当 `v = r`，并且对每个 `v ≠ r` 有 `ℓ (p v) = ℓ v - 1`。
则 `parentGraph r p` 是树；在有根树 `(T, r)` 中，`v` 的层是 `ℓ v`，`u` 是 `v` 的父顶点
当且仅当 `v ≠ r` 并且 `u = p v`。 -/
theorem parentGraph_isTree (ℓ : V → ℕ) (hℓ : ∀ v, ℓ v = 0 ↔ v = r)
    (hp : ∀ v, v ≠ r → ℓ (p v) = ℓ v - 1) :
    (parentGraph r p).IsTree ∧ (∀ v, level (parentGraph r p) r v = ℓ v) ∧
      ∀ u v, IsChild (parentGraph r p) r u v ↔ v ≠ r ∧ p v = u := by
  classical
  set T := parentGraph r p
  -- 与 `x` 相邻、`ℓ` 值不大于 `ℓ x` 的顶点只能是 `p x`，并且这时 `x ≠ r`。
  have hnb : ∀ x y, T.Adj x y → ℓ y ≤ ℓ x → x ≠ r ∧ y = p x := by
    intro x y hxy hle
    rcases (parentGraph_adj.1 hxy).2 with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · exact ⟨hx, rfl⟩
    · exfalso
      have h1 := hp y hy
      have h2 : ℓ y ≠ 0 := fun h => hy ((hℓ y).1 h)
      omega
  -- 序列 `v, p v, p (p v), …` 经过 `ℓ v` 步到达 `r`，各项的 `ℓ` 值不同，是一条路。
  have hpath : ∀ n v, ℓ v = n →
      ∃ q : T.Walk v r, q.IsPath ∧ q.length = n ∧ ∀ x ∈ q.support, ℓ x ≤ n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      rw [(hℓ v).1 hv]
      exact ⟨Walk.nil, Walk.IsPath.nil, rfl, fun x hx => by
        rw [Walk.support_nil, List.mem_singleton] at hx
        rw [hx, (hℓ r).2 rfl]⟩
    | succ n ih =>
      intro v hv
      have hvr : v ≠ r := fun h => by rw [(hℓ v).2 h] at hv; omega
      have hpv : ℓ (p v) = n := by rw [hp v hvr, hv]; rfl
      obtain ⟨q, hq, hql, hqs⟩ := ih (p v) hpv
      have hne : v ≠ p v := fun h => by rw [← h] at hpv; omega
      have hadj : T.Adj v (p v) := parentGraph_adj.2 ⟨hne, Or.inl ⟨hvr, rfl⟩⟩
      have hvq : v ∉ q.support := fun h => by have := hqs v h; omega
      refine ⟨Walk.cons hadj q, (Walk.cons_isPath_iff hadj q).2 ⟨hq, hvq⟩, by
        rw [Walk.length_cons, hql], ?_⟩
      intro x hx
      rw [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · have := hqs x hx; omega
  -- `T` 连通：每个顶点都与 `r` 之间有路。
  have hconn : T.Connected := by
    have : Nonempty V := ⟨r⟩
    refine Connected.mk fun a b => ?_
    obtain ⟨qa, -, -, -⟩ := hpath (ℓ a) a rfl
    obtain ⟨qb, -, -, -⟩ := hpath (ℓ b) b rfl
    exact qa.reachable.trans qb.reachable.symm
  -- `T` 不含圈：取圈上 `ℓ` 值最大的一项 `x`，它在圈上的前后两项都等于 `p x`。
  have hacyc : T.IsAcyclic := by
    intro v c hc
    obtain ⟨x, hxc, hmax⟩ := c.support.toFinset.exists_max_image ℓ
      ⟨v, List.mem_toFinset.2 c.start_mem_support⟩
    rw [List.mem_toFinset] at hxc
    let c' := c.rotate x hxc
    have hc' : c'.IsCycle := hc.rotate hxc
    have hmem : ∀ y ∈ c'.support, ℓ y ≤ ℓ x := fun y hy =>
      hmax y (List.mem_toFinset.2 ((c.mem_support_rotate_iff x hxc).1 hy))
    have hnil := hc'.not_nil
    have h1 := hnb x c'.snd (c'.adj_snd hnil) (hmem _ (c'.getVert_mem_support 1))
    have h2 := hnb x c'.penultimate (c'.adj_penultimate hnil).symm
      (hmem _ (c'.getVert_mem_support _))
    exact hc'.snd_ne_penultimate (h1.2.trans h2.2.symm)
  have htree : T.IsTree := ⟨hconn, hacyc⟩
  -- 第 `v` 层：上面的路倒过来是从 `r` 到 `v` 的路，长度为 `ℓ v`。
  have hlevel : ∀ v, level T r v = ℓ v := by
    intro v
    obtain ⟨q, hq, hql, -⟩ := hpath (ℓ v) v rfl
    rw [← length_eq_level htree hq.reverse, Walk.length_reverse, hql]
  refine ⟨htree, hlevel, fun u v => ?_⟩
  rw [isChild_iff htree, hlevel, hlevel]
  constructor
  · rintro ⟨hadj, hl⟩
    rcases (parentGraph_adj.1 hadj).2 with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · have := hp u hu; omega
    · exact ⟨hv, rfl⟩
  · rintro ⟨hv, rfl⟩
    have hv0 : ℓ v ≠ 0 := fun h => hv ((hℓ v).1 h)
    have hne : p v ≠ v := fun h => by have := hp v hv; rw [h] at this; omega
    refine ⟨parentGraph_adj.2 ⟨hne, Or.inr ⟨hv, rfl⟩⟩, ?_⟩
    have := hp v hv
    omega

end Parent

end AC.Ch13
