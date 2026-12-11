import Mathlib.Combinatorics.SimpleGraph.Acyclic
import AC.Defs
import AC.Ch13.Trees

/-!
# 生成树（13.6 节：定义 13.9，定理 13.11）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 定义 13.9：`G` 的生成树是包含全部顶点的子图 `(X, F)`，它是树。顶点集不变的子图写成
  与 `G` 同一顶点类型、边包含于 `G` 的边的图 `T`，即 `T ≤ G`。
* 定理 13.11 正方向：按正文的证明，Zorn 引理是假设，用于不含圈的子图 `T ≤ G` 组成的偏序集；
  链的并不含圈引用 Mathlib 的 `isAcyclic_sSup_of_isAcyclic_directedOn`，添加一条边后仍不含圈
  引用 `IsAcyclic.sup_edge_of_not_reachable`。另有引用 Mathlib 的 `Connected.exists_isTree_le`。
* 定理 13.11 反方向：按正文的证明。顶点是 `none`（正文的 `r`）、`some (inl a)`（正文的 `(0, a)`，
  这里 `a` 取遍 `α`，不只是 `⋃ A i` 的元素）和 `some (inr i)`（正文的 `(1, i)`）。
-/

namespace AC.Ch13

open SimpleGraph

universe u

/-- 定理 13.11 的命题：每个连通图都有生成树（定义 13.9）。 -/
def SpanningTreePrinciple : Prop :=
  ∀ (V : Type u) (G : SimpleGraph V), G.Connected → ∃ T ≤ G, T.IsTree

/-- 定理 13.11：每个连通图都有生成树。引用 Mathlib 的 `Connected.exists_isTree_le`。 -/
theorem exists_spanningTree {V : Type u} {G : SimpleGraph V} (hG : G.Connected) :
    ∃ T ≤ G, T.IsTree :=
  hG.exists_isTree_le

/-- 定理 13.11（正文的证明）：Zorn 引理推出每个连通图都有生成树。 -/
theorem spanningTree_of_zorn : ZornLemma.{u} → SpanningTreePrinciple.{u} := by
  intro hZ V G hG
  classical
  -- `𝒮`：不含圈的子图 `T ≤ G`，按包含关系排序。
  let 𝒮 : Type u := {T : SimpleGraph V // T ≤ G ∧ T.IsAcyclic}
  -- 每条链有上界：空链以 `∅` 为上界，非空链的并不含圈。
  have hchain : ∀ c : Set 𝒮, IsChain (· ≤ ·) c → BddAbove c := by
    intro c hc
    refine ⟨⟨sSup (Subtype.val '' c), sSup_le ?_, ?_⟩, fun T hT => ?_⟩
    · rintro _ ⟨T, -, rfl⟩
      exact T.2.1
    · refine isAcyclic_sSup_of_isAcyclic_directedOn _ ?_ ?_
      · rintro _ ⟨T, -, rfl⟩
        exact T.2.2
      · rintro _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩
        rcases eq_or_ne T T' with rfl | hne
        · exact ⟨T.1, ⟨T, hT, rfl⟩, le_rfl, le_rfl⟩
        rcases hc hT hT' hne with h | h
        · exact ⟨T'.1, ⟨T', hT', rfl⟩, h, le_rfl⟩
        · exact ⟨T.1, ⟨T, hT, rfl⟩, le_rfl, h⟩
    · show T.1 ≤ sSup (Subtype.val '' c)
      exact le_sSup ⟨T, hT, rfl⟩
  -- 由 Zorn 引理，`𝒮` 有极大元 `F`。
  obtain ⟨F, hF⟩ := hZ 𝒮 hchain
  refine ⟨F.1, F.2.1, ⟨?_, F.2.2⟩⟩
  -- `F` 连通：否则取 `G` 中从 `u` 到 `v` 的路上第一条离开 `u` 所在部分的边 `e`，
  -- `F ∪ {e}` 仍不含圈，与 `F` 极大矛盾。
  have : Nonempty V := hG.nonempty
  refine Connected.mk fun u v => ?_
  by_contra huv
  obtain ⟨w⟩ := hG.preconnected u v
  obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart {x | F.1.Reachable u x} (Reachable.refl u) huv
  have hnr : ¬ F.1.Reachable d.fst d.snd := fun h => hd2 (hd1.trans h)
  let F' : 𝒮 := ⟨F.1 ⊔ edge d.fst d.snd, sup_le F.2.1 ((edge_le_iff G).2 (Or.inr d.adj)),
    F.2.2.sup_edge_of_not_reachable hnr⟩
  have hle : F ≤ F' := le_sup_left (a := F.1)
  have heq := hF F' hle
  have hadj : F'.1.Adj d.fst d.snd := by
    show (F.1 ⊔ edge d.fst d.snd).Adj d.fst d.snd
    rw [sup_adj, edge_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, d.adj.ne⟩
  rw [heq] at hadj
  exact hnr hadj.reachable

/-- 定理 13.11 反方向的图的边：`r` 与每个 `(0, a)` 相邻；`a ∈ A i` 时 `(1, i)` 与 `(0, a)`
相邻。`r` 写成 `none`，`(0, a)` 写成 `some (inl a)`，`(1, i)` 写成 `some (inr i)`。 -/
def choiceRel {I α : Type u} (S : I → Set α) : Option (α ⊕ I) → Option (α ⊕ I) → Prop
  | none, some (Sum.inl _) => True
  | some (Sum.inl a), some (Sum.inr i) => a ∈ S i
  | _, _ => False

/-- 定理 13.11 反方向：在 ZF 中，每个连通图都有生成树推出选择公理。 -/
theorem ac_of_spanningTree : SpanningTreePrinciple.{u} → AxiomOfChoice.{u} := by
  intro hST I α S hS
  classical
  let G : SimpleGraph (Option (α ⊕ I)) := SimpleGraph.fromRel (choiceRel S)
  -- `(1, i)` 的邻点都形如 `(0, a)`，其中 `a ∈ A i`。
  have hnb : ∀ i w, G.Adj (some (Sum.inr i)) w → ∃ a, w = some (Sum.inl a) ∧ a ∈ S i := by
    intro i w hw
    rcases hw with ⟨-, hw | hw⟩
    · rcases w with _ | a | j <;> simp [choiceRel] at hw
    · rcases w with _ | a | j
      · simp [choiceRel] at hw
      · exact ⟨a, rfl, hw⟩
      · simp [choiceRel] at hw
  -- 这个图连通：每个 `(0, a)` 与 `r` 相邻；`A i` 非空，所以每个 `(1, i)` 与某个 `(0, a)` 相邻。
  have hr : ∀ w, G.Reachable none w := by
    rintro (_ | a | i)
    · exact Reachable.refl _
    · exact Adj.reachable (show G.Adj none (some (Sum.inl a)) from
        ⟨by simp, Or.inl trivial⟩)
    · obtain ⟨a, ha⟩ := hS i
      have h1 : G.Adj none (some (Sum.inl a)) := ⟨by simp, Or.inl trivial⟩
      have h2 : G.Adj (some (Sum.inl a)) (some (Sum.inr i)) := ⟨by simp, Or.inl ha⟩
      exact h1.reachable.trans h2.reachable
  have hG : G.Connected := Connected.mk fun v w => (hr v).symm.trans (hr w)
  -- `T` 是它的生成树。
  obtain ⟨T, hTG, hT⟩ := hST _ G hG
  -- 对 `i ∈ I`，`T` 中从 `(1, i)` 到 `r` 恰有一条路，它的第二个顶点形如 `(0, a)`，`a ∈ A i`。
  have hf : ∀ i, ∃ a, a ∈ S i ∧ ∃ p : T.Walk (some (Sum.inr i)) none,
      p.IsPath ∧ p.snd = some (Sum.inl a) := by
    intro i
    obtain ⟨p, hp, -⟩ := hT.existsUnique_path (some (Sum.inr i)) none
    have hnil : ¬ p.Nil := Walk.not_nil_of_ne (by simp)
    obtain ⟨a, ha, haS⟩ := hnb i _ (hTG (p.adj_snd hnil))
    exact ⟨a, haS, p, hp, ha⟩
  exact ⟨fun i => (hf i).choose, fun i => (hf i).choose_spec.1⟩

end AC.Ch13
