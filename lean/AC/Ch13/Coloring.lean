import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Data.Set.Finite.List
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order
import AC.Defs
import AC.Sec05
import AC.Ch09.Compact
import AC.Ch13.Konig

/-!
# 着色与 de Bruijn–Erdős 定理（13.4 节：定义 13.7，定理 13.6 至 13.8）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 定义 13.7：图 `G` 的 `k` 着色是 Mathlib 的 `G.Coloring (Fin k)`，即函数 `X → Fin k`，
  相邻的顶点颜色不同；`G.Colorable k` 说它存在。颜色 `{1, …, k}` 写成 `Fin k`。
* 有限子图是 Mathlib 的 `G.Subgraph`，顶点集 `H.verts` 有限；`H.coe` 是它作为一个图，
  顶点是 `H.verts` 的元素。
* 定理 13.6：按正文的证明。树的顶点是 `G_n` 的着色，写成颜色的列表；由引理 13.2 这是
  有根树；良序由列表的编码 `Encodable.encode` 给出，再用定理 13.1。
* 定理 13.7：正文用紧致性定理（定理 0.1.5），由超滤子引理推出紧致性定理是定理 7.11，在 Lean
  中只有陈述。这里的证明以超滤子引理为假设，换成同一类紧致性论证：由定理 9.1，
  `{0, …, k - 1}^X` 是紧的；对每条边，两端颜色不同的点组成闭集；有限多条边只涉及有限子图，
  它的着色在其余顶点上取颜色 `0`，给出这些闭集的公共点。这正是正文的结构 `𝓜` 的做法。
  照正文用紧致性定理的证明见 `AC.Ch13.Logic`。
* 定理 13.8：只有陈述。
-/

namespace AC.Ch13

open SimpleGraph

universe u

/-- 定理 13.7 的命题（`k` 色的 de Bruijn–Erdős 定理）：对每个图 `G`，如果它的每个有限子图都
可以 `k` 着色，那么 `G` 可以 `k` 着色。 -/
def DeBruijnErdos (k : ℕ) : Prop :=
  ∀ (X : Type u) (G : SimpleGraph X),
    (∀ H : G.Subgraph, H.verts.Finite → H.coe.Colorable k) → G.Colorable k

/-- 定理 13.6、13.7 的证明：`G` 在 `S` 上的子图的 `k` 着色给出 `S` 上的颜色，`S` 中相邻的
两个顶点颜色不同。 -/
theorem exists_coloring_on {X : Type u} {G : SimpleGraph X} {k : ℕ} (hk : 0 < k) (S : Set X)
    (hS : ((⊤ : G.Subgraph).induce S).coe.Colorable k) :
    ∃ d : X → Fin k, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → d x ≠ d y := by
  classical
  obtain ⟨C⟩ := hS
  refine ⟨fun x => if hx : x ∈ S then C ⟨x, hx⟩ else ⟨0, hk⟩, fun x hx y hy hxy => ?_⟩
  simp only [hx, hy, dite_true]
  exact C.valid (show ((⊤ : G.Subgraph).induce S).Adj x y from ⟨hx, hy, hxy⟩)

/-! ## 定理 13.6 -/

/-- 定理 13.6（de Bruijn–Erdős 定理，顶点集可数）：设 `k` 是正整数，`G` 是图，顶点集 `X`
可数（定义 0.5.3）。如果 `G` 的每个有限子图都可以 `k` 着色，那么 `G` 可以 `k` 着色。 -/
theorem deBruijnErdos_of_isCountable {k : ℕ} (hk : 0 < k) {X : Type u}
    (hX : Sec05.IsCountable X) (G : SimpleGraph X)
    (h : ∀ H : G.Subgraph, H.verts.Finite → H.coe.Colorable k) : G.Colorable k := by
  classical
  rcases hX with hfin | he
  · -- `X` 有限时 `G` 本身是有限子图。
    have := hfin
    exact Colorable.of_hom (Subgraph.topIso (G := G)).symm.toEmbedding.toHom
      (h ⊤ (Set.toFinite _))
  obtain ⟨e⟩ := he
  -- `x n` 是第 `n` 个顶点，`G_n` 是 `G` 在 `{x j | j < n}` 上的子图。
  let x : ℕ → X := e.symm
  -- 树的顶点：`G_n` 的 `k` 着色 `d`，写成颜色的列表 `(d x₀, …, d xₙ₋₁)`。
  let P : List (Fin k) → Prop := fun d =>
    ∀ i j (hi : i < d.length) (hj : j < d.length), G.Adj (x i) (x j) → d[i] ≠ d[j]
  let Y : Type := {d : List (Fin k) // P d}
  let r : Y := ⟨[], fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  let p : Y → Y := fun d => ⟨d.1.dropLast, fun i j hi hj hadj => by
    rw [List.getElem_dropLast, List.getElem_dropLast]
    rw [List.length_dropLast] at hi hj
    exact d.2 i j (by omega) (by omega) hadj⟩
  let ℓ : Y → ℕ := fun d => d.1.length
  have hℓ : ∀ d, ℓ d = 0 ↔ d = r := by
    intro d
    constructor
    · intro h0
      exact Subtype.ext (List.eq_nil_of_length_eq_zero h0)
    · rintro rfl
      rfl
  have hp : ∀ d, d ≠ r → ℓ (p d) = ℓ d - 1 := fun d _ => List.length_dropLast
  -- 由引理 13.2，这是以空列表为根的有根树，第 `n` 层由 `G_n` 的全部 `k` 着色组成。
  obtain ⟨hT, hlev, hchild⟩ := parentGraph_isTree (r := r) (p := p) ℓ hℓ hp
  let T := parentGraph r p
  -- 每个顶点的邻点的长度至多大 `1`；长度有界的颜色列表只有有限多个，所以树有限分支。
  have hfb : FinitelyBranching T := by
    intro d
    have hfin : {t : Y | t.1.length ≤ d.1.length + 1}.Finite :=
      (List.finite_length_le (Fin k) (d.1.length + 1)).preimage Subtype.val_injective.injOn
    refine hfin.subset fun t ht => ?_
    rcases (parentGraph_adj.1 ht).2 with ⟨-, rfl⟩ | ⟨-, hpt⟩
    · show (d.1.dropLast).length ≤ d.1.length + 1
      rw [List.length_dropLast]
      omega
    · show t.1.length ≤ d.1.length + 1
      have : (p t).1.length = d.1.length := by rw [hpt]
      change t.1.dropLast.length = d.1.length at this
      rw [List.length_dropLast] at this
      omega
  -- 由假设，每层非空：`G_n` 是有限子图，它的着色给出长度为 `n` 的列表。
  have hlevel_ne : ∀ n, ∃ d : Y, ℓ d = n := by
    intro n
    let S : Set X := x '' Set.Iio n
    obtain ⟨c, hc⟩ := exists_coloring_on hk S (h _ ((Set.finite_Iio n).image x))
    refine ⟨⟨List.ofFn fun j : Fin n => c (x j), fun i j hi hj hadj => ?_⟩, by simp [ℓ]⟩
    simp only [List.getElem_ofFn]
    simp only [List.length_ofFn] at hi hj
    exact hc _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hadj
  have hYinf : Infinite Y := Infinite.of_surjective ℓ hlevel_ne
  -- 列表的编码是从 `Y` 到 `ℕ` 的单射，沿它得到 `Y` 上的良序。
  have hwo : ∃ wo : Y → Y → Prop, IsWellOrder Y wo := by
    let enc : Y → ℕ := fun d => Encodable.encode d.1
    have henc : Function.Injective enc := Encodable.encode_injective.comp Subtype.val_injective
    exact ⟨InvImage (· < ·) enc, (RelEmbedding.preimage ⟨enc, henc⟩ (· < ·)).isWellOrder⟩
  -- 由定理 13.1，树有一条枝 `n ↦ dₙ`。
  obtain ⟨f, hf⟩ := konig_of_wellOrder (r := r) hT hYinf hfb hwo
  have hlen : ∀ n, (f n).1.length = n := fun n => by
    have := hf.level_eq hT n
    rwa [hlev] at this
  -- `dₙ₊₁` 延拓 `dₙ`。
  have hpre1 : ∀ n, (f n).1 <+: (f (n + 1)).1 := by
    intro n
    have := ((hchild _ _).1 (hf.2 n)).2
    rw [← this]
    exact List.dropLast_prefix _
  have hpre : ∀ n m, n ≤ m → (f n).1 <+: (f m).1 := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ m _ ih => exact ih.trans (hpre1 m)
  -- `c = ⋃ dₙ`：顶点 `v = x i` 的颜色是 `dᵢ₊₁` 的第 `i` 项。
  have hval : ∀ i m (hm : i < m), (f m).1[i]'(by rw [hlen]; exact hm) =
      (f (i + 1)).1[i]'(by rw [hlen]; omega) := by
    intro i m hm
    exact ((hpre (i + 1) m hm).getElem _).symm
  refine ⟨Coloring.mk (fun v => (f (e v + 1)).1[e v]'(by rw [hlen]; omega)) ?_⟩
  intro v w hvw
  -- 取 `m > i, j`，两个颜色都是 `dₘ` 的值，而 `dₘ` 是 `G_m` 的着色。
  let m := max (e v) (e w) + 1
  rw [← hval (e v) m (by omega), ← hval (e w) m (by omega)]
  refine (f m).2 _ _ _ _ ?_
  simpa [x] using hvw

/-! ## 定理 13.7 -/

/-- 定理 13.7、13.10 的证明：有限的拓扑空间是紧的，由开覆盖直接证明。 -/
theorem compactSpace_of_finite (Y : Type*) [TopologicalSpace Y] [Finite Y] : CompactSpace Y := by
  classical
  have := Fintype.ofFinite Y
  refine ⟨isCompact_of_finite_subcover fun {ι} U _ hcover => ?_⟩
  -- 有限多个点，每个点取一个包含它的开集。
  choose i hi using fun y : Y => Set.mem_iUnion.1 (hcover (Set.mem_univ y))
  exact ⟨Finset.univ.image i, fun y _ =>
    Set.mem_iUnion₂.2 ⟨i y, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi y⟩⟩

/-- 定理 13.7（de Bruijn–Erdős 定理）：设超滤子引理成立，`k` 是正整数，`G` 是图。如果 `G` 的
每个有限子图都可以 `k` 着色，那么 `G` 可以 `k` 着色。 -/
theorem deBruijnErdos_of_ultrafilterLemma (hUL : UltrafilterLemma.{u}) {k : ℕ} (hk : 0 < k)
    {X : Type u} (G : SimpleGraph X)
    (h : ∀ H : G.Subgraph, H.verts.Finite → H.coe.Colorable k) : G.Colorable k := by
  classical
  -- 超滤子引理只用在这一步：由定理 9.1，`{0, …, k - 1}^X` 是紧的。
  have hcpt : CompactSpace (X → Fin k) :=
    Ch09.compactSpace_pi_of_ultrafilterLemma hUL X (fun _ => Fin k)
      (fun _ => compactSpace_of_finite _) (fun _ => inferInstance)
  -- 对每条边 `{a, b}`（两种顺序都算），`C (a, b)` 是两端颜色不同的点组成的闭集。
  let E : Type u := {q : X × X // G.Adj q.1 q.2}
  let C : E → Set (X → Fin k) := fun q => {g | g q.1.1 ≠ g q.1.2}
  have hCclosed : ∀ q, IsClosed (C q) := by
    intro q
    have hφ : Continuous fun g : X → Fin k => (g q.1.1, g q.1.2) :=
      (continuous_apply _).prodMk (continuous_apply _)
    exact (isClosed_discrete {t : Fin k × Fin k | t.1 ≠ t.2}).preimage hφ
  -- 有限多条边只涉及有限集 `W`；`G` 在 `W` 上的子图有 `k` 着色 `d`，其余顶点取颜色 `0`。
  have hfip : ∀ s : Finset E, (⋂ q ∈ s, C q).Nonempty := by
    intro s
    let W : Finset X := s.biUnion fun q => {q.1.1, q.1.2}
    obtain ⟨d, hd⟩ := exists_coloring_on (G := G) hk (↑W) (h _ W.finite_toSet)
    refine ⟨d, Set.mem_iInter₂.2 fun q hq => ?_⟩
    have h1 : q.1.1 ∈ (↑W : Set X) := Finset.mem_biUnion.2 ⟨q, hq, by simp⟩
    have h2 : q.1.2 ∈ (↑W : Set X) := Finset.mem_biUnion.2 ⟨q, hq, by simp⟩
    exact hd _ h1 _ h2 q.2
  -- 由紧性，全部 `C (a, b)` 有公共点 `c`，它是 `G` 的 `k` 着色。
  obtain ⟨c, hc⟩ := CompactSpace.iInter_nonempty hCclosed hfip
  exact ⟨Coloring.mk c fun {a b} hab => Set.mem_iInter.1 hc ⟨(a, b), hab⟩⟩

/-- 定理 13.7：设超滤子引理成立，则对每个正整数 `k`，`k` 色的 de Bruijn–Erdős 定理成立。 -/
theorem deBruijnErdos_of_ultrafilterLemma' (hUL : UltrafilterLemma.{u}) {k : ℕ} (hk : 0 < k) :
    DeBruijnErdos.{u} k :=
  fun _ G h => deBruijnErdos_of_ultrafilterLemma hUL hk G h

/-! ## 定理 13.8 -/

/-- 定理 13.8（Läuchli 定理）的陈述：设 `k ≥ 3`，如果 `k` 色的 de Bruijn–Erdős 定理对每个图
成立，那么超滤子引理成立。 -/
def LauchliTheorem : Prop :=
  ∀ k : ℕ, 3 ≤ k → DeBruijnErdos.{u} k → UltrafilterLemma.{u}

end AC.Ch13
