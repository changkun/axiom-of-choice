import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Set.Card
import AC.Defs
import AC.Ch09.Compact
import AC.Ch13.Coloring

/-!
# Hall 婚姻定理（13.5 节：定义 13.8，定理 13.9、13.10）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 定义 13.8：一族集合写成 `A : I → Set α`；Hall 条件中的 `|J| ≤ |⋃_{i ∈ J} A i|` 按
  定义 0.5.1 写成有单射，集合可以是无穷集，例 13.9 也在这个定义之内。匹配 `IsMatching` 照正文
  写成两两没有公共顶点的边组成的集合。
* 定理 13.9：引用 Mathlib 的 `Finset.all_card_le_biUnion_card_iff_existsInjective'`。
* 定理 13.10：正文的证明思路用紧致性定理（定理 0.1.5），由超滤子引理推出紧致性定理是
  定理 7.11，在 Lean 中只有陈述。这里的证明以超滤子引理为假设，换成同一类紧致性论证：
  每个 `A i` 添上一个点 `none`（正文中"其余的 `a_i` 解释为同一个元素"），由定理 9.1，乘积
  `∏ i, (A i ∪ {none})` 是紧的；"`f i ≠ none`"和"`f i ≠ f j`"给出闭集；有限多个条件只涉及
  有限多个 `i`，由定理 13.9 得到它们的公共点。
-/

namespace AC.Ch13

universe u v

/-- 定义 13.8（Hall 条件）：对 `I` 的每个有限子集 `J`，`|J| ≤ |⋃_{i ∈ J} A i|`，即
（定义 0.5.1）有从 `J` 到 `⋃_{i ∈ J} A i` 的单射。 -/
def HallCondition {I : Type u} {α : Type v} (A : I → Set α) : Prop :=
  ∀ J : Finset I, Nonempty (J ↪ ⋃ i ∈ J, A i)

/-- 定义 13.8（匹配）：图 `G` 的边组成的集合 `M`，其中两条不同的边没有公共顶点。 -/
def IsMatching {V : Type u} (G : SimpleGraph V) (M : Set (Sym2 V)) : Prop :=
  M ⊆ G.edgeSet ∧ ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → ∀ x ∈ e, x ∉ e'

/-- 定义 13.8 之后：把 `I` 的元素和 `α` 的元素都当作顶点（写成不交并 `I ⊕ α`），`x ∈ A i` 时
让 `i` 与 `x` 相邻。 -/
def hallGraph {I : Type u} {α : Type v} (A : I → Set α) : SimpleGraph (I ⊕ α) :=
  SimpleGraph.fromRel fun a b => ∃ i x, a = Sum.inl i ∧ b = Sum.inr x ∧ x ∈ A i

/-- 定义 13.8 之后：单射的选择函数 `f` 给出一个匹配 `{{i, f i} | i ∈ I}`，它与每个 `i` 都有
公共顶点。 -/
theorem isMatching_of_injective {I : Type u} {α : Type v} (A : I → Set α) (f : I → α)
    (hf : Function.Injective f) (hfA : ∀ i, f i ∈ A i) :
    IsMatching (hallGraph A) (Set.range fun i => s(Sum.inl i, Sum.inr (f i))) ∧
      ∀ i, ∃ e ∈ Set.range (fun i => s(Sum.inl i, Sum.inr (f i))), Sum.inl i ∈ e := by
  refine ⟨⟨?_, ?_⟩, fun i => ⟨_, ⟨i, rfl⟩, Sym2.mem_mk_left _ _⟩⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨Sum.inl_ne_inr, Or.inl ⟨i, f i, rfl, rfl, hfA i⟩⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij x hx hx'
    have hij' : i ≠ j := fun h => hij (by rw [h])
    rw [Sym2.mem_iff] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    · exact hij' (Sum.inl_injective h)
    · exact Sum.inl_ne_inr h
    · exact Sum.inl_ne_inr h.symm
    · exact hij' (hf (Sum.inr_injective h))

/-- 定理 13.9（Hall 婚姻定理，有限族）：设 `I` 是有限集，`(A i)` 是一族有限集，满足 Hall 条件。
则它有单射的选择函数。引用 Mathlib 的 `Finset.all_card_le_biUnion_card_iff_existsInjective'`。 -/
theorem hall_finite {I : Type u} {α : Type v} [Finite I] (A : I → Set α)
    (hA : ∀ i, (A i).Finite) (hH : HallCondition A) :
    ∃ f : I → α, Function.Injective f ∧ ∀ i, f i ∈ A i := by
  classical
  let t : I → Finset α := fun i => (hA i).toFinset
  have ht : ∀ J : Finset I, J.card ≤ (J.biUnion t).card := by
    intro J
    obtain ⟨φ⟩ := hH J
    have hmem : ∀ x, x ∈ (⋃ i ∈ J, A i) → x ∈ J.biUnion t := fun x hx => by
      simpa [t] using hx
    let ψ : J → J.biUnion t := fun j => ⟨(φ j).1, hmem _ (φ j).2⟩
    have hψ : Function.Injective ψ := fun j j' h =>
      φ.injective (Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
    have := Fintype.card_le_of_injective ψ hψ
    simpa using this
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).1 ht
  exact ⟨f, hf, fun i => (hA i).mem_toFinset.1 (hft i)⟩

/-- 定理 13.10（Hall 婚姻定理，有限集组成的族）：设超滤子引理成立，`I` 是任意集合，`(A i)` 是
一族有限集，满足 Hall 条件。则它有单射的选择函数。 -/
theorem hall_of_ultrafilterLemma (hUL : UltrafilterLemma.{max u v}) {I : Type u} {α : Type v}
    (A : I → Set α) (hA : ∀ i, (A i).Finite) (hH : HallCondition A) :
    ∃ f : I → α, Function.Injective f ∧ ∀ i, f i ∈ A i := by
  classical
  -- 每个 `A i` 添上一个点 `none`，带离散拓扑。
  let Y : I → Type v := fun i => Option (A i)
  let _ : ∀ i, TopologicalSpace (Y i) := fun _ => ⊥
  have hdisc : ∀ i, DiscreteTopology (Y i) := fun _ => ⟨rfl⟩
  have hfinY : ∀ i, Finite (Y i) := fun i => by
    have := (hA i).to_subtype
    exact inferInstanceAs (Finite (Option (A i)))
  -- 超滤子引理只用在这一步：由定理 9.1，`∏ i, Y i` 是紧的。
  have hcpt : CompactSpace (∀ i, Y i) :=
    Ch09.compactSpace_pi_of_ultrafilterLemma hUL I Y
      (fun i => @compactSpace_of_finite _ _ (hfinY i)) (fun _ => inferInstance)
  -- 闭集：`C (inl i)` 说 `f i ≠ none`，`C (inr (i, j))` 说 `i ≠ j` 时 `f i ≠ f j`。
  let C : I ⊕ (I × I) → Set (∀ i, Y i) := fun q => match q with
    | Sum.inl i => {g | g i ≠ none}
    | Sum.inr (i, j) => {g | i ≠ j → ∀ a b, g i = some a → g j = some b → a.1 ≠ b.1}
  have hCclosed : ∀ q, IsClosed (C q) := by
    rintro (i | ⟨i, j⟩)
    · exact (isClosed_discrete {y : Y i | y ≠ none}).preimage (continuous_apply i)
    · have hφ : Continuous fun g : (∀ i, Y i) => (g i, g j) :=
        (continuous_apply i).prodMk (continuous_apply j)
      exact (isClosed_discrete {t : Y i × Y j | i ≠ j → ∀ a b, t.1 = some a → t.2 = some b →
        a.1 ≠ b.1}).preimage hφ
  -- 有限多个条件只涉及有限集 `J`；由定理 13.9，`(A i)_{i ∈ J}` 有单射的选择函数 `f'`，
  -- 其余的 `i` 取 `none`。
  have hfip : ∀ s : Finset (I ⊕ (I × I)), (⋂ q ∈ s, C q).Nonempty := by
    intro s
    let J : Finset I := s.biUnion fun q => match q with
      | Sum.inl i => {i}
      | Sum.inr (i, j) => {i, j}
    let A' : J → Set α := fun i => A i.1
    have hH' : HallCondition A' := by
      intro J'
      obtain ⟨φ⟩ := hH (J'.map (Function.Embedding.subtype _))
      have hmem : ∀ x, x ∈ (⋃ i ∈ J'.map (Function.Embedding.subtype _), A i) →
          x ∈ ⋃ i ∈ J', A' i := fun x hx => by
        simpa [A'] using hx
      let ι : J' → J'.map (Function.Embedding.subtype _) := fun j =>
        ⟨j.1.1, Finset.mem_map_of_mem _ j.2⟩
      have hι : Function.Injective ι := fun j j' h =>
        Subtype.ext (Subtype.ext (by have h' := congrArg Subtype.val h; exact h'))
      exact ⟨⟨fun j => ⟨(φ (ι j)).1, hmem _ (φ (ι j)).2⟩, fun j j' h =>
        hι (φ.injective (Subtype.ext (by
          have h' := congrArg Subtype.val h; exact h')))⟩⟩
    obtain ⟨f', hf', hf'A⟩ := hall_finite A' (fun i => hA i.1) hH'
    let g : ∀ i, Y i := fun i => if hi : i ∈ J then some ⟨f' ⟨i, hi⟩, hf'A ⟨i, hi⟩⟩ else none
    refine ⟨g, Set.mem_iInter₂.2 fun q hq => ?_⟩
    rcases q with i | ⟨i, j⟩
    · have hi : i ∈ J := Finset.mem_biUnion.2 ⟨Sum.inl i, hq, Finset.mem_singleton_self i⟩
      show g i ≠ none
      simp [g, hi]
    · have hi : i ∈ J := Finset.mem_biUnion.2 ⟨Sum.inr (i, j), hq, by simp⟩
      have hj : j ∈ J := Finset.mem_biUnion.2 ⟨Sum.inr (i, j), hq, by simp⟩
      intro hij a b ha hb
      simp only [g, hi, hj, dite_true] at ha hb
      rw [← Option.some_injective _ ha, ← Option.some_injective _ hb]
      intro heq
      exact hij (congrArg Subtype.val (hf' heq))
  -- 由紧性，全部闭集有公共点 `g`；`f i` 是 `g i` 所取的 `A i` 的元素。
  obtain ⟨g, hg⟩ := CompactSpace.iInter_nonempty hCclosed hfip
  have hsome : ∀ i, (g i).isSome := fun i =>
    Option.isSome_iff_ne_none.2 (Set.mem_iInter.1 hg (Sum.inl i))
  refine ⟨fun i => ((g i).get (hsome i)).1, fun i j hij => ?_, fun i => ((g i).get (hsome i)).2⟩
  by_contra hne
  exact Set.mem_iInter.1 hg (Sum.inr (i, j)) hne _ _ (Option.some_get _).symm
    (Option.some_get _).symm hij

end AC.Ch13
