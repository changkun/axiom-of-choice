import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.List.Infix

/-!
# 第 28 章 树、Kőnig 引理与弱 Kőnig 引理

自然数的有限序列写成列表 `List ℕ`，`ℕ^{<ℕ}` 的子集写成 `Set (List ℕ)`。`σ <+: τ` 说 `σ` 是 `τ` 的
前段，`σ ++ [c]` 是 `σ⌢⟨c⟩`。函数 `g : ℕ → ℕ` 在前 `n` 个数上的限制 `g↾n` 写成 `pre g n`。

* 28.2 节：`IsTree`、`IsBranch`、`IsBinary`、`FinitelyBranching`。
* 定理 28.3 由 1 推出 2 的构造：`konig`，有限分支的无穷树有枝，照正文用有无穷多个延长的顶点。
* 定义 28.3：`weakKonig`，弱 Kőnig 引理作为普通数学的命题，是 `konig` 的特殊情形。
* 定理 28.3 由 2 推出 1 的构造：`rangeTree`、`rangeTree_spec`。

这些是正文中的构造和论证在普通数学中的内容。定理 28.3 说的是基础系统 `RCA₀` 中的等价，
这里没有写出这个系统。

非空的 `T` 以空序列为根、以去掉最后一项为父顶点，就是第 13 章的有根树，`T` 的枝 `g` 对应顶点序列
`n ↦ pre g n`。本章的 `IsBranch`、`FinitelyBranching` 是对有限序列组成的树写的，与第 13 章对图写的
`AC.Ch13.IsBranch`、`AC.Ch13.FinitelyBranching` 同名而不同：那里的枝是从根出发、每项是前一项的子顶点的顶点序列，有限分枝说的是邻点有限。
-/

namespace AC.Ch28

/-! ### 有限序列与树 -/

/-- 28.2 节：`g↾ℓ`，即序列 `g` 的前 `ℓ` 项 `g(0), …, g(ℓ-1)`。第 28.6 节也用它表示算法读了 `ℓ` 项时
看到的输入。 -/
def pre {α : Type} (p : ℕ → α) (ℓ : ℕ) : List α := (List.range ℓ).map p

/-- 28.2 节：`g↾ℓ` 的长度是 `ℓ`。 -/
@[simp] theorem length_pre {α : Type} (p : ℕ → α) (ℓ : ℕ) : (pre p ℓ).length = ℓ := by
  simp [pre]

/-- 28.2 节：`g↾ℓ` 的第 `i` 项是 `g(i)`。 -/
@[simp] theorem getElem_pre {α : Type} (p : ℕ → α) (ℓ i : ℕ) (h : i < (pre p ℓ).length) :
    (pre p ℓ)[i] = p i := by
  simp [pre]

/-- 28.2 节：`g↾(ℓ+1) = (g↾ℓ)⌢⟨g(ℓ)⟩`。 -/
theorem pre_succ {α : Type} (p : ℕ → α) (ℓ : ℕ) : pre p (ℓ + 1) = pre p ℓ ++ [p ℓ] := by
  simp [pre, List.range_succ]

/-- 第 28.6 节：`ℓ > 0` 时 `p↾ℓ` 的第一项是 `p(0)`。 -/
theorem headI_pre {α : Type} [Inhabited α] (p : ℕ → α) {ℓ : ℕ} (h : 0 < ℓ) :
    (pre p ℓ).headI = p 0 := by
  obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_lt h
  simp [pre, List.range_succ_eq_map]

/-- 第 28.6 节：两个序列的前 `m` 项相同，则对 `j ≤ m`，它们的前 `j` 项相同。 -/
theorem pre_eq_of_agree {α : Type} {p p' : ℕ → α} {m j : ℕ} (h : ∀ i < m, p i = p' i)
    (hj : j ≤ m) : pre p j = pre p' j := by
  unfold pre
  refine List.map_congr_left fun i hi => h i ?_
  have := List.mem_range.1 hi
  omega

/-- 定理 28.6 的证明用到：设 `n < ℓ`，`p↾ℓ` 中第一个满足 `P` 的位置不超过 `n`，当且仅当
有 `j ≤ n` 使 `p(j)` 满足 `P`。 -/
theorem findIdx_pre_le {α : Type} (p : ℕ → α) (P : α → Bool) {n ℓ : ℕ} (hn : n < ℓ) :
    (pre p ℓ).findIdx P ≤ n ↔ ∃ j ≤ n, P (p j) = true := by
  constructor
  · intro h
    have hlt : (pre p ℓ).findIdx P < (pre p ℓ).length := by simp only [length_pre]; omega
    refine ⟨_, h, ?_⟩
    simpa using List.findIdx_getElem (w := hlt)
  · rintro ⟨j, hj, hP⟩
    by_contra hc
    have := List.not_of_lt_findIdx (lt_of_le_of_lt hj (not_le.1 hc))
    simp [hP] at this

/-- 28.2 节：`T ⊆ ℕ^{<ℕ}` 对取前段封闭时称为树。 -/
def IsTree (T : Set (List ℕ)) : Prop := ∀ σ τ, σ <+: τ → τ ∈ T → σ ∈ T

/-- 28.2 节：`g : ℕ → ℕ` 是 `T` 的枝：对每个 `n` 都有 `g↾n ∈ T`。 -/
def IsBranch (T : Set (List ℕ)) (g : ℕ → ℕ) : Prop := ∀ n, pre g n ∈ T

/-- 28.2 节：二叉树，即 `T ⊆ {0,1}^{<ℕ}`：`T` 中序列的每一项都是 `0` 或 `1`。 -/
def IsBinary (T : Set (List ℕ)) : Prop := ∀ σ ∈ T, ∀ c ∈ σ, c ≤ 1

/-- 定理 28.3：有限分支，即 `T` 的每个顶点 `σ` 只有有限多个子顶点 `σ⌢⟨c⟩`。 -/
def FinitelyBranching (T : Set (List ℕ)) : Prop := ∀ σ ∈ T, {c | σ ++ [c] ∈ T}.Finite

/-! ### 定理 28.3 由 1 推出 2：Kőnig 引理 -/

/-- 定理 28.3 的证明：`σ` 在 `T` 中的延长组成的集合。 -/
def extensions (T : Set (List ℕ)) (σ : List ℕ) : Set (List ℕ) := {τ | τ ∈ T ∧ σ <+: τ}

/-- 定理 28.3 的证明：`σ` 的延长或者是 `σ` 本身，或者是某个子顶点 `σ⌢⟨c⟩ ∈ T` 的延长。 -/
theorem extensions_subset {T : Set (List ℕ)} (hT : IsTree T) (σ : List ℕ) :
    extensions T σ ⊆ {σ} ∪ ⋃ c ∈ {c | σ ++ [c] ∈ T}, extensions T (σ ++ [c]) := by
  rintro τ ⟨hτ, ρ, rfl⟩
  cases ρ with
  | nil => exact Or.inl (by simp)
  | cons c ρ =>
    have hpre : σ ++ [c] <+: σ ++ c :: ρ := ⟨ρ, by simp⟩
    refine Or.inr (Set.mem_biUnion (hT _ _ hpre hτ) ⟨hτ, hpre⟩)

/-- 定理 28.3 的证明中的抽屉原理：`σ` 有无穷多个延长，而它只有有限多个子顶点，那么至少有一个
子顶点也有无穷多个延长。 -/
theorem exists_child_infinite {T : Set (List ℕ)} (hT : IsTree T) (hfin : FinitelyBranching T)
    {σ : List ℕ} (hσ : (extensions T σ).Infinite) : ∃ c, (extensions T (σ ++ [c])).Infinite := by
  by_contra h
  simp only [not_exists, Set.not_infinite] at h
  have hmem : σ ∈ T := by
    obtain ⟨τ, hτ, hpre⟩ := hσ.nonempty
    exact hT _ _ hpre hτ
  exact hσ (((Set.finite_singleton σ).union ((hfin σ hmem).biUnion fun c _ => h c)).subset
    (extensions_subset hT σ))

/-- 定理 28.3 由 1 推出 2 的构造（Kőnig 引理）：每棵有无穷多个元素的、有限分支的树 `T ⊆ ℕ^{<ℕ}`
都有枝。照正文：有无穷多个延长的顶点组成 `T*`，空序列属于 `T*`，`T*` 中每个顶点都有子顶点属于 `T*`；
令 `g(k)` 为使 `(g↾k)⌢⟨c⟩ ∈ T*` 的最小的 `c`。"有无穷多个延长"不可判定，Lean 用 `classical` 和
`Nat.find` 写出取最小的 `c` 这一步，它经过 `Classical.choice`；正文中这一步由规则确定。 -/
theorem konig {T : Set (List ℕ)} (hT : IsTree T) (hinf : T.Infinite)
    (hfin : FinitelyBranching T) : ∃ g : ℕ → ℕ, IsBranch T g := by
  classical
  -- `next σ` 是使 `σ⌢⟨c⟩ ∈ T*` 的最小的 `c`。
  let next : List ℕ → ℕ := fun σ =>
    if h : ∃ c, (extensions T (σ ++ [c])).Infinite then Nat.find h else 0
  -- `σs k` 是 `g↾k`。
  let σs : ℕ → List ℕ := fun k => Nat.rec [] (fun _ σ => σ ++ [next σ]) k
  let g : ℕ → ℕ := fun k => next (σs k)
  have hσs : ∀ k, σs k = pre g k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show σs k ++ [next (σs k)] = pre g (k + 1)
      rw [pre_succ, ← ih]
  have hstar : ∀ k, (extensions T (σs k)).Infinite := by
    intro k
    induction k with
    | zero =>
      have : extensions T [] = T := Set.ext fun τ => ⟨fun h => h.1, fun h => ⟨h, List.nil_prefix⟩⟩
      show (extensions T []).Infinite
      rw [this]
      exact hinf
    | succ k ih =>
      have h : ∃ c, (extensions T (σs k ++ [c])).Infinite := exists_child_infinite hT hfin ih
      show (extensions T (σs k ++ [next (σs k)])).Infinite
      simp only [next, dite_eq_left h]
      exact Nat.find_spec h
  refine ⟨g, fun n => ?_⟩
  obtain ⟨τ, hτ, hpre⟩ := (hstar n).nonempty
  rw [← hσs]
  exact hT _ _ hpre hτ

/-- 定义 28.3 的弱 Kőnig 引理作为普通数学的命题成立（正文说它在 ZF 中成立，Lean 不检查这一点）：
每棵有无穷多个元素的二叉树都有枝。二叉树的每个顶点至多有两个子顶点，所以这是 `konig` 的特殊情形。
它说的是这个命题本身，即它在标准结构中成立，不是系统 `WKL₀` 的公理。 -/
theorem weakKonig {T : Set (List ℕ)} (hT : IsTree T) (hbin : IsBinary T) (hinf : T.Infinite) :
    ∃ g : ℕ → ℕ, IsBranch T g := by
  refine konig hT hinf fun σ _ => (Set.finite_le_nat 1).subset fun c hc => ?_
  exact hbin _ hc c (by simp)

/-! ### 定理 28.3 由 2 推出 1：由单射作出的树 -/

/-- 定理 28.3 的证明中的树（图 28.2）：有限序列 `σ`，对每个小于 `σ` 的长度 `ℓ` 的 `i`，`σ(i) = 0` 时
没有 `m < ℓ` 使 `f(m) = i`；`σ(i) = m + 1` 时 `f(m) = i`。 -/
def rangeTree (f : ℕ → ℕ) : Set (List ℕ) :=
  {σ | ∀ i (hi : i < σ.length), (σ[i] = 0 → ∀ m < σ.length, f m ≠ i) ∧
    (∀ m, σ[i] = m + 1 → f m = i)}

/-- 定理 28.3 的证明：`rangeTree f` 对取前段封闭，是一棵树。 -/
theorem rangeTree_isTree (f : ℕ → ℕ) : IsTree (rangeTree f) := by
  intro σ τ hpre hτ i hi
  have heq : σ[i] = τ[i]'(lt_of_lt_of_le hi hpre.length_le) := hpre.getElem hi
  obtain ⟨h0, h1⟩ := hτ i (lt_of_lt_of_le hi hpre.length_le)
  refine ⟨fun hσ m hm => h0 (heq ▸ hσ) m (lt_of_lt_of_le hm hpre.length_le), fun m hm => ?_⟩
  exact h1 m (heq ▸ hm)

/-- 定理 28.3 的证明：`f` 是单射时 `rangeTree f` 有限分支。长度为 `ℓ` 的 `σ` 的子顶点 `σ⌢⟨c⟩` 只能是
`c = 0` 或 `c = m + 1`，其中 `f(m) = ℓ`，这样的 `m` 至多一个。 -/
theorem rangeTree_finitelyBranching {f : ℕ → ℕ} (hf : Function.Injective f) :
    FinitelyBranching (rangeTree f) := by
  intro σ _
  have hsub : {m | f m = σ.length}.Subsingleton := fun a ha b hb => hf (ha.trans hb.symm)
  refine ((Set.finite_singleton 0).union (hsub.finite.image (· + 1))).subset fun c hc => ?_
  obtain ⟨-, h1⟩ := hc σ.length (by simp)
  rcases Nat.eq_zero_or_pos c with rfl | hpos
  · exact Or.inl rfl
  · refine Or.inr ⟨c - 1, h1 (c - 1) ?_, by simp; omega⟩
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
    omega

/-- 定理 28.3 的证明：`rangeTree f` 有无穷多个元素。对每个 `ℓ`，令 `σ_ℓ(i) = m + 1`，如果 `m < ℓ`
并且 `f(m) = i`，否则 `σ_ℓ(i) = 0`（`i < ℓ`）；`σ_ℓ` 属于这棵树。 -/
theorem rangeTree_infinite (f : ℕ → ℕ) : (rangeTree f).Infinite := by
  classical
  let σ : ℕ → List ℕ := fun ℓ =>
    pre (fun i => if h : ∃ m < ℓ, f m = i then Nat.find h + 1 else 0) ℓ
  refine Set.infinite_of_injective_forall_mem (f := σ) (fun a b h => ?_) fun ℓ => ?_
  · simpa [σ] using congrArg List.length h
  · intro i hi
    simp only [σ, length_pre] at hi
    simp only [σ, getElem_pre, length_pre]
    by_cases h : ∃ m < ℓ, f m = i
    · simp only [dite_eq_left h, Nat.add_one_ne_zero, false_imp_iff, true_and]
      intro m hm
      have hm' : Nat.find h = m := by omega
      exact hm' ▸ (Nat.find_spec h).2
    · simp only [dite_eq_right h, Nat.zero_ne_add_one, false_imp_iff, true_imp_iff]
      push Not at h
      exact ⟨h, fun _ => trivial⟩

/-- 定理 28.3 的证明：`rangeTree f` 的每条枝 `g` 记下了 `f` 的值域：`g(i) = m + 1` 时 `f(m) = i`，
`g(i) = 0` 时 `i` 不在值域中。 -/
theorem rangeTree_branch {f : ℕ → ℕ} {g : ℕ → ℕ} (hg : IsBranch (rangeTree f) g) :
    (∀ i m, g i = m + 1 → f m = i) ∧ Set.range f = {i | g i ≠ 0} := by
  have hval : ∀ i m, g i = m + 1 → f m = i := fun i m hm =>
    ((hg (i + 1)) i (by simp)).2 m (by simpa using hm)
  refine ⟨hval, Set.ext fun i => ⟨?_, fun hi => ?_⟩⟩
  · rintro ⟨m, rfl⟩ h0
    exact ((hg (f m + m + 1)) (f m) (by simp; omega)).1 (by simpa using h0) m (by simp; omega) rfl
  · exact ⟨g i - 1, hval i _ (by simp only [Set.mem_ofPred_eq] at hi; omega)⟩

/-- 定理 28.3 由 2 推出 1 的构造：设 `f` 是单射。`rangeTree f` 是有无穷多个元素的、有限分支的树，
它的每条枝 `g` 都满足：`f` 的值域等于 `{i : g(i) ≠ 0}`。 -/
theorem rangeTree_spec {f : ℕ → ℕ} (hf : Function.Injective f) :
    IsTree (rangeTree f) ∧ FinitelyBranching (rangeTree f) ∧ (rangeTree f).Infinite ∧
      ∀ g, IsBranch (rangeTree f) g → Set.range f = {i | g i ≠ 0} :=
  ⟨rangeTree_isTree f, rangeTree_finitelyBranching hf, rangeTree_infinite f,
    fun _ hg => (rangeTree_branch hg).2⟩

end AC.Ch28
