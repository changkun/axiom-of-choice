import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Rat.Denumerable
import AC.Sec06.Topology
import AC.Ch13.Coloring

/-!
# 描述组合学：无理数旋转图（定义 25.5，例 25.4，命题 25.4，定理 25.9）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 定义 25.5：Borel 图 `IsBorelGraph`，Borel 着色 `IsBorelColoring`。Borel 集是 `MeasurableSet[borel X]`，
  `X × X` 带乘积拓扑。图是 Mathlib 的 `SimpleGraph`，`k` 着色是 `G.Coloring (Fin k)`，颜色
  `{1, …, k}` 写成 `Fin k`，与第 13 章相同。
* 圆周：正文把 `[0,1)` 看成周长为 `1` 的圆周，用度量 `d(x,y) = min(|x-y|, 1-|x-y|)`。这里用 Mathlib 的
  `AddCircle (1 : ℝ)`，即 `ℝ / ℤ`：`AddCircle.equivIco` 给出它与 `[0,1)` 之间的双射，它的距离是商范数，
  就是较短的弧长 `d`；`x ⊕ t` 是加法 `x + t`，实数 `t` 经由 `ℝ → ℝ/ℤ` 看作圆周上的点。
* 例 25.4：`rotationGraph α` 是 Mathlib 的 `SimpleGraph.fromRel`，`x`、`y` 相邻当且仅当 `x ≠ y`，并且
  `y = x + α` 或 `x = y + α`；`α` 是无理数时 `x ≠ y` 自动成立。`isBorelGraph_rotationGraph` 说它是 Borel 图。
* 命题 25.4：以超滤子引理为假设，按正文的证明，用第 13 章的 `AC.Ch13.deBruijnErdos_of_ultrafilterLemma`。
  有限子图中每个点所在的分支的代表元由 `Classical.epsilon` 取出，它只依赖于分支；正文在这里作有限多次
  存在量词消去。
* 定理 25.9 第 1 条：按正文的证明。贫集和 Baire 性质是第 0.6 节的 `AC.Sec06.IsMeagerSet` 和
  `AC.Sec06.HasBaireProperty`；`2kα` 在圆周上稠密，正文用抽屉原理证明，这里引用 Mathlib 的
  `AddCircle.denseRange_zsmul_coe_iff`；
  Baire 纲定理是第 0.6 节的 `AC.Sec06.baire_of_separable`。正文取 `V` 中的一段开弧 `J`，这里直接用 `V`
  本身。贫集 `B` 由一列明确给出的无处稠密集合 `F_n ⊕ 2kα` 覆盖，`(k, n)` 经由 `Denumerable.ofNat (ℤ × ℕ)` 排成一列，
  不用可数选择。正文说"两者的地位对称，设 `A` 不是贫集"，这里把这一步写成对 `A`、`B` 都适用的引理
  `isMeagerSet_of_invariant`，分两种情形引用。
* 定理 25.9 第 2 条：按正文的证明。有理数对 `(q, r)` 由双射 `Denumerable.eqv (ℚ × ℚ)` 排成一列，满足
  `0 ≤ q < 1`、`0 < r < δ/2` 的给出开弧 `J_n`，其余给出空集；`c₀(x)` 是 `Nat.find`，`c` 对 `c₀` 作良基递归
  （`WellFounded.fix`），颜色 `{1,2,3}` 写成 `Fin 3`，`leastFreeColor` 取最小的可用颜色。
-/

namespace AC.Ch25

open Set SimpleGraph MeasureTheory Topology
open AC.Sec06 (IsMeagerSet HasBaireProperty isMeagerSet_of_subset)

universe u

/-! ## 定义 25.5 -/

/-- 定义 25.5：`G` 是 Borel 图，即 `{(x, y) | x 与 y 相邻}` 是 `X × X` 的 Borel 集。 -/
def IsBorelGraph {X : Type u} [TopologicalSpace X] (G : SimpleGraph X) : Prop :=
  MeasurableSet[borel (X × X)] {p : X × X | G.Adj p.1 p.2}

/-- 定义 25.5：`k` 着色 `c` 是 Borel 着色，即每个 `c⁻¹[{i}]` 都是 Borel 集。 -/
def IsBorelColoring {X : Type u} [TopologicalSpace X] {G : SimpleGraph X} {k : ℕ}
    (c : G.Coloring (Fin k)) : Prop :=
  ∀ i, MeasurableSet[borel X] (c ⁻¹' {i})

/-! ## 例 25.4 -/

/-- 例 25.4：无理数旋转图 `G_α`，圆周上 `x` 与 `y` 相邻当且仅当 `y = x ⊕ α` 或 `x = y ⊕ α`（并且 `x ≠ y`）。 -/
def rotationGraph (α : ℝ) : SimpleGraph (AddCircle (1 : ℝ)) :=
  SimpleGraph.fromRel fun x y => y = x + (α : AddCircle (1 : ℝ))

/-- 例 25.4：`G_α` 中的相邻关系。 -/
theorem rotationGraph_adj {α : ℝ} {x y : AddCircle (1 : ℝ)} :
    (rotationGraph α).Adj x y ↔
      x ≠ y ∧ (y = x + (α : AddCircle (1 : ℝ)) ∨ x = y + (α : AddCircle (1 : ℝ))) :=
  SimpleGraph.fromRel_adj _ _ _

/-- 例 25.4：`G_α` 是 Borel 图，相邻点对组成的集合是开集与闭集的交。 -/
theorem isBorelGraph_rotationGraph (α : ℝ) : IsBorelGraph (rotationGraph α) := by
  let _ : MeasurableSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := borel _
  have _ : BorelSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := ⟨rfl⟩
  have h1 : IsOpen {p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) | p.1 ≠ p.2} :=
    isOpen_ne_fun continuous_fst continuous_snd
  have h2 : IsClosed {p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) |
      p.2 = p.1 + (α : AddCircle (1 : ℝ)) ∨ p.1 = p.2 + (α : AddCircle (1 : ℝ))} :=
    (isClosed_eq continuous_snd (continuous_fst.add continuous_const)).union
      (isClosed_eq continuous_fst (continuous_snd.add continuous_const))
  have : {p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) | (rotationGraph α).Adj p.1 p.2} =
      {p | p.1 ≠ p.2} ∩ {p | p.2 = p.1 + (α : AddCircle (1 : ℝ)) ∨
        p.1 = p.2 + (α : AddCircle (1 : ℝ))} := by
    ext p; simp [rotationGraph_adj]
  show MeasurableSet _
  rw [this]
  exact h1.measurableSet.inter h2.measurableSet

/-- 例 25.4：`α` 是无理数时，`k • α` 在圆周上为 `0` 只在 `k = 0` 时成立，即 `x ⊕ kα` 两两不同。 -/
theorem zsmul_coe_eq_zero {α : ℝ} (hα : Irrational α) {k : ℤ}
    (h : k • (α : AddCircle (1 : ℝ)) = 0) : k = 0 := by
  by_contra hk
  rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  apply (hα.intCast_mul hk).ne_int n
  simp only [zsmul_eq_mul, mul_one] at hn
  rw [hn]

/-- 例 25.4：`x = v ⊕ jα = v ⊕ kα` 推出 `j = k`。 -/
theorem zsmul_coe_inj {α : ℝ} (hα : Irrational α) {v : AddCircle (1 : ℝ)} {j k : ℤ}
    (h : v + j • (α : AddCircle (1 : ℝ)) = v + k • (α : AddCircle (1 : ℝ))) : j = k := by
  have h' : (j - k) • (α : AddCircle (1 : ℝ)) = 0 := by
    rw [sub_zsmul, add_left_cancel h, add_neg_cancel]
  exact sub_eq_zero.1 (zsmul_coe_eq_zero hα h')

/-- 例 25.4：`α` 是无理数时，圆周上的点 `α` 不是 `0`，所以 `x ≠ x ⊕ α`。 -/
theorem coe_ne_zero_of_irrational {α : ℝ} (hα : Irrational α) : (α : AddCircle (1 : ℝ)) ≠ 0 := by
  intro h
  have := zsmul_coe_eq_zero hα (k := 1) (by rw [one_zsmul]; exact h)
  exact one_ne_zero this

/-- 例 25.4：`x` 与 `x ⊕ α` 在 `G_α` 中相邻。 -/
theorem rotationGraph_adj_add {α : ℝ} (hα : Irrational α) (x : AddCircle (1 : ℝ)) :
    (rotationGraph α).Adj x (x + α) := by
  refine rotationGraph_adj.2 ⟨fun h => coe_ne_zero_of_irrational hα ?_, Or.inl rfl⟩
  have h' : x + 0 = x + (α : AddCircle (1 : ℝ)) := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

/-! ## 命题 25.4 -/

/-- 命题 25.4（超滤子引理）：设超滤子引理成立，`α` 是无理数，则 `G_α` 可以 `2` 着色。 -/
theorem rotationGraph_colorable (hUL : AC.UltrafilterLemma.{0}) {α : ℝ} (hα : Irrational α) :
    (rotationGraph α).Colorable 2 := by
  classical
  -- 由 de Bruijn–Erdős 定理（定理 13.7），只需给每个有限子图 `H` 着色。
  refine AC.Ch13.deBruijnErdos_of_ultrafilterLemma hUL (by norm_num) _ fun H _ => ?_
  set a : AddCircle (1 : ℝ) := (α : AddCircle (1 : ℝ)) with ha
  -- `rep x`：`H` 中与 `x` 在同一分支的一个顶点，只依赖于分支。
  let P : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) → Prop := fun x v =>
    v ∈ H.verts ∧ ∃ k : ℤ, x = v + k • a
  let rep : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := fun x => Classical.epsilon (P x)
  have hrep : ∀ x ∈ H.verts, ∃ k : ℤ, x = rep x + k • a := fun x hx =>
    (Classical.epsilon_spec (p := P x) ⟨x, hx, 0, by rw [zero_zsmul, add_zero]⟩).2
  have hrep_add : ∀ x, rep (x + a) = rep x := by
    intro x
    have : P (x + a) = P x := by
      funext v
      apply propext
      constructor
      · rintro ⟨hv, k, hk⟩
        refine ⟨hv, k - 1, ?_⟩
        rw [sub_zsmul, one_zsmul, ← add_assoc, ← hk, add_neg_cancel_right]
      · rintro ⟨hv, k, hk⟩
        refine ⟨hv, k + 1, ?_⟩
        rw [add_zsmul, one_zsmul, ← add_assoc, ← hk]
    show Classical.epsilon (P (x + a)) = Classical.epsilon (P x)
    rw [this]
  -- 颜色：`x = rep x ⊕ kα`，按 `k` 的奇偶着色。
  let col : AddCircle (1 : ℝ) → Fin 2 := fun x =>
    if ∃ k : ℤ, Even k ∧ x = rep x + k • a then 0 else 1
  have key : ∀ x ∈ H.verts, col x ≠ col (x + a) := by
    intro x hx
    obtain ⟨k, hk⟩ := hrep x hx
    have hk1 : x + a = rep (x + a) + (k + 1) • a := by
      rw [hrep_add, add_zsmul, one_zsmul, ← add_assoc, ← hk]
    -- `x` 和 `x ⊕ α` 的 `k` 唯一。
    have huniq : ∀ j : ℤ, x = rep x + j • a → j = k := fun j hj =>
      zsmul_coe_inj hα (hj.symm.trans hk)
    have huniq1 : ∀ j : ℤ, x + a = rep (x + a) + j • a → j = k + 1 := fun j hj =>
      zsmul_coe_inj hα (hj.symm.trans hk1)
    by_cases he : Even k
    · have h0 : col x = 0 := ite_eq_left ⟨k, he, hk⟩
      have h1 : col (x + a) = 1 := by
        refine ite_eq_right ?_
        rintro ⟨j, hj, hjx⟩
        rw [huniq1 j hjx] at hj
        exact Int.not_even_iff_odd.2 he.add_one hj
      rw [h0, h1]; decide
    · have h1 : col x = 1 := by
        refine ite_eq_right ?_
        rintro ⟨j, hj, hjx⟩
        rw [huniq j hjx] at hj
        exact he hj
      have h0 : col (x + a) = 0 :=
        ite_eq_left ⟨k + 1, (Int.not_even_iff_odd.1 he).add_one, hk1⟩
      rw [h0, h1]; decide
  refine ⟨Coloring.mk (fun v => col v.1) fun {v w} hvw => ?_⟩
  have hG := rotationGraph_adj.1 (H.coe_adj_sub v w hvw)
  rcases hG.2 with h | h
  · rw [h]; exact key v.1 v.2
  · rw [h]; exact (key w.1 w.2).symm

/-! ## 定理 25.9 第 1 条 -/

section Baire

variable {X : Type u} [TopologicalSpace X]

/-- 定理 25.9 第 1 条的证明所用：同胚下的原像保持无处稠密。 -/
theorem isNowhereDense_preimage_homeomorph (h : X ≃ₜ X) {s : Set X} (hs : IsNowhereDense s) :
    IsNowhereDense (h ⁻¹' s) := by
  rw [IsNowhereDense, ← h.preimage_closure, ← h.preimage_interior, hs, preimage_empty]

/-- 定理 25.9 第 1 条的证明所用：同胚下贫集的原像是贫集，它是逆同胚下的像。 -/
theorem isMeagerSet_preimage_homeomorph (h : X ≃ₜ X) {A : Set X} (hA : IsMeagerSet A) :
    IsMeagerSet (h ⁻¹' A) := by
  rw [← h.image_symm]
  exact hA.image_homeomorph h.symm

/-- 定理 25.9 第 1 条的证明所用：同胚下有 Baire 性质的集合的原像有 Baire 性质。 -/
theorem hasBaireProperty_preimage_homeomorph (h : X ≃ₜ X) {A : Set X}
    (hA : HasBaireProperty A) : HasBaireProperty (h ⁻¹' A) := by
  obtain ⟨U, hU, hM⟩ := hA
  refine ⟨h ⁻¹' U, hU.preimage h.continuous, ?_⟩
  have := isMeagerSet_preimage_homeomorph h hM
  rwa [preimage_union, preimage_sdiff, preimage_sdiff] at this

end Baire

/-- 定理 25.9 第 1 条的证明所用：由第 0.6 节的 Baire 纲定理，圆周不是贫集。 -/
theorem not_isMeagerSet_univ_addCircle : ¬ IsMeagerSet (univ : Set (AddCircle (1 : ℝ))) := by
  rintro ⟨N, hN, hU⟩
  have hdense : Dense (⋂ n, (closure (N n))ᶜ) :=
    AC.Sec06.baire_of_separable (fun n => (closure (N n))ᶜ)
      (fun n => isClosed_closure.isOpen_compl)
      (fun n => interior_eq_empty_iff_dense_compl.1 (hN n))
  obtain ⟨y, hy⟩ := hdense.nonempty
  have hyU : y ∈ ⋃ n, N n := hU ▸ mem_univ y
  obtain ⟨n, hn⟩ := mem_iUnion.1 hyU
  exact mem_iInter.1 hy n (subset_closure hn)

/-- 定理 25.9 第 1 条的证明所用：设 `k • b`（`k` 取遍整数）在圆周上稠密，`P` 有 Baire 性质而不是贫集，
`Q` 与 `P` 不相交，并且 `Q ⊕ b = Q`。则 `Q` 是贫集。这是正文的论证，`b = 2α`，`P = A`，`Q = B`。 -/
theorem isMeagerSet_of_invariant {b : AddCircle (1 : ℝ)}
    (hb : DenseRange fun k : ℤ => k • b) {P Q : Set (AddCircle (1 : ℝ))}
    (hP : HasBaireProperty P) (hPm : ¬ IsMeagerSet P) (hQP : Q ⊆ Pᶜ)
    (hQ : ∀ x, x ∈ Q ↔ x + b ∈ Q) : IsMeagerSet Q := by
  obtain ⟨U, hU, N, hN, hM⟩ := hP
  -- `U` 非空，否则 `P` 是贫集。
  obtain ⟨u₀, hu₀⟩ : U.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hPm (isMeagerSet_of_subset hN fun x hx => hM ▸ Or.inl ⟨hx, notMem_empty x⟩)
  -- `Q ⊕ kb = Q` 对每个整数 `k` 成立。
  have hQk : ∀ (k : ℤ) (x : AddCircle (1 : ℝ)), x ∈ Q ↔ x + k • b ∈ Q := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; rw [zero_zsmul, add_zero]
    | succ k ih =>
      intro x
      rw [add_zsmul, one_zsmul, ← add_assoc]
      exact (ih x).trans (hQ _)
    | pred k ih =>
      intro x
      rw [ih x, hQ (x + (-(k : ℤ) - 1) • b), add_assoc, ← add_one_zsmul, sub_add_cancel]
  -- 一列明确给出的无处稠密集合 `F_n ⊕ kb`，`(k, n)` 经由 `ℤ × ℕ` 的编号排成一列。
  let e : ℕ → ℤ × ℕ := Denumerable.ofNat (ℤ × ℕ)
  refine isMeagerSet_of_subset
    (N := fun m => Homeomorph.addRight (-((e m).1 • b)) ⁻¹' N (e m).2)
    (fun m => isNowhereDense_preimage_homeomorph _ (hN _)) ?_
  intro y hy
  -- 由稠密性，有 `k` 使 `y ⊖ kb ∈ U`。
  have hs : IsOpen ((fun x => y - x) ⁻¹' U) := hU.preimage (continuous_const.sub continuous_id)
  obtain ⟨k, hk⟩ := hb.exists_mem_open hs ⟨y - u₀, by simp [hu₀]⟩
  have hkU : y + -(k • b) ∈ U := by simpa [sub_eq_add_neg] using hk
  have hkQ : y + -(k • b) ∈ Q := by
    have := (hQk (-k) y).1 hy
    rwa [neg_zsmul] at this
  -- `y ⊖ kb ∈ U \ P`，所以属于某个 `F_n`。
  have hmem : y + -(k • b) ∈ ⋃ n, N n := hM ▸ Or.inr ⟨hkU, hQP hkQ⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hmem
  refine mem_iUnion.2 ⟨Encodable.encode (k, n), ?_⟩
  simp only [e, Denumerable.ofNat_encode]
  exact hn

/-- 定理 25.9 第 1 条：设 `α` 是无理数，`c` 是 `G_α` 的 `2` 着色。则对每种颜色 `i`，`c⁻¹[{i}]` 没有
Baire 性质（正文的颜色 `1` 是 `i = 0`）。 -/
theorem not_hasBaireProperty_of_coloring {α : ℝ} (hα : Irrational α)
    (c : (rotationGraph α).Coloring (Fin 2)) (i : Fin 2) : ¬ HasBaireProperty (c ⁻¹' {i}) := by
  intro hA
  set a : AddCircle (1 : ℝ) := (α : AddCircle (1 : ℝ)) with ha
  set A : Set (AddCircle (1 : ℝ)) := c ⁻¹' {i} with hAdef
  set B : Set (AddCircle (1 : ℝ)) := Aᶜ with hBdef
  -- 相邻的点颜色不同：`x ∈ A` 当且仅当 `x ⊕ α ∈ B`，`x ∈ B` 当且仅当 `x ⊕ α ∈ A`。
  have hadj : ∀ x, c x ≠ c (x + a) := fun x => c.valid (rotationGraph_adj_add hα x)
  have fin2 : ∀ p q r : Fin 2, p ≠ q → (p = r ↔ q ≠ r) := by decide
  have hAB : ∀ x, x ∈ A ↔ x + a ∈ B := fun x => fin2 _ _ _ (hadj x)
  have hBA : ∀ x, x ∈ B ↔ x + a ∈ A := fun x => by
    rw [hBdef, mem_compl_iff, hAB x, hBdef, mem_compl_iff, not_not]
  -- `B` 是 `A` 在同胚 `x ↦ x ⊕ α` 下的原像，`A` 是 `B` 的原像。
  have hBpre : B = Homeomorph.addRight a ⁻¹' A := by ext x; exact hBA x
  have hApre : A = Homeomorph.addRight a ⁻¹' B := by ext x; exact hAB x
  have hB : HasBaireProperty B := hBpre ▸ hasBaireProperty_preimage_homeomorph _ hA
  -- `A ⊕ 2α = A`，`B ⊕ 2α = B`，`2α` 的整数倍在圆周上稠密。
  set b : AddCircle (1 : ℝ) := ((2 * α : ℝ) : AddCircle (1 : ℝ)) with hbdef
  have hb2 : b = a + a := by rw [hbdef, two_mul, AddCircle.coe_add]
  have hb : DenseRange fun k : ℤ => k • b := by
    have := (AddCircle.denseRange_zsmul_coe_iff (a := 2 * α) (p := 1)).2
      (by rw [div_one]; exact hα.natCast_mul (m := 2) two_ne_zero)
    exact this
  have hAinv : ∀ x, x ∈ A ↔ x + b ∈ A := fun x => by
    rw [hAB x, hBA (x + a), hb2, add_assoc]
  have hBinv : ∀ x, x ∈ B ↔ x + b ∈ B := fun x => by
    rw [hBA x, hAB (x + a), hb2, add_assoc]
  -- `A ∪ B` 是整个圆周，不是贫集。
  have hunion : A ∪ B = univ := union_compl_self A
  by_cases hAm : IsMeagerSet A
  · -- `A` 是贫集，于是 `B` 不是；对 `B` 用同样的论证，得到 `A` 是贫集，`B` 也就是贫集，矛盾。
    have hBm : ¬ IsMeagerSet B := fun hBm =>
      not_isMeagerSet_univ_addCircle (hunion ▸ hAm.union hBm)
    have : IsMeagerSet A := isMeagerSet_of_invariant hb hB hBm
      (fun x hx hxB => hxB hx) hAinv
    exact hBm (hBpre ▸ isMeagerSet_preimage_homeomorph _ this)
  · -- `A` 不是贫集：由上面的论证 `B` 是贫集，`A` 是 `B` 的原像，也是贫集，矛盾。
    have : IsMeagerSet B := isMeagerSet_of_invariant hb hA hAm (fun x hx => hx) hBinv
    exact hAm (hApre ▸ isMeagerSet_preimage_homeomorph _ this)

/-! ## 定理 25.9 第 2 条 -/

/-- 定理 25.9 第 2 条的证明所用：有理数对 `p = (q, r)` 给出的开弧。`0 ≤ q < 1`、`0 < r < δ/2` 时，它是以 `q`
为中心、`r` 为半径的开弧 `{y | d(y, q) < r}`，否则是空集；`δ = d(0, 0 ⊕ α)` 是圆周上的点 `α` 的范数。 -/
def arcOf (α : ℝ) (p : ℚ × ℚ) : Set (AddCircle (1 : ℝ)) :=
  {_y | 0 ≤ p.1 ∧ p.1 < 1 ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < ‖(α : AddCircle (1 : ℝ))‖ / 2} ∩
    Metric.ball (((p.1 : ℝ)) : AddCircle (1 : ℝ)) (p.2 : ℝ)

/-- 定理 25.9 第 2 条的证明所用：第 `n` 段开弧 `J_n`，`ℚ × ℚ` 由双射 `Denumerable.eqv` 排成一列。 -/
def rotArc (α : ℝ) (n : ℕ) : Set (AddCircle (1 : ℝ)) :=
  arcOf α ((Denumerable.eqv (ℚ × ℚ)).symm n)

/-- 定理 25.9 第 2 条的证明所用：每段开弧是开集。 -/
theorem isOpen_rotArc (α : ℝ) (n : ℕ) : IsOpen (rotArc α n) :=
  isOpen_const.inter Metric.isOpen_ball

/-- 定理 25.9 第 2 条的证明所用：开弧 `J_n` 覆盖圆周。 -/
theorem exists_mem_rotArc {α : ℝ} (hα : Irrational α) (x : AddCircle (1 : ℝ)) :
    ∃ n, x ∈ rotArc α n := by
  have hδ : 0 < ‖(α : AddCircle (1 : ℝ))‖ := norm_pos_iff.2 (coe_ne_zero_of_irrational hα)
  obtain ⟨r, hr0, hrδ⟩ := exists_rat_btwn (half_pos hδ)
  -- `x` 对应 `[0, 1)` 中的 `t`。
  set t : ℝ := (AddCircle.equivIco 1 0 x : ℝ) with htdef
  have ht : t ∈ Ico (0 : ℝ) 1 := by
    have := (AddCircle.equivIco 1 0 x).2
    simpa using this
  have hxt : x = (t : AddCircle (1 : ℝ)) := AddCircle.coe_equivIco.symm
  -- 取有理数 `q ∈ [0, 1)`，`|t - q| < r`。
  obtain ⟨q, hq0, hq1, hqt⟩ : ∃ q : ℚ, 0 ≤ q ∧ q < 1 ∧ |t - q| < r := by
    by_cases htr : t < r
    · refine ⟨0, le_rfl, zero_lt_one, ?_⟩
      rw [Rat.cast_zero, sub_zero, abs_of_nonneg ht.1]
      exact htr
    · replace htr := not_lt.1 htr
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - r < t by linarith)
      refine ⟨q, ?_, ?_, ?_⟩
      · exact_mod_cast (show (0 : ℝ) ≤ q by linarith)
      · exact_mod_cast (show (q : ℝ) < 1 by linarith [ht.2])
      · rw [abs_lt]; constructor <;> linarith
  refine ⟨Denumerable.eqv (ℚ × ℚ) (q, r), ?_⟩
  rw [rotArc, Equiv.symm_apply_apply]
  refine ⟨⟨hq0, hq1, hr0, hrδ⟩, ?_⟩
  rw [Metric.mem_ball, hxt, dist_eq_norm, ← AddCircle.coe_sub]
  calc ‖((t - (q : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ ≤ ‖t - (q : ℝ)‖ :=
        QuotientAddGroup.norm_mk_le_norm
    _ = |t - q| := Real.norm_eq_abs _
    _ < r := hqt

open Classical in
/-- 定理 25.9 第 2 条的证明所用：`c₀(x)`，使 `x ∈ J_n` 的最小的 `n`。 -/
noncomputable def arcIndex {α : ℝ} (hα : Irrational α) (x : AddCircle (1 : ℝ)) : ℕ :=
  Nat.find (exists_mem_rotArc hα x)

open Classical in
/-- 定理 25.9 第 2 条的证明所用：`c₀(x) = n` 当且仅当 `x ∈ J_n`，并且 `x` 不属于编号更小的 `J_m`。 -/
theorem arcIndex_eq_iff {α : ℝ} (hα : Irrational α) (x : AddCircle (1 : ℝ)) (n : ℕ) :
    arcIndex hα x = n ↔ x ∈ rotArc α n ∧ ∀ m < n, x ∉ rotArc α m := by
  unfold arcIndex
  convert Nat.find_eq_iff (exists_mem_rotArc hα x)

/-- 定理 25.9 第 2 条的证明所用：同一段弧上两点的距离小于 `δ`，相邻两点的距离是 `δ`，
所以相邻的点 `c₀` 值不同。 -/
theorem arcIndex_add_ne {α : ℝ} (hα : Irrational α) (x : AddCircle (1 : ℝ)) :
    arcIndex hα (x + α) ≠ arcIndex hα x := by
  intro h
  have h1 := ((arcIndex_eq_iff hα x _).1 rfl).1
  have h2 := ((arcIndex_eq_iff hα (x + α) _).1 h).1
  simp only [rotArc, arcOf, mem_inter_iff, Metric.mem_ball] at h1 h2
  have hd : dist x (x + α) < ‖(α : AddCircle (1 : ℝ))‖ := by
    calc dist x (x + α) ≤ dist x _ + dist (x + α) _ := dist_triangle_right _ _ _
      _ < _ + _ := add_lt_add h1.2 h2.2
      _ < ‖(α : AddCircle (1 : ℝ))‖ := by linarith [h1.1.2.2.2]
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg] at hd
  exact lt_irrefl _ hd

/-- 定理 25.9 第 2 条的证明所用：`{1, 2, 3}`（写成 `Fin 3`）中最小的、不等于 `o₁`、`o₂` 所给颜色的数。 -/
def leastFreeColor (o₁ o₂ : Option (Fin 3)) : Fin 3 :=
  if some 0 ≠ o₁ ∧ some 0 ≠ o₂ then 0 else if some 1 ≠ o₁ ∧ some 1 ≠ o₂ then 1 else 2

/-- 定理 25.9 第 2 条的证明所用：`leastFreeColor o₁ o₂` 不等于 `o₁`、`o₂` 所给的颜色。 -/
theorem leastFreeColor_ne (o₁ o₂ : Option (Fin 3)) :
    some (leastFreeColor o₁ o₂) ≠ o₁ ∧ some (leastFreeColor o₁ o₂) ≠ o₂ := by
  revert o₁ o₂; decide

/-- 定理 25.9 第 2 条的证明所用：着色 `c`，对 `c₀` 递归定义：`c(x)` 是最小的颜色，它不等于
`c(x ⊕ α)`（如果 `c₀(x ⊕ α) < c₀(x)`），也不等于 `c(x ⊕ (-α))`（如果 `c₀(x ⊕ (-α)) < c₀(x)`）。 -/
noncomputable def rotColor {α : ℝ} (hα : Irrational α) : AddCircle (1 : ℝ) → Fin 3 :=
  (InvImage.wf (arcIndex hα) wellFounded_lt).fix fun x rec =>
    leastFreeColor
      (if h : arcIndex hα (x + α) < arcIndex hα x then some (rec (x + α) h) else none)
      (if h : arcIndex hα (x - α) < arcIndex hα x then some (rec (x - α) h) else none)

/-- 定理 25.9 第 2 条的证明所用：`c` 的递归方程。 -/
theorem rotColor_eq {α : ℝ} (hα : Irrational α) (x : AddCircle (1 : ℝ)) :
    rotColor hα x =
      leastFreeColor
        (if arcIndex hα (x + α) < arcIndex hα x then some (rotColor hα (x + α)) else none)
        (if arcIndex hα (x - α) < arcIndex hα x then some (rotColor hα (x - α)) else none) := by
  rw [rotColor, WellFounded.fix_eq]
  simp only [dite_eq_ite]

/-- 定理 25.9 第 2 条的证明所用：`c(x) ≠ c(x ⊕ α)`。设 `c₀(y) < c₀(x)` 时由 `x` 处的定义保证，
反之由 `x ⊕ α` 处的定义保证。 -/
theorem rotColor_ne {α : ℝ} (hα : Irrational α) (x : AddCircle (1 : ℝ)) :
    rotColor hα x ≠ rotColor hα (x + α) := by
  rcases lt_or_gt_of_ne (arcIndex_add_ne hα x) with h | h
  · intro he
    have hx := rotColor_eq hα x
    rw [ite_eq_left h] at hx
    revert hx
    generalize (if arcIndex hα (x - α) < arcIndex hα x then some (rotColor hα (x - α))
      else none) = o
    intro hx
    exact (leastFreeColor_ne (some (rotColor hα (x + α))) o).1 (by rw [← hx, he])
  · intro he
    have hy := rotColor_eq hα (x + α)
    rw [add_sub_cancel_right, ite_eq_left h] at hy
    revert hy
    generalize (if arcIndex hα (x + α + α) < arcIndex hα (x + α) then
      some (rotColor hα (x + α + α)) else none) = o
    intro hy
    exact (leastFreeColor_ne o (some (rotColor hα x))).2 (by rw [← hy, he])

/-- 定理 25.9 第 2 条：设 `α` 是无理数，则 `G_α` 有 Borel `3` 着色。 -/
theorem exists_borel_coloring {α : ℝ} (hα : Irrational α) :
    ∃ c : (rotationGraph α).Coloring (Fin 3), IsBorelColoring c := by
  let c : (rotationGraph α).Coloring (Fin 3) := Coloring.mk (rotColor hα) fun {v w} hvw => by
    rcases (rotationGraph_adj.1 hvw).2 with h | h
    · rw [h]; exact rotColor_ne hα v
    · rw [h]; exact (rotColor_ne hα w).symm
  refine ⟨c, ?_⟩
  let _ : MeasurableSpace (AddCircle (1 : ℝ)) := borel _
  have _ : BorelSpace (AddCircle (1 : ℝ)) := ⟨rfl⟩
  -- `D_n = c₀⁻¹[{n}]` 是 Borel 集。
  have hD : ∀ n, MeasurableSet {x | arcIndex hα x = n} := by
    intro n
    have : {x | arcIndex hα x = n} = rotArc α n ∩ ⋂ m, ⋂ (_ : m < n), (rotArc α m)ᶜ := by
      ext x; simp [arcIndex_eq_iff]
    rw [this]
    exact (isOpen_rotArc α n).measurableSet.inter
      (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
        (isOpen_rotArc α m).measurableSet.compl)
  -- 对 `n` 归纳：每个 `c⁻¹[{i}] ∩ D_n` 是 Borel 集。
  have hE : ∀ n, ∀ i : Fin 3, MeasurableSet {x | arcIndex hα x = n ∧ rotColor hα x = i} := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      -- 邻点 `x ⊕ t` 的信息：`c₀(x ⊕ t) < n` 时是它的颜色，否则没有。
      have hinfo : ∀ (t : AddCircle (1 : ℝ)) (o : Option (Fin 3)),
          MeasurableSet {x | (if arcIndex hα (x + t) < n then some (rotColor hα (x + t))
            else none) = o} := by
        intro t o
        have hmeas : Measurable fun x : AddCircle (1 : ℝ) => x + t :=
          (continuous_id.add continuous_const).measurable
        cases o with
        | none =>
          have : {x | (if arcIndex hα (x + t) < n then some (rotColor hα (x + t))
              else none) = none} =
              ((fun x => x + t) ⁻¹' ⋃ m, ⋃ (_ : m < n), {y | arcIndex hα y = m})ᶜ := by
            ext x
            simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, mem_iUnion, exists_prop,
              ite_eq_right_iff, reduceCtorEq, imp_false]
            exact ⟨fun h ⟨m, hm, he⟩ => h (he ▸ hm), fun h hlt => h ⟨_, hlt, rfl⟩⟩
          rw [this]
          exact (hmeas (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hD m)).compl
        | some j =>
          have : {x | (if arcIndex hα (x + t) < n then some (rotColor hα (x + t))
              else none) = some j} =
              (fun x => x + t) ⁻¹' ⋃ m, ⋃ (_ : m < n),
                {y | arcIndex hα y = m ∧ rotColor hα y = j} := by
            ext x; simp
          rw [this]
          exact hmeas (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun hm => ih m hm j)
      intro i
      have : {x | arcIndex hα x = n ∧ rotColor hα x = i} =
          {x | arcIndex hα x = n} ∩ ⋃ (o₁ : Option (Fin 3)), ⋃ (o₂ : Option (Fin 3)),
            {_x | leastFreeColor o₁ o₂ = i} ∩
            ({x | (if arcIndex hα (x + α) < n then some (rotColor hα (x + α)) else none) = o₁} ∩
             {x | (if arcIndex hα (x + -(α : AddCircle (1 : ℝ))) < n then
                some (rotColor hα (x + -(α : AddCircle (1 : ℝ)))) else none) = o₂}) := by
        ext x
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion]
        constructor
        · rintro ⟨hn, hi⟩
          refine ⟨hn, _, _, ?_, rfl, rfl⟩
          rw [← hi, rotColor_eq hα x, hn, sub_eq_add_neg]
        · rintro ⟨hn, o₁, o₂, hp, h₁, h₂⟩
          refine ⟨hn, ?_⟩
          rw [rotColor_eq hα x, hn, ← hp, ← h₁, ← h₂, sub_eq_add_neg]
      rw [this]
      exact (hD n).inter (MeasurableSet.iUnion fun o₁ => MeasurableSet.iUnion fun o₂ =>
        (MeasurableSet.const _).inter ((hinfo _ o₁).inter (hinfo _ o₂)))
  intro i
  have : (c : AddCircle (1 : ℝ) → Fin 3) ⁻¹' {i} =
      ⋃ n, {x | arcIndex hα x = n ∧ rotColor hα x = i} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  show MeasurableSet _
  rw [this]
  exact MeasurableSet.iUnion fun n => hE n i

end AC.Ch25
