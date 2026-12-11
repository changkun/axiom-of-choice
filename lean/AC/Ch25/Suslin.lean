import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Logic.Equiv.List
import AC.Ch14.Games
import AC.Ch25.Analytic

/-!
# 不是 Borel 集的解析集（定理 25.2，命题 25.3）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 有限序列是列表 `List ℕ`，`x↾n` 是第 14 章的 `AC.Ch14.restrict x n`。以 `s` 开头的序列组成的
  集合 `N_s` 是 Mathlib 的柱集 `PiNat.cylinder x n`（`mem_cylinder_iff_restrict`）。
* 有限序列的枚举 `s_k` 是 `seqOf k`，它是 Mathlib 的双射 `Denumerable.eqv (List ℕ)` 的逆，
  `seqIndex s` 是 `s` 的编号。定理 25.2 和命题 25.3 用同一个枚举。
* 同胚 `π` 是 `pairHomeo`：`π(w) = (w₀, w₁)`，`w₀(k) = w(2k)`，`w₁(k) = w(2k+1)`。
* 定理 25.2 照正文证明：`suslinG` 是 `G`，`suslinU` 是 `U`，`suslinSet` 是 `A`。最后一步引用
  命题 25.2 第 4 条（`isAnalytic_compl_of_measurableSet`，它引用 Mathlib）。
* 命题 25.3 照正文证明。树是 `IsTree`，枝是 `IsBranch`，`c_T` 是 `treeCode T`，树的记录组成的
  闭集 `R` 是 `treeCodes`，`T_x` 是 `sectionTree F x`。
-/

namespace AC.Ch25

open Set PiNat Topology Filter MeasureTheory

/-! ## 有限序列、柱集和闭包 -/

/-- 25.1 节：`x↾n = y↾n`，当且仅当 `x`、`y` 的前 `n` 项相同。 -/
theorem restrict_eq_restrict_iff {x y : ℕ → ℕ} {n : ℕ} :
    Ch14.restrict x n = Ch14.restrict y n ↔ ∀ m < n, x m = y m := by
  refine ⟨fun h m hm => ?_, Ch14.restrict_congr⟩
  have := congrArg (fun l => l[m]?) h
  simp only [Ch14.restrict, List.getElem?_map, List.getElem?_range hm, Option.map_some] at this
  exact Option.some.inj this

/-- 25.1 节：`y ∈ N_(x↾n)`，即 `y` 属于 Mathlib 的柱集 `cylinder x n`，当且仅当 `y↾n = x↾n`。 -/
theorem mem_cylinder_iff_restrict {x y : ℕ → ℕ} {n : ℕ} :
    y ∈ cylinder x n ↔ Ch14.restrict y n = Ch14.restrict x n := by
  rw [mem_cylinder_iff, restrict_eq_restrict_iff]

/-- 25.1 节：`x` 的每个邻域包含某个 `N_(x↾n)`。 -/
theorem exists_cylinder_subset {x : ℕ → ℕ} {u : Set (ℕ → ℕ)} (hu : u ∈ 𝓝 x) :
    ∃ n, cylinder x n ⊆ u := by
  obtain ⟨t, ⟨y, n, rfl⟩, hx, ht⟩ :=
    (isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).mem_nhds_iff.1 hu
  exact ⟨n, (mem_cylinder_iff_eq.1 hx).symm ▸ ht⟩

/-- 25.1 节：`m ≤ n` 时 `x↾m` 是 `x↾n` 的开头。 -/
theorem restrict_prefix (x : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) :
    Ch14.restrict x m <+: Ch14.restrict x n := by
  rw [List.prefix_iff_eq_take, Ch14.length_restrict]
  simp only [Ch14.restrict, ← List.map_take, List.take_range, min_eq_left h]

/-- 25.1 节：以 `l` 开头的序列组成开集（空集或一个柱集）。 -/
theorem isOpen_setOf_restrict_eq (n : ℕ) (l : List ℕ) :
    IsOpen {w : ℕ → ℕ | Ch14.restrict w n = l} := by
  by_cases h : ∃ x : ℕ → ℕ, Ch14.restrict x n = l
  · obtain ⟨x, rfl⟩ := h
    have : {w : ℕ → ℕ | Ch14.restrict w n = Ch14.restrict x n} = cylinder x n := by
      ext w
      exact mem_cylinder_iff_restrict.symm
    rw [this]
    exact isOpen_cylinder _ x n
  · have : {w : ℕ → ℕ | Ch14.restrict w n = l} = ∅ := by
      ext w
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h' => h ⟨w, h'⟩
    rw [this]
    exact isOpen_empty

/-- 定理 25.2 的证明所用：每个开头都能延拓到 `S` 中的序列 `w` 属于 `S` 的闭包。 -/
theorem mem_closure_of_forall_restrict {S : Set (ℕ → ℕ)} {w : ℕ → ℕ}
    (h : ∀ n, ∃ z ∈ S, Ch14.restrict z n = Ch14.restrict w n) : w ∈ closure S := by
  rw [mem_closure_iff_nhds]
  intro u hu
  obtain ⟨n, hn⟩ := exists_cylinder_subset hu
  obtain ⟨z, hz, hzw⟩ := h n
  exact ⟨z, hn (mem_cylinder_iff_restrict.2 hzw), hz⟩

/-- 命题 25.3 的证明所用：`ℕ^ℕ × ℕ^ℕ` 中，若对每个 `n`，`S` 中有一点的两个分量与 `p` 的两个分量
在前 `n` 项相同，则 `p` 属于 `S` 的闭包。 -/
theorem mem_closure_prod_of_forall_restrict {S : Set ((ℕ → ℕ) × (ℕ → ℕ))}
    {p : (ℕ → ℕ) × (ℕ → ℕ)}
    (h : ∀ n, ∃ q ∈ S, Ch14.restrict q.1 n = Ch14.restrict p.1 n ∧ Ch14.restrict q.2 n = Ch14.restrict p.2 n) :
    p ∈ closure S := by
  obtain ⟨x, z⟩ := p
  rw [mem_closure_iff_nhds]
  intro t ht
  rw [nhds_prod_eq] at ht
  obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.1 ht
  obtain ⟨m, hm⟩ := exists_cylinder_subset hu
  obtain ⟨k, hk⟩ := exists_cylinder_subset hv
  obtain ⟨q, hq, h1, h2⟩ := h (max m k)
  refine ⟨q, huv ⟨hm (cylinder_anti _ (le_max_left m k) (mem_cylinder_iff_restrict.2 h1)),
    hk (cylinder_anti _ (le_max_right m k) (mem_cylinder_iff_restrict.2 h2))⟩, hq⟩

/-! ## 枚举与同胚 `π` -/

/-- 25.2 节：自然数有限序列的固定枚举 `s_k`，即 Mathlib 的双射 `Denumerable.eqv (List ℕ)` 的逆。 -/
def seqOf (k : ℕ) : List ℕ := (Denumerable.eqv (List ℕ)).symm k

/-- 25.2 节：有限序列 `s` 在枚举 `s_k` 中的编号 `k`。 -/
def seqIndex (s : List ℕ) : ℕ := Denumerable.eqv (List ℕ) s

/-- 25.2 节：编号为 `seqIndex s` 的有限序列是 `s`。 -/
@[simp] theorem seqOf_seqIndex (s : List ℕ) : seqOf (seqIndex s) = s := by
  simp [seqOf, seqIndex]

/-- 25.2 节：`seqOf k` 的编号是 `k`。 -/
@[simp] theorem seqIndex_seqOf (k : ℕ) : seqIndex (seqOf k) = k := by
  simp [seqOf, seqIndex]

/-- 命题 25.2 之前：同胚 `π(w) = (w₀, w₁)`，`w₀(k) = w(2k)`，`w₁(k) = w(2k+1)`。 -/
def pairHomeo : (ℕ → ℕ) ≃ₜ (ℕ → ℕ) × (ℕ → ℕ) where
  toFun w := (fun k => w (2 * k), fun k => w (2 * k + 1))
  invFun p := fun n => if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2)
  left_inv w := by
    funext n
    by_cases h : n % 2 = 0
    · simp only [h, ite_true]
      congr 1
      omega
    · simp only [h, ite_false]
      congr 1
      omega
  right_inv p := by
    ext k
    · simp
    · have h2 : (2 * k + 1) / 2 = k := by omega
      simp [h2]
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_pi fun n => by
    by_cases h : n % 2 = 0
    · simp only [h, ite_true]
      fun_prop
    · simp only [h, ite_false]
      fun_prop

/-! ## 定理 25.2 -/

/-- 定理 25.2 和命题 25.3 的证明所用：对任何 `V ⊆ ℕ`，`{(c, w) | 对每个 n，c(k) ∈ V，其中 s_k = w↾n}`
是闭集：它是可数多个闭集 `{(c, w) | w↾n ≠ l 或 c(编号 l) ∈ V}` 的交。 -/
theorem isClosed_setOf_forall_restrict (V : Set ℕ) :
    IsClosed {p : (ℕ → ℕ) × (ℕ → ℕ) | ∀ n, p.1 (seqIndex (Ch14.restrict p.2 n)) ∈ V} := by
  have : {p : (ℕ → ℕ) × (ℕ → ℕ) | ∀ n, p.1 (seqIndex (Ch14.restrict p.2 n)) ∈ V} =
      ⋂ n, ⋂ l : List ℕ, ({p | Ch14.restrict p.2 n = l}ᶜ ∪ {p | p.1 (seqIndex l) ∈ V}) := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro h n l
      by_cases hl : Ch14.restrict p.2 n = l
      · exact Or.inr (hl ▸ h n)
      · exact Or.inl hl
    · intro h n
      exact (h n _).resolve_left (not_not.2 rfl)
  rw [this]
  refine isClosed_iInter fun n => isClosed_iInter fun l => IsClosed.union ?_ ?_
  · exact ((isOpen_setOf_restrict_eq n l).preimage continuous_snd).isClosed_compl
  · exact (isClosed_discrete V).preimage ((continuous_apply _).comp continuous_fst)

/-- 定理 25.2 的证明：`G = {(y, w) | w 的每个开头 s_k 都满足 y(k) = 0}`。 -/
def suslinG : Set ((ℕ → ℕ) × (ℕ → ℕ)) := {p | ∀ n, p.1 (seqIndex (Ch14.restrict p.2 n)) = 0}

/-- 定理 25.2 的证明：`G` 是闭集。 -/
theorem isClosed_suslinG : IsClosed suslinG := by
  simpa [suslinG] using isClosed_setOf_forall_restrict {0}

/-- 定理 25.2 的证明：每个闭集 `K ⊆ ℕ^ℕ` 都是某个 `G_y`：令 `y(k) = 0` 当且仅当 `s_k` 是 `K` 中
某个元素的开头。 -/
theorem exists_eq_suslinG {K : Set (ℕ → ℕ)} (hK : IsClosed K) :
    ∃ y : ℕ → ℕ, K = {w | (y, w) ∈ suslinG} := by
  classical
  refine ⟨fun k => if ∃ z ∈ K, Ch14.restrict z (seqOf k).length = seqOf k then 0 else 1, ?_⟩
  ext w
  simp only [suslinG, mem_ofPred_eq, seqOf_seqIndex, Ch14.length_restrict]
  constructor
  · intro hw n
    rw [ite_eq_left ⟨w, hw, rfl⟩]
  · intro h
    rw [← hK.closure_eq]
    refine mem_closure_of_forall_restrict fun n => ?_
    have := h n
    split_ifs at this with h'
    exact h'

/-- 定理 25.2 的证明：`U = {(y, x) | 有 z 使 π⁻¹(x, z) ∈ G_y}`。 -/
def suslinU : Set ((ℕ → ℕ) × (ℕ → ℕ)) := {q | ∃ z, (q.1, pairHomeo.symm (q.2, z)) ∈ suslinG}

/-- 定理 25.2 的证明：`A = {x | (x, x) ∈ U}`。 -/
def suslinSet : Set (ℕ → ℕ) := {x | (x, x) ∈ suslinU}

/-- 定理 25.2 的证明：`A` 是闭集 `{(x, z) | π⁻¹(x, z) ∈ G_x}` 的投影，是解析集。 -/
theorem isAnalytic_suslinSet : IsAnalytic suslinSet := by
  refine ⟨{p | (p.1, pairHomeo.symm (p.1, p.2)) ∈ suslinG}, isClosed_suslinG.preimage ?_, ?_⟩
  · exact continuous_fst.prodMk (pairHomeo.symm.continuous.comp (continuous_fst.prodMk continuous_snd))
  · ext x
    simp [suslinSet, suslinU]

/-- 定理 25.2 的证明：每个解析集 `B ⊆ ℕ^ℕ` 都是某个 `U_y = {x | (y, x) ∈ U}`。 -/
theorem exists_eq_section_of_isAnalytic {B : Set (ℕ → ℕ)} (hB : IsAnalytic B) :
    ∃ y : ℕ → ℕ, B = {x | (y, x) ∈ suslinU} := by
  obtain ⟨F, hF, rfl⟩ := hB
  -- 取 `y` 使 `π⁻¹[F] = G_y`。
  obtain ⟨y, hy⟩ := exists_eq_suslinG (hF.preimage pairHomeo.continuous)
  refine ⟨y, ?_⟩
  ext x
  simp only [mem_image, suslinU, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨x', z⟩, hF', rfl⟩
    refine ⟨z, ?_⟩
    have : pairHomeo.symm (x', z) ∈ pairHomeo ⁻¹' F := by simpa using hF'
    rw [hy] at this
    exact this
  · rintro ⟨z, hz⟩
    have : pairHomeo.symm (x, z) ∈ pairHomeo ⁻¹' F := by
      rw [hy]
      exact hz
    exact ⟨(x, z), by simpa using this, rfl⟩

/-- 定理 25.2 的证明（对角线论证）：`A` 的补集不是解析集。 -/
theorem not_isAnalytic_compl_suslinSet : ¬ IsAnalytic suslinSetᶜ := by
  intro h
  obtain ⟨y, hy⟩ := exists_eq_section_of_isAnalytic h
  -- `y ∈ U_y` 当且仅当 `(y, y) ∈ U`，当且仅当 `y ∈ A`，当且仅当 `y ∉ U_y`。
  have h1 : y ∈ suslinSetᶜ ↔ y ∈ suslinSet := by
    rw [hy]
    rfl
  by_cases h2 : y ∈ suslinSet
  · exact (h1.2 h2) h2
  · exact h2 (h1.1 h2)

/-- 定理 25.2（Suslin）：`ℕ^ℕ` 有一个解析子集，它的补集不是解析集；这个解析集不是 Borel 集。
最后一句用命题 25.2 第 4 条：Borel 集的补集是解析集。 -/
theorem exists_isAnalytic_not_isAnalytic_compl :
    ∃ A : Set (ℕ → ℕ), IsAnalytic A ∧ ¬ IsAnalytic Aᶜ ∧ ¬ MeasurableSet[borel (ℕ → ℕ)] A :=
  ⟨suslinSet, isAnalytic_suslinSet, not_isAnalytic_compl_suslinSet,
    fun h => not_isAnalytic_compl_suslinSet (isAnalytic_compl_of_measurableSet h)⟩

/-! ## 命题 25.3 -/

/-- 25.2 节：树，即自然数有限序列组成的非空集合，每个元素的开头也属于它。 -/
def IsTree (T : Set (List ℕ)) : Prop :=
  T.Nonempty ∧ ∀ s ∈ T, ∀ t, t <+: s → t ∈ T

/-- 25.2 节：`x` 是树 `T` 的一条枝，即 `x` 的每个开头都属于 `T`。 -/
def IsBranch (T : Set (List ℕ)) (x : ℕ → ℕ) : Prop := ∀ n, Ch14.restrict x n ∈ T

open Classical in
/-- 25.2 节：树 `T` 的记录 `c_T`：`c_T(k) = 1` 当且仅当 `s_k ∈ T`，否则 `c_T(k) = 0`。 -/
noncomputable def treeCode (T : Set (List ℕ)) (k : ℕ) : ℕ := if seqOf k ∈ T then 1 else 0

/-- 命题 25.3：`Q`，全体有枝的树的记录组成的集合。 -/
def treesWithBranch : Set (ℕ → ℕ) :=
  {c | ∃ T, IsTree T ∧ (∃ x, IsBranch T x) ∧ c = treeCode T}

/-- 命题 25.3：`W`，全体没有枝的树的记录组成的集合。 -/
def treesWithoutBranch : Set (ℕ → ℕ) :=
  {c | ∃ T, IsTree T ∧ (¬ ∃ x, IsBranch T x) ∧ c = treeCode T}

/-- 命题 25.3 的证明所用：`c_T(编号 s) = 1` 当且仅当 `s ∈ T`。 -/
theorem treeCode_seqIndex_eq_one {T : Set (List ℕ)} {s : List ℕ} :
    treeCode T (seqIndex s) = 1 ↔ s ∈ T := by
  classical
  simp only [treeCode, seqOf_seqIndex]
  split_ifs with h <;> simp [h]

/-- 命题 25.3 的证明所用：记录决定树。 -/
theorem treeCode_injective {T T' : Set (List ℕ)} (h : treeCode T = treeCode T') : T = T' := by
  ext s
  rw [← treeCode_seqIndex_eq_one, ← treeCode_seqIndex_eq_one (T := T'), h]

/-- 命题 25.3 的证明：树的记录组成的集合 `R`：只取 `0` 和 `1`，空序列对应的那一项是 `1`，`t` 是 `s`
的开头时，`s` 对应的项是 `1` 推出 `t` 对应的项是 `1`。 -/
def treeCodes : Set (ℕ → ℕ) :=
  {c | (∀ k, c k = 0 ∨ c k = 1) ∧ c (seqIndex []) = 1 ∧
    ∀ s t : List ℕ, t <+: s → c (seqIndex s) = 1 → c (seqIndex t) = 1}

/-- 命题 25.3 的证明：`R` 中的元素恰好是树的记录。 -/
theorem mem_treeCodes_iff {c : ℕ → ℕ} : c ∈ treeCodes ↔ ∃ T, IsTree T ∧ c = treeCode T := by
  classical
  constructor
  · rintro ⟨h01, hnil, hpre⟩
    refine ⟨{s | c (seqIndex s) = 1}, ⟨⟨[], hnil⟩, fun s hs t ht => hpre s t ht hs⟩, ?_⟩
    funext k
    simp only [treeCode, mem_ofPred_eq, seqIndex_seqOf]
    rcases h01 k with h | h <;> simp [h]
  · rintro ⟨T, ⟨⟨s, hs⟩, hT⟩, rfl⟩
    refine ⟨fun k => ?_, treeCode_seqIndex_eq_one.2 (hT s hs [] (List.nil_prefix)), ?_⟩
    · simp only [treeCode]
      split_ifs <;> simp
    · intro s t hts hs
      rw [treeCode_seqIndex_eq_one] at hs ⊢
      exact hT s hs t hts

/-- 命题 25.3 的证明："`c` 记录的是一棵树"是闭条件，`R` 是闭集。 -/
theorem isClosed_treeCodes : IsClosed treeCodes := by
  have : treeCodes = (⋂ k, {c : ℕ → ℕ | c k = 0 ∨ c k = 1}) ∩ ({c | c (seqIndex []) = 1} ∩
      ⋂ s : List ℕ, ⋂ t : List ℕ, ⋂ (_ : t <+: s),
        {c | c (seqIndex s) = 1 → c (seqIndex t) = 1}) := by
    ext c
    simp [treeCodes]
  rw [this]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun k =>
      show IsClosed ((fun c : ℕ → ℕ => c k) ⁻¹' {m : ℕ | m = 0 ∨ m = 1}) from
        (isClosed_discrete _).preimage (continuous_apply k)
  · exact isClosed_eq (continuous_apply _) continuous_const
  · refine isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ => ?_
    exact show IsClosed ((fun c : ℕ → ℕ => (c (seqIndex s), c (seqIndex t))) ⁻¹'
        {q : ℕ × ℕ | q.1 = 1 → q.2 = 1}) from (isClosed_discrete _).preimage
      ((continuous_apply (seqIndex s)).prodMk (continuous_apply (seqIndex t)))

/-- 命题 25.3 的证明：`Q` 是闭集 `{(c, x) | c ∈ R，对每个 n，c(k) = 1，其中 s_k = x↾n}` 的投影。 -/
theorem treesWithBranch_eq_image :
    treesWithBranch = Prod.fst '' {p : (ℕ → ℕ) × (ℕ → ℕ) |
      p.1 ∈ treeCodes ∧ ∀ n, p.1 (seqIndex (Ch14.restrict p.2 n)) = 1} := by
  ext c
  constructor
  · rintro ⟨T, hT, ⟨x, hx⟩, rfl⟩
    exact ⟨(treeCode T, x), ⟨mem_treeCodes_iff.2 ⟨T, hT, rfl⟩,
      fun n => treeCode_seqIndex_eq_one.2 (hx n)⟩, rfl⟩
  · rintro ⟨⟨c, x⟩, ⟨hc, hx⟩, rfl⟩
    obtain ⟨T, hT, rfl⟩ := mem_treeCodes_iff.1 hc
    exact ⟨T, hT, ⟨x, fun n => treeCode_seqIndex_eq_one.1 (hx n)⟩, rfl⟩

/-- 命题 25.3 的证明：`W = R \ Q`。 -/
theorem treesWithoutBranch_eq : treesWithoutBranch = treeCodes \ treesWithBranch := by
  ext c
  constructor
  · rintro ⟨T, hT, hnb, rfl⟩
    refine ⟨mem_treeCodes_iff.2 ⟨T, hT, rfl⟩, ?_⟩
    rintro ⟨T', -, hb, hTT'⟩
    exact hnb (treeCode_injective hTT' ▸ hb)
  · rintro ⟨hc, hQ⟩
    obtain ⟨T, hT, rfl⟩ := mem_treeCodes_iff.1 hc
    exact ⟨T, hT, fun hb => hQ ⟨T, hT, hb, rfl⟩, rfl⟩

/-- 命题 25.3 的证明：`Q ⊆ R`。 -/
theorem treesWithBranch_subset : treesWithBranch ⊆ treeCodes := by
  rintro c ⟨T, hT, -, rfl⟩
  exact mem_treeCodes_iff.2 ⟨T, hT, rfl⟩

/-- 命题 25.3 的证明：`T_x`，由这样的有限序列 `t` 组成：`F` 中有一点 `(x', z')`，`x'` 与 `x`、`z'` 与
`t` 在前 `|t|` 项一致。 -/
def sectionTree (F : Set ((ℕ → ℕ) × (ℕ → ℕ))) (x : ℕ → ℕ) : Set (List ℕ) :=
  {t | ∃ p ∈ F, Ch14.restrict p.1 t.length = Ch14.restrict x t.length ∧ Ch14.restrict p.2 t.length = t}

/-- 命题 25.3 的证明：`F` 非空时 `T_x` 是树。 -/
theorem isTree_sectionTree {F : Set ((ℕ → ℕ) × (ℕ → ℕ))} (hF : F.Nonempty) (x : ℕ → ℕ) :
    IsTree (sectionTree F x) := by
  obtain ⟨p, hp⟩ := hF
  refine ⟨⟨[], p, hp, rfl, rfl⟩, ?_⟩
  rintro t ⟨q, hq, h1, h2⟩ t' ht'
  have hle : t'.length ≤ t.length := ht'.length_le
  refine ⟨q, hq, ?_, ?_⟩
  · rw [restrict_eq_restrict_iff] at h1 ⊢
    exact fun m hm => h1 m (hm.trans_le hle)
  · -- `q.2↾|t'|` 和 `t'` 都是 `t` 的开头，长度相同。
    rw [List.prefix_iff_eq_take] at ht'
    rw [ht', ← h2]
    have := restrict_prefix q.2 hle
    rw [List.prefix_iff_eq_take, Ch14.length_restrict] at this
    rw [← this, Ch14.length_restrict]

/-- 命题 25.3 的证明：`F` 是闭集时，`T_x` 有枝当且仅当 `x` 属于 `F` 的投影。 -/
theorem exists_isBranch_sectionTree_iff {F : Set ((ℕ → ℕ) × (ℕ → ℕ))} (hF : IsClosed F)
    (x : ℕ → ℕ) : (∃ z, IsBranch (sectionTree F x) z) ↔ x ∈ Prod.fst '' F := by
  constructor
  · rintro ⟨z, hz⟩
    -- `(x, z)` 是 `F` 中点的极限。
    refine ⟨(x, z), ?_, rfl⟩
    rw [← hF.closure_eq]
    refine mem_closure_prod_of_forall_restrict fun n => ?_
    obtain ⟨q, hq, h1, h2⟩ := hz n
    rw [Ch14.length_restrict] at h1 h2
    exact ⟨q, hq, h1, h2⟩
  · rintro ⟨⟨x', z⟩, hp, rfl⟩
    exact ⟨z, fun n => ⟨(x', z), hp, rfl, by rw [Ch14.length_restrict]⟩⟩

/-- 命题 25.3 的证明：`h(x) = c_(T_x)` 是连续映射，因为 `s_k` 是否属于 `T_x` 只取决于 `x` 的前
`|s_k|` 项。 -/
theorem continuous_treeCode_sectionTree (F : Set ((ℕ → ℕ) × (ℕ → ℕ))) :
    Continuous fun x => treeCode (sectionTree F x) := by
  refine continuous_pi fun k => IsLocallyConstant.continuous ?_
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(isOpen_cylinder _ x (seqOf k).length).mem_nhds (self_mem_cylinder x _)]
    with x' hx'
  rw [mem_cylinder_iff_restrict] at hx'
  have : seqOf k ∈ sectionTree F x' ↔ seqOf k ∈ sectionTree F x := by
    simp only [sectionTree, mem_ofPred_eq, hx']
  classical
  simp only [treeCode, this]

/-- 命题 25.3：`Q` 是解析集，`W` 是余解析集，两者都不是 Borel 集。 -/
theorem treesWithBranch_isAnalytic_not_measurableSet :
    IsAnalytic treesWithBranch ∧ IsAnalytic treesWithoutBranchᶜ ∧
      ¬ MeasurableSet[borel (ℕ → ℕ)] treesWithBranch ∧
      ¬ MeasurableSet[borel (ℕ → ℕ)] treesWithoutBranch := by
  let _ : MeasurableSpace (ℕ → ℕ) := borel (ℕ → ℕ)
  have _ : BorelSpace (ℕ → ℕ) := ⟨rfl⟩
  have hQ : IsAnalytic treesWithBranch := by
    rw [treesWithBranch_eq_image]
    refine ⟨_, IsClosed.inter (isClosed_treeCodes.preimage continuous_fst) ?_, rfl⟩
    have := isClosed_setOf_forall_restrict {1}
    simp only [mem_singleton_iff] at this
    exact this
  -- `Q` 不是 Borel 集：定理 25.2 的解析集 `A` 是 `h⁻¹[Q]`。
  have hQB : ¬ MeasurableSet treesWithBranch := by
    intro hQB
    obtain ⟨A, ⟨F, hF, rfl⟩, -, hAB⟩ := exists_isAnalytic_not_isAnalytic_compl
    have hFne : F.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      subst h
      exact hAB (by simp)
    have hpre : Prod.fst '' F = (fun x => treeCode (sectionTree F x)) ⁻¹' treesWithBranch := by
      ext x
      rw [← exists_isBranch_sectionTree_iff hF]
      constructor
      · intro hb
        exact ⟨_, isTree_sectionTree hFne x, hb, rfl⟩
      · rintro ⟨T, -, hb, hT⟩
        rwa [treeCode_injective hT]
    exact hAB (hpre ▸ (continuous_treeCode_sectionTree F).measurable hQB)
  refine ⟨hQ, ?_, hQB, fun hW => hQB ?_⟩
  · -- `W` 的补集是 `Q` 与开集 `ℕ^ℕ \ R` 的并。
    have : treesWithoutBranchᶜ = treesWithBranch ∪ treeCodesᶜ := by
      rw [treesWithoutBranch_eq, sdiff_eq, compl_inter, compl_compl, union_comm]
    rw [this]
    exact hQ.union (isAnalytic_of_measurableSet isClosed_treeCodes.isOpen_compl.measurableSet)
  · -- `Q = R \ W`。
    have : treesWithBranch = treeCodes \ treesWithoutBranch := by
      rw [treesWithoutBranch_eq, sdiff_sdiff_cancel_left treesWithBranch_subset]
    rw [this]
    exact isClosed_treeCodes.measurableSet.diff hW

end AC.Ch25
