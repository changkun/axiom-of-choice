import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Nat.Nth
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import AC.Ch22.Nested

/-!
# 无穷维可分 Hilbert 空间的唯一性（定理 40.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* `H` 是复内积空间（`InnerProductSpace ℂ H`），完备照第 22 章写成 `IsSeqComplete H`（每个 Cauchy
  序列都收敛），可分是 Mathlib 的 `SeparableSpace H`（有可数的稠密子集）。无穷维照正文写成：对每个
  `n`，有 `n` 个线性无关的向量。Mathlib 的内积 `inner ℂ x y` 对第二个变元线性，正文的
  `⟨x, u_j⟩` 是这里的 `inner ℂ (u j) x`。
* `ℓ²(ℕ, ℂ)` 是 Mathlib 的 `lp (fun _ : ℕ => ℂ) 2`。酉算子写成 `H ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ)`：保持范数的
  线性双射，由极化恒等式它保持内积（结论中另写出这一条）。
* 证明照正文，不用 Mathlib 的 `gramSchmidt`、`HilbertBasis` 和正交投影：
  - `gs e` 沿稠密序列 `e` 作 Gram–Schmidt 正交化，公式就是正文的 `w`；`gs e k = 0` 的项在后面的
    和中为 `0`，这就是正文的"跳过"。`nv e k` 是 `gs e k` 除以它的范数（为 `0` 时仍是 `0`）。
  - `proj w n x = ∑_{k<n} ⟨x, w_k⟩ w_k` 是正文的 `S_n x`。`norm_sq_eq_proj` 是正文的
    `‖x‖² = ‖x - S_n x‖² + ∑_{j<n} |⟨x, u_j⟩|²`，`norm_sub_proj_le` 是"`‖x - S_n x‖ ≤ ‖x - z‖`"。
  - 非零的 `nv e k` 有无穷多个（`infinite_support`），否则 `H` 由有限多个向量张成；`u j` 是其中
    第 `j` 个（`Nat.nth`）。
  - `U x = (⟨x, u_j⟩)_j`；满射由部分和 `∑_{j<n} c_j u_j` 是 Cauchy 序列得到，这里用到
    `IsSeqComplete H`。
-/

namespace AC.Ch40

universe u

open Filter Topology Finset
open scoped lp ComplexConjugate

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## Gram–Schmidt 正交化 -/

/-- 定理 40.1 的证明：沿序列 `e` 作 Gram–Schmidt 正交化，
`gs e k = e k - ∑_{i<k} (⟪gs e i, e k⟫ / ‖gs e i‖²) • gs e i`。 -/
noncomputable def gs (e : ℕ → H) (k : ℕ) : H :=
  e k - ∑ i : Fin k, (inner ℂ (gs e i) (e k) / ((‖gs e i‖ : ℂ) ^ 2)) • gs e i
termination_by k
decreasing_by exact i.2

/-- 定理 40.1 的证明：`gs` 的定义式。 -/
theorem gs_def (e : ℕ → H) (k : ℕ) :
    gs e k = e k - ∑ i ∈ range k, (inner ℂ (gs e i) (e k) / ((‖gs e i‖ : ℂ) ^ 2)) • gs e i := by
  rw [gs, Finset.sum_range (fun i => (inner ℂ (gs e i) (e k) / ((‖gs e i‖ : ℂ) ^ 2)) • gs e i)]

/-- 定理 40.1 的证明：`⟪g, (⟪g, y⟫ / ‖g‖²) • g⟫ = ⟪g, y⟫`，`g = 0` 时两边都是 `0`。 -/
theorem inner_coef_smul_self (g y : H) :
    inner ℂ g ((inner ℂ g y / ((‖g‖ : ℂ) ^ 2)) • g) = inner ℂ g y := by
  by_cases hg : g = 0
  · simp [hg]
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
  apply div_mul_cancel₀
  exact pow_ne_zero _ (by simpa using hg)

/-- 定理 40.1 的证明：`gs e` 的各项两两正交。 -/
theorem gs_orthogonal (e : ℕ → H) {a b : ℕ} (hab : a ≠ b) : inner ℂ (gs e a) (gs e b) = 0 := by
  -- 先对 `a < b` 证明，对 `b` 作强归纳。
  have key : ∀ b, ∀ a < b, inner ℂ (gs e a) (gs e b) = 0 := by
    intro b
    induction b using Nat.strong_induction_on with
    | _ b ih =>
      intro a hab
      rw [gs_def e b, inner_sub_right, inner_sum]
      rw [Finset.sum_eq_single_of_mem a (mem_range.2 hab)]
      · rw [inner_coef_smul_self, sub_self]
      · intro i hi hia
        rw [inner_smul_right]
        rcases lt_or_gt_of_ne hia with h | h
        · rw [inner_eq_zero_symm.1 (ih a hab i h), mul_zero]
        · rw [ih i (mem_range.1 hi) a h, mul_zero]
  rcases lt_or_gt_of_ne hab with h | h
  · exact key b a h
  · exact inner_eq_zero_symm.1 (key a b h)

/-- 定理 40.1 的证明：`e k` 是 `gs e 0, …, gs e k` 的线性组合。 -/
theorem e_mem_span_gs (e : ℕ → H) (k : ℕ) :
    e k ∈ Submodule.span ℂ (gs e '' ↑(range (k + 1))) := by
  have h : e k = gs e k + ∑ i ∈ range k, (inner ℂ (gs e i) (e k) / ((‖gs e i‖ : ℂ) ^ 2)) • gs e i := by
    rw [gs_def e k]
    abel
  rw [h]
  refine Submodule.add_mem _ (Submodule.subset_span ⟨k, by simp, rfl⟩) ?_
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_, rfl⟩)
  have := mem_range.1 hi
  simp only [coe_range, Set.mem_Iio]
  omega

/-- 定理 40.1 的证明：`gs e k` 除以它的范数；`gs e k = 0` 时仍是 `0`。 -/
noncomputable def nv (e : ℕ → H) (k : ℕ) : H := ((‖gs e k‖⁻¹ : ℝ) : ℂ) • gs e k

/-- 定理 40.1 的证明：一族向量两两正交，每个是单位向量或 `0`。 -/
def OrthoOrZero (w : ℕ → H) : Prop :=
  (∀ i j, i ≠ j → inner ℂ (w i) (w j) = 0) ∧ ∀ i, w i = 0 ∨ ‖w i‖ = 1

/-- 定理 40.1 的证明：`nv e` 两两正交，每个是单位向量或 `0`。 -/
theorem nv_orthoOrZero (e : ℕ → H) : OrthoOrZero (nv e) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · simp only [nv, inner_smul_left, inner_smul_right, gs_orthogonal e hij, mul_zero]
  · by_cases h : gs e i = 0
    · left
      simp [nv, h]
    · right
      rw [nv, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 (norm_pos_iff.2 h)), inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- 定理 40.1 的证明：`gs e k` 属于 `nv e k` 张成的子空间。 -/
theorem gs_mem_span_nv (e : ℕ → H) (k : ℕ) : gs e k ∈ Submodule.span ℂ {nv e k} := by
  by_cases h : gs e k = 0
  · rw [h]
    exact Submodule.zero_mem _
  refine Submodule.mem_span_singleton.2 ⟨((‖gs e k‖ : ℝ) : ℂ), ?_⟩
  rw [nv, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h)]
  simp

/-! ## 投影与 Bessel 等式 -/

section Proj

variable {w : ℕ → H}

/-- 定理 40.1 的证明：正文的 `S_n x = ∑_{k<n} ⟨x, w_k⟩ w_k`。 -/
noncomputable def proj (w : ℕ → H) (n : ℕ) (x : H) : H :=
  ∑ k ∈ range n, inner ℂ (w k) x • w k

/-- 定理 40.1 的证明：`⟨x, w_k⟩ ⟨w_k, w_k⟩ = ⟨x, w_k⟩`。 -/
theorem OrthoOrZero.inner_mul_self (hw : OrthoOrZero w) (k : ℕ) (x : H) :
    inner ℂ (w k) x * inner ℂ (w k) (w k) = inner ℂ (w k) x := by
  rcases hw.2 k with h | h
  · simp [h]
  · rw [inner_self_eq_norm_sq_to_K, h]
    simp

/-- 定理 40.1 的证明：`⟨S_n x, w_k⟩ = ⟨x, w_k⟩`（`k < n`），即 `x - S_n x` 与 `w_k` 正交。 -/
theorem OrthoOrZero.inner_proj (hw : OrthoOrZero w) {k n : ℕ} (hk : k < n) (x : H) :
    inner ℂ (w k) (proj w n x) = inner ℂ (w k) x := by
  rw [proj, inner_sum, Finset.sum_eq_single_of_mem k (mem_range.2 hk)]
  · rw [inner_smul_right, hw.inner_mul_self]
  · intro i _ hik
    rw [inner_smul_right, hw.1 k i (Ne.symm hik), mul_zero]

/-- 定理 40.1 的证明：`x - S_n x` 与 `w_0, …, w_{n-1}` 张成的子空间正交。 -/
theorem OrthoOrZero.inner_sub_proj_of_mem (hw : OrthoOrZero w) {n : ℕ} (x : H) {z : H}
    (hz : z ∈ Submodule.span ℂ (w '' ↑(range n))) : inner ℂ z (x - proj w n x) = 0 := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, hk, rfl⟩ := hy
    rw [inner_sub_right, hw.inner_proj (mem_range.1 hk), sub_self]
  | zero => simp
  | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
  | smul c y _ hy => rw [inner_smul_left, hy, mul_zero]

/-- 定理 40.1 的证明：`S_n x` 属于 `w_0, …, w_{n-1}` 张成的子空间。 -/
theorem proj_mem_span (n : ℕ) (x : H) : proj w n x ∈ Submodule.span ℂ (w '' ↑(range n)) :=
  Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)

/-- 定理 40.1 的证明：勾股定理，`⟨a, b⟩ = 0` 时 `‖a + b‖² = ‖a‖² + ‖b‖²`。 -/
theorem norm_add_sq_of_inner_eq_zero {a b : H} (h : inner ℂ a b = 0) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [@norm_add_sq ℂ, h]
  simp

/-- 定理 40.1 的证明：`‖S_n x‖² = ∑_{k<n} |⟨x, w_k⟩|²`。 -/
theorem OrthoOrZero.norm_proj_sq (hw : OrthoOrZero w) (n : ℕ) (x : H) :
    ‖proj w n x‖ ^ 2 = ∑ k ∈ range n, ‖inner ℂ (w k) x‖ ^ 2 := by
  have h : (‖proj w n x‖ ^ 2 : ℝ) = RCLike.re (inner ℂ (proj w n x) (proj w n x)) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h]
  conv_lhs => rw [show inner ℂ (proj w n x) (proj w n x) =
    ∑ k ∈ range n, conj (inner ℂ (w k) x) * inner ℂ (w k) (proj w n x) by
      rw [proj, sum_inner]
      simp only [inner_smul_left]]
  rw [Finset.sum_congr rfl fun k hk => by rw [hw.inner_proj (mem_range.1 hk)], map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, RCLike.mul_conj]
  norm_cast

/-- 定理 40.1 的证明：`‖x‖² = ‖x - S_n x‖² + ∑_{k<n} |⟨x, w_k⟩|²`。 -/
theorem OrthoOrZero.norm_sq_eq_proj (hw : OrthoOrZero w) (n : ℕ) (x : H) :
    ‖x‖ ^ 2 = ‖x - proj w n x‖ ^ 2 + ∑ k ∈ range n, ‖inner ℂ (w k) x‖ ^ 2 := by
  have hx : x = (x - proj w n x) + proj w n x := by abel
  have h0 : inner ℂ (x - proj w n x) (proj w n x) = 0 :=
    inner_eq_zero_symm.1 (hw.inner_sub_proj_of_mem x (proj_mem_span n x))
  conv_lhs => rw [hx]
  rw [norm_add_sq_of_inner_eq_zero h0, hw.norm_proj_sq]

/-- 定理 40.1 的证明：`z` 是 `w_0, …, w_{n-1}` 的线性组合，则 `‖x - S_n x‖ ≤ ‖x - z‖`。 -/
theorem OrthoOrZero.norm_sub_proj_le (hw : OrthoOrZero w) {n : ℕ} (x : H) {z : H}
    (hz : z ∈ Submodule.span ℂ (w '' ↑(range n))) : ‖x - proj w n x‖ ≤ ‖x - z‖ := by
  have hd : proj w n x - z ∈ Submodule.span ℂ (w '' ↑(range n)) :=
    Submodule.sub_mem _ (proj_mem_span n x) hz
  have h0 : inner ℂ (x - proj w n x) (proj w n x - z) = 0 :=
    inner_eq_zero_symm.1 (hw.inner_sub_proj_of_mem x hd)
  have he : x - z = (x - proj w n x) + (proj w n x - z) := by abel
  have : ‖x - proj w n x‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    rw [he, norm_add_sq_of_inner_eq_zero h0]
    nlinarith [sq_nonneg ‖proj w n x - z‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) this

end Proj

/-! ## 沿稠密序列：`S_n x → x`，Parseval 等式，无穷多个基向量 -/

section Dense

variable {e : ℕ → H}

/-- 定理 40.1 的证明：`e k` 是 `nv e 0, …, nv e k` 的线性组合。 -/
theorem e_mem_span_nv (e : ℕ → H) (k : ℕ) :
    e k ∈ Submodule.span ℂ (nv e '' ↑(range (k + 1))) := by
  refine (Submodule.span_le.2 ?_) (e_mem_span_gs e k)
  rintro _ ⟨i, hi, rfl⟩
  have hsub : ({nv e i} : Set H) ⊆ nv e '' ↑(range (k + 1)) :=
    Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ hi)
  exact Submodule.span_mono hsub (gs_mem_span_nv e i)

/-- 定理 40.1 的证明：`e` 的值域稠密，则对每个 `x`，`S_n x → x`。给定 `ε`，取 `‖x - e j‖ < ε`，
`n > j` 时 `e j` 是 `nv e 0, …, nv e (n-1)` 的线性组合，所以 `‖x - S_n x‖ ≤ ‖x - e j‖ < ε`。 -/
theorem tendsto_proj (he : DenseRange e) (x : H) :
    Tendsto (fun n => proj (nv e) n x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.1 he x ε hε
  refine ⟨j + 1, fun n hn => ?_⟩
  have hz : e j ∈ Submodule.span ℂ (nv e '' ↑(range n)) :=
    Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 (Finset.range_subset_range.2 hn)))
      (e_mem_span_nv e j)
  rw [dist_comm, dist_eq_norm]
  calc ‖x - proj (nv e) n x‖ ≤ ‖x - e j‖ := (nv_orthoOrZero e).norm_sub_proj_le x hz
    _ < ε := by rwa [← dist_eq_norm]

/-- 定理 40.1 的证明：Parseval 等式 `‖x‖² = ∑_k |⟨x, nv e k⟩|²`。 -/
theorem hasSum_inner_nv (he : DenseRange e) (x : H) :
    HasSum (fun k => ‖inner ℂ (nv e k) x‖ ^ 2) (‖x‖ ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have h0 : Tendsto (fun n => ‖x - proj (nv e) n x‖) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := x)).sub (tendsto_proj he x)).norm
    simpa using this
  have h2 : Tendsto (fun n => ‖x‖ ^ 2 - ‖x - proj (nv e) n x‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
    have := (tendsto_const_nhds (x := ‖x‖ ^ 2)).sub (h0.pow 2)
    simpa using this
  refine h2.congr fun n => ?_
  rw [(nv_orthoOrZero e).norm_sq_eq_proj n x]
  ring

/-- 定理 40.1 的证明：`H` 无穷维，则非零的 `nv e k` 有无穷多个。否则它们都在前 `m` 项中，
`n ≥ m` 时 `S_n x = S_m x`，由 `S_n x → x` 得 `x = S_m x`，`H` 由 `m` 个向量张成，其中没有
`m + 1` 个线性无关的向量。 -/
theorem infinite_nv_ne_zero (he : DenseRange e)
    (hinf : ∀ n : ℕ, ∃ v : Fin n → H, LinearIndependent ℂ v) :
    {k | nv e k ≠ 0}.Infinite := by
  classical
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  set m := M + 1
  have hzero : ∀ k, m ≤ k → nv e k = 0 := by
    intro k hk
    by_contra h
    have := hM h
    omega
  -- `n ≥ m` 时 `S_n x = S_m x`。
  have hconst : ∀ x, ∀ n, m ≤ n → proj (nv e) n x = proj (nv e) m x := by
    intro x n hn
    refine (Finset.sum_subset (Finset.range_subset_range.2 hn) fun k hk hkm => ?_).symm
    rw [hzero k (by simpa using hkm), smul_zero]
  have hspan : ∀ x : H, x ∈ Submodule.span ℂ (↑((range m).image (nv e)) : Set H) := by
    intro x
    have hx : proj (nv e) m x = x :=
      tendsto_nhds_unique (tendsto_atTop_of_eventually_const (i₀ := m) fun n hn => hconst x n hn)
        (tendsto_proj he x)
    rw [← hx, Finset.coe_image]
    exact proj_mem_span m x
  obtain ⟨v, hv⟩ := hinf (m + 1)
  have hle := linearIndependent_le_span' v hv (↑((range m).image (nv e)) : Set H)
    (fun _ ⟨i, hi⟩ => hi ▸ hspan (v i))
  rw [Cardinal.mk_fin] at hle
  have hcard : Fintype.card (↑(↑((range m).image (nv e)) : Set H)) ≤ m := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
    exact (Finset.card_image_le).trans (by simp)
  have := hle.trans (Nat.cast_le.2 hcard)
  norm_cast at this
  omega

end Dense

/-! ## 排成一列的规范正交基 -/

section Basis

variable {e : ℕ → H}

/-- 定理 40.1 的证明：`u j` 是第 `j` 个非零的 `nv e k`。 -/
noncomputable def onb (e : ℕ → H) (j : ℕ) : H := nv e (Nat.nth (fun k => nv e k ≠ 0) j)

/-- 定理 40.1 的证明：`u` 是规范正交的序列。 -/
theorem orthonormal_onb (hinf : {k | nv e k ≠ 0}.Infinite) : Orthonormal ℂ (onb e) := by
  refine ⟨fun j => ?_, fun i j hij => ?_⟩
  · have h : nv e (Nat.nth (fun k => nv e k ≠ 0) j) ≠ 0 := Nat.nth_mem_of_infinite hinf j
    exact ((nv_orthoOrZero e).2 _).resolve_left h
  · exact (nv_orthoOrZero e).1 _ _ fun h => hij (Nat.nth_injective hinf h)

/-- 定理 40.1 的证明：每个 `nv e k` 是 `0` 或某个 `u j`。 -/
theorem nv_mem_insert_range (hinf : {k | nv e k ≠ 0}.Infinite) (k : ℕ) :
    nv e k ∈ insert 0 (Set.range (onb e)) := by
  by_cases h : nv e k = 0
  · exact Or.inl h
  · right
    have : k ∈ Set.range (Nat.nth fun k => nv e k ≠ 0) := by
      rw [Nat.range_nth_of_infinite hinf]
      exact h
    obtain ⟨j, hj⟩ := this
    exact ⟨j, by rw [onb, hj]⟩

/-- 定理 40.1 的证明：`u` 的有限线性组合在 `H` 中稠密。 -/
theorem dense_span_onb (he : DenseRange e) (hinf : {k | nv e k ≠ 0}.Infinite) :
    Dense (Submodule.span ℂ (Set.range (onb e)) : Set H) := by
  refine he.mono ?_
  rintro _ ⟨k, rfl⟩
  have h1 := e_mem_span_nv e k
  have h2 : Submodule.span ℂ (nv e '' ↑(range (k + 1))) ≤ Submodule.span ℂ (Set.range (onb e)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, _, rfl⟩
    rcases nv_mem_insert_range hinf i with h | h
    · rw [h]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span h
  exact h2 h1

/-- 定理 40.1 的证明：Parseval 等式 `‖x‖² = ∑_j |⟨x, u_j⟩|²`。 -/
theorem hasSum_inner_onb (he : DenseRange e) (hinf : {k | nv e k ≠ 0}.Infinite) (x : H) :
    HasSum (fun j => ‖inner ℂ (onb e j) x‖ ^ 2) (‖x‖ ^ 2) := by
  have h := hasSum_inner_nv he x
  refine ((Nat.nth_injective hinf).hasSum_iff (f := fun k => ‖inner ℂ (nv e k) x‖ ^ 2)
    fun k hk => ?_).2 h
  have : nv e k = 0 := by
    by_contra h'
    exact hk (by rw [Nat.range_nth_of_infinite hinf]; exact h')
  simp [this]

end Basis

/-! ## 到 `ℓ²` 的酉算子 -/

section Unitary

variable {u : ℕ → H}

/-- 定理 40.1 的证明：Parseval 等式成立时，`(⟨x, u_j⟩)_j` 属于 `ℓ²`。 -/
theorem memℓp_inner (hP : ∀ x, HasSum (fun j => ‖inner ℂ (u j) x‖ ^ 2) (‖x‖ ^ 2)) (x : H) :
    Memℓp (fun j => inner ℂ (u j) x) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa [Real.rpow_two] using (hP x).summable

/-- 定理 40.1 的证明：`U x = (⟨x, u_j⟩)_j`，从 `H` 到 `ℓ²` 的线性映射。 -/
noncomputable def coeffMap (hP : ∀ x, HasSum (fun j => ‖inner ℂ (u j) x‖ ^ 2) (‖x‖ ^ 2)) :
    H →ₗ[ℂ] ℓ²(ℕ, ℂ) where
  toFun x := ⟨fun j => inner ℂ (u j) x, memℓp_inner hP x⟩
  map_add' x y := by
    ext j
    simp only [inner_add_right]
    rfl
  map_smul' c x := by
    ext j
    simp only [inner_smul_right]
    rfl

/-- 定理 40.1 的证明：`‖U x‖ = ‖x‖`。 -/
theorem norm_coeffMap (hP : ∀ x, HasSum (fun j => ‖inner ℂ (u j) x‖ ^ 2) (‖x‖ ^ 2)) (x : H) :
    ‖coeffMap hP x‖ = ‖x‖ := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (coeffMap hP x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  have h2 : ‖coeffMap hP x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [h, ← (hP x).tsum_eq]
    rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- 定理 40.1 的证明：`‖∑_{j ∈ t} c_j u_j‖² = ∑_{j ∈ t} |c_j|²`。 -/
theorem norm_sum_sq (hu : Orthonormal ℂ u) (c : ℕ → ℂ) (t : Finset ℕ) :
    ‖∑ j ∈ t, c j • u j‖ ^ 2 = ∑ j ∈ t, ‖c j‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hu.inner_sum c c t, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.conj_mul]
  norm_cast

/-- 定理 40.1 的证明：`U` 是满射。设 `c ∈ ℓ²`，`m < n` 时 `‖∑_{m ≤ j < n} c_j u_j‖² = ∑_{m ≤ j < n} |c_j|²`，
所以部分和是 Cauchy 序列，收敛到某个 `x`；内积对每个变元连续，`⟨x, u_k⟩ = c_k`。 -/
theorem coeffMap_surjective (hcomp : AC.Ch22.IsSeqComplete H) (hu : Orthonormal ℂ u)
    (hP : ∀ x, HasSum (fun j => ‖inner ℂ (u j) x‖ ^ 2) (‖x‖ ^ 2)) :
    Function.Surjective (coeffMap hP) := by
  intro c
  let s : ℕ → H := fun n => ∑ j ∈ range n, c j • u j
  -- `a n = ∑_{j<n} |c_j|²` 收敛。
  have hc : Summable fun j => ‖c j‖ ^ 2 := by
    have := (lp.memℓp c)
    rw [memℓp_gen_iff (by norm_num)] at this
    simpa [Real.rpow_two] using this
  let a : ℕ → ℝ := fun n => ∑ j ∈ range n, ‖c j‖ ^ 2
  have ha : CauchySeq a := hc.hasSum.tendsto_sum_nat.cauchySeq
  -- `m ≤ n` 时 `‖s n - s m‖² = a n - a m`。
  have hdist : ∀ m n, m ≤ n → dist (s n) (s m) ^ 2 = dist (a n) (a m) := by
    intro m n hmn
    have hsub : s n - s m = ∑ j ∈ Finset.Ico m n, c j • u j := by
      simp only [s]
      rw [Finset.sum_Ico_eq_sub _ hmn]
    have hasub : a n - a m = ∑ j ∈ Finset.Ico m n, ‖c j‖ ^ 2 := by
      simp only [a]
      rw [Finset.sum_Ico_eq_sub _ hmn]
    rw [dist_eq_norm, hsub, norm_sum_sq hu, Real.dist_eq, hasub,
      abs_of_nonneg (Finset.sum_nonneg fun j _ => by positivity)]
  have hs : CauchySeq s := by
    rw [Metric.cauchySeq_iff'] at ha ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := ha (ε ^ 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hdist N n hn
    have h2 := hN n hn
    rw [← h1] at h2
    exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 h2
  -- 部分和收敛到某个 `x`，这里用到 `H` 的完备性。
  obtain ⟨x, hx⟩ := hcomp s hs
  refine ⟨x, ?_⟩
  ext k
  show inner ℂ (u k) x = c k
  have h1 : Tendsto (fun n => inner ℂ (u k) (s n)) atTop (𝓝 (inner ℂ (u k) x)) :=
    tendsto_const_nhds.inner hx
  have h2 : Tendsto (fun n => inner ℂ (u k) (s n)) atTop (𝓝 (c k)) := by
    refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn => ?_
    exact hu.inner_right_sum c (mem_range.2 (by omega))
  exact tendsto_nhds_unique h1 h2

/-- 定理 40.1 的证明：`u` 规范正交，Parseval 等式成立，`H` 完备，则 `U x = (⟨x, u_j⟩)_j` 是从 `H`
到 `ℓ²` 的酉算子。 -/
theorem exists_unitary_of_parseval (hcomp : AC.Ch22.IsSeqComplete H) (hu : Orthonormal ℂ u)
    (hP : ∀ x, HasSum (fun j => ‖inner ℂ (u j) x‖ ^ 2) (‖x‖ ^ 2)) :
    ∃ U : H ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ), ∀ x j, U x j = inner ℂ (u j) x :=
  ⟨LinearIsometryEquiv.ofSurjective ⟨coeffMap hP, norm_coeffMap hP⟩
    (coeffMap_surjective hcomp hu hP), fun _ _ => rfl⟩

end Unitary

/-! ## 定理 40.1 -/

/-- 定理 40.1：设 `H` 是无穷维的可分复 Hilbert 空间，则 `H` 有一个排成一列的规范正交基
`u 0, u 1, …`（两两正交的单位向量，有限线性组合稠密），并且 `U x = (⟨x, u_j⟩)_j` 是从 `H` 到
`ℓ²(ℕ, ℂ)` 的酉算子：保持范数和内积的线性双射。 -/
theorem exists_orthonormal_unitary [TopologicalSpace.SeparableSpace H]
    (hcomp : AC.Ch22.IsSeqComplete H) (hinf : ∀ n : ℕ, ∃ v : Fin n → H, LinearIndependent ℂ v) :
    ∃ u : ℕ → H, Orthonormal ℂ u ∧ Dense (Submodule.span ℂ (Set.range u) : Set H) ∧
      ∃ U : H ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ), (∀ x j, U x j = inner ℂ (u j) x) ∧
        ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y := by
  -- 取 `e : ℕ → H`，值域稠密，这是一次存在量词消去。
  have : Nonempty H := ⟨0⟩
  obtain ⟨e, he⟩ := TopologicalSpace.exists_dense_seq H
  have hI := infinite_nv_ne_zero he hinf
  obtain ⟨U, hU⟩ := exists_unitary_of_parseval hcomp (orthonormal_onb hI) (hasSum_inner_onb he hI)
  exact ⟨onb e, orthonormal_onb hI, dense_span_onb he hI, U, hU, U.inner_map_map⟩

end AC.Ch40
