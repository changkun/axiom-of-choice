import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import AC.Defs
import AC.Sec06.Topology
import AC.Ch09.ClosedGraph

/-!
# Baire 性质与线性算子的自动连续性（22.5 节，定理 22.5）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 贫集和 Baire 性质是第 0.6 节的 `AC.Sec06.IsMeagerSet` 和 `AC.Sec06.HasBaireProperty`，对任意
  拓扑空间定义。无处稠密是 Mathlib 的 `IsNowhereDense`（闭包的内部为空）。
* `{0,1}^ℕ` 写成带乘积拓扑的 `ℕ → Bool`，`ℕ` 的子集 `K` 对应它的特征函数
  `fun n => decide (n ∈ K)`。基本开集 `N_s` 是 Mathlib 的 `PiNat.cylinder χ l`：前 `l` 个坐标
  与 `χ` 相同的点。22.5 节的条件写成 `CantorBaire`。
* `{0,1}^ℕ` 的非空开集不是贫集，由第 0.6 节的定理 0.6.5（`AC.Sec06.baire_of_separable`）得到；
  度量是 Mathlib 的 `PiNat.metricSpaceOfDiscreteUniformity`，即第 0.6 节的 `2^{-n}` 度量。
* 可数多个贫集的并是贫集，用可数选择公理为每个贫集取一列无处稠密的集合
  （第 0.6 节的 `AC.Sec06.isMeagerSet_iUnion_of_countableChoice`）。
* 定理 22.5 按正文的证明：`v χ` 是级数 `∑_{n ∈ K} x n` 的和（Mathlib 的 `tsum`），`E m` 是
  `‖T v_K‖ ≤ m` 的 `K`，`flipAt n` 翻转第 `n` 个坐标。假设是 `X` 所在那一层的可数选择公理，
  由它得到第 `0` 层的可数选择公理（`AC.Ch09.countableChoice_of_max`）。

在 `AC` 中，由 Lean 内置的选择公理，`CantorBaire` 不成立，所以以它为假设的定理在 `AC` 中
可以由假设的否定直接得到；这里的证明不走这条路，假设用在正文用它的地方。
-/

namespace AC.Ch22

universe u v

open Set Filter Topology
open AC.Sec06 (IsMeagerSet HasBaireProperty isMeagerSet_iUnion_of_countableChoice)

/-! ### `{0,1}^ℕ` -/

/-- 22.5 节的条件：`{0,1}^ℕ` 的每个子集都有 Baire 性质。 -/
def CantorBaire : Prop := ∀ E : Set (ℕ → Bool), HasBaireProperty E

/-- 定理 22.5 的证明所用：由可分完备度量空间的 Baire 纲定理（定理 0.6.5），`{0,1}^ℕ` 的非空
开集不是贫集。 -/
theorem not_isMeagerSet_of_isOpen {U : Set (ℕ → Bool)} (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ IsMeagerSet U := by
  rintro ⟨N, hN, rfl⟩
  -- 第 0.6 节的度量 `d(x, y) = 2^{-n}` 给出乘积拓扑，`{0,1}^ℕ` 是可分的完备度量空间。
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpaceOfDiscreteUniformity fun _ => rfl
  -- `X \ cl N k` 是稠密开集。
  have hV : ∀ k, IsOpen (closure (N k))ᶜ := fun k => isClosed_closure.isOpen_compl
  have hD : ∀ k, Dense (closure (N k))ᶜ := fun k => interior_eq_empty_iff_dense_compl.1 (hN k)
  obtain ⟨x, hxU, hx⟩ := (AC.Sec06.baire_of_separable _ hV hD).inter_open_nonempty _ hU hne
  obtain ⟨k, hk⟩ := mem_iUnion.1 hxU
  exact mem_iInter.1 hx k (subset_closure hk)

/-- 定理 22.5 的证明所用：包含 `χ` 的开集包含某个基本开集 `N_s`，即前 `l` 个坐标与 `χ` 相同的
点组成的集合。 -/
theorem exists_cylinder_subset {U : Set (ℕ → Bool)} (hU : IsOpen U) {χ : ℕ → Bool} (hχ : χ ∈ U) :
    ∃ l, PiNat.cylinder χ l ⊆ U := by
  obtain ⟨w, ⟨y, l, rfl⟩, hχw, hwU⟩ :=
    (PiNat.isTopologicalBasis_cylinders fun _ : ℕ => Bool).exists_subset_of_mem_open hχ hU
  exact ⟨l, by rw [PiNat.mem_cylinder_iff_eq.1 hχw]; exact hwU⟩

/-- 定理 22.5 的证明：翻转第 `n` 个坐标，即把 `K` 换成 `K \ {n}` 或 `K ∪ {n}`。 -/
def flipAt (n : ℕ) (χ : ℕ → Bool) : ℕ → Bool := fun i => if i = n then !χ i else χ i

/-- 定理 22.5 的证明：翻转两次是恒等函数。 -/
theorem flipAt_flipAt (n : ℕ) (χ : ℕ → Bool) : flipAt n (flipAt n χ) = χ := by
  funext i
  by_cases h : i = n <;> simp [flipAt, h]

/-- 定理 22.5 的证明：翻转是连续的。 -/
theorem continuous_flipAt (n : ℕ) : Continuous (flipAt n) := by
  refine continuous_pi fun i => ?_
  by_cases h : i = n
  · simp only [flipAt, h, ↓reduceIte]
    exact (continuous_of_discreteTopology (f := not)).comp (continuous_apply n)
  · simp only [flipAt, h, ↓reduceIte]
    exact continuous_apply i

/-- 定理 22.5 的证明：翻转第 `n` 个坐标是 `{0,1}^ℕ` 到自身的同胚。 -/
def flipHomeomorph (n : ℕ) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun := flipAt n
  invFun := flipAt n
  left_inv := flipAt_flipAt n
  right_inv := flipAt_flipAt n
  continuous_toFun := continuous_flipAt n
  continuous_invFun := continuous_flipAt n

/-- 定理 22.5 的证明：`n ≥ l` 时翻转第 `n` 个坐标把 `N_s` 映到 `N_s`。 -/
theorem flipAt_mem_cylinder {n l : ℕ} (hnl : l ≤ n) {χ₀ χ : ℕ → Bool}
    (hχ : χ ∈ PiNat.cylinder χ₀ l) : flipAt n χ ∈ PiNat.cylinder χ₀ l := by
  intro i hi
  have : i ≠ n := by omega
  simp only [flipAt, this, ↓reduceIte]
  exact hχ i hi

/-! ### 定理 22.5 -/

/-- 定理 22.5：设可数选择公理成立，`{0,1}^ℕ` 的每个子集都有 Baire 性质，则从 Banach 空间 `X`
到赋范空间 `Y` 的每个线性算子 `T` 都是有界线性算子。 -/
theorem bounded_of_cantorBaire {𝕜 : Type*} [RCLike 𝕜] (hCC : CountableChoice.{u})
    (hBP : CantorBaire) {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →ₗ[𝕜] Y) :
    ∃ c : ℝ, ∀ x, ‖T x‖ ≤ c * ‖x‖ := by
  classical
  by_contra hunb
  push Not at hunb
  -- 可数选择公理的第一次使用：取一列 `x n`，`‖x n‖ ≤ 2^{-n}`，`‖T (x n)‖ > n`。
  obtain ⟨xs, hxs⟩ := hCC (fun n : ℕ => {x : X | ‖x‖ ≤ (1 / 2) ^ n ∧ (n : ℝ) < ‖T x‖}) fun n => by
    -- `T` 不是有界的：有 `x` 使 `‖T x‖ > n 2^n ‖x‖`，把它缩放到范数 `2^{-n}`。
    obtain ⟨x, hx⟩ := hunb ((n : ℝ) * 2 ^ n)
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hc : 0 < (1 / 2 : ℝ) ^ n / ‖x‖ := by positivity
    refine ⟨((((1 / 2 : ℝ) ^ n / ‖x‖ : ℝ)) : 𝕜) • x, ?_, ?_⟩
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hc, div_mul_cancel₀ _ hxpos.ne']
    · rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hc]
      have h1 : (n : ℝ) = (1 / 2 : ℝ) ^ n / ‖x‖ * ((n : ℝ) * 2 ^ n * ‖x‖) := by
        field_simp
        rw [mul_assoc, ← mul_pow]
        norm_num
      rw [h1]
      exact mul_lt_mul_of_pos_left hx hc
  -- `v χ = ∑_{n ∈ K} x n`：`∑ ‖x n‖ ≤ 2`，`X` 完备，级数收敛。
  have hsum : ∀ χ : ℕ → Bool, Summable fun i => if χ i then xs i else 0 := fun χ =>
    Summable.of_norm_bounded summable_geometric_two fun i => by
      split_ifs
      · exact (hxs i).1
      · simp
  let v : (ℕ → Bool) → X := fun χ => ∑' i, if χ i then xs i else 0
  -- `n ∉ K` 时 `v_{K ∪ {n}} = v_K + x n`。
  have hv_flip : ∀ χ n, χ n = false → v (flipAt n χ) = v χ + xs n := by
    intro χ n hχ
    have hfun : (fun i => if flipAt n χ i then xs i else 0) =
        fun i => (if χ i then xs i else 0) + (if i = n then xs n else 0) := by
      funext i
      by_cases h : i = n
      · subst h
        simp [flipAt, hχ]
      · simp [flipAt, h]
    show (∑' i, if flipAt n χ i then xs i else 0) = _
    rw [hfun, (hsum χ).tsum_add (hasSum_ite_eq n (xs n)).summable, tsum_ite_eq]
  -- `E m = {K : ‖T v_K‖ ≤ m}`，它们的并是全体子集。
  let E : ℕ → Set (ℕ → Bool) := fun m => {χ | ‖T (v χ)‖ ≤ m}
  have hEcover : ⋃ m, E m = univ :=
    eq_univ_of_forall fun χ => mem_iUnion.2
      ⟨⌈‖T (v χ)‖⌉₊, show ‖T (v χ)‖ ≤ ((⌈‖T (v χ)‖⌉₊ : ℕ) : ℝ) from Nat.le_ceil _⟩
  -- 可数选择公理的第二次使用（经过第 `0` 层）：可数多个贫集的并是贫集；`{0,1}^ℕ` 不是贫集。
  -- 所以有 `m` 使 `E m` 不是贫集。
  have hCC0 : CountableChoice.{0} := AC.Ch09.countableChoice_of_max.{0, u} hCC
  obtain ⟨m, hm⟩ : ∃ m, ¬ IsMeagerSet (E m) := by
    by_contra h
    push Not at h
    have hU := isMeagerSet_iUnion_of_countableChoice hCC0 E h
    rw [hEcover] at hU
    exact not_isMeagerSet_of_isOpen isOpen_univ ⟨fun _ => false, trivial⟩ hU
  -- 由条件，`E m` 有 Baire 性质：有开集 `U` 使 `(E m \ U) ∪ (U \ E m)` 是贫集。
  obtain ⟨U, hUo, hUm⟩ := hBP (E m)
  -- `U` 非空，否则 `E m` 是贫集。
  obtain ⟨χ₀, hχ₀⟩ : U.Nonempty := by
    rcases U.eq_empty_or_nonempty with rfl | h
    · exact absurd (by simpa using hUm) hm
    · exact h
  -- 取 `U` 包含的一个基本开集 `S = N_s`，`s` 的长度为 `l`；`S \ E m ⊆ U \ E m` 是贫集。
  obtain ⟨l, hl⟩ := exists_cylinder_subset hUo hχ₀
  set S := PiNat.cylinder χ₀ l with hS_def
  have hSm : IsMeagerSet (S \ E m) := hUm.subset fun χ hχ => Or.inr ⟨hl hχ.1, hχ.2⟩
  -- 取 `n = l + 2m + 1`，`n ≥ l`，`n > 2m`；`σ` 翻转第 `n` 个坐标。
  set n := l + 2 * m + 1 with hn_def
  let σ := flipHomeomorph n
  have hσ : ∀ χ, σ χ = flipAt n χ := fun _ => rfl
  -- `Z = (S \ E m) ∪ σ[S \ E m]` 是贫集，`S` 不是贫集，所以有 `K ∈ S \ Z`。
  have hZ : IsMeagerSet ((S \ E m) ∪ σ '' (S \ E m)) := hSm.union (hSm.image_homeomorph σ)
  obtain ⟨χ, hχS, hχZ⟩ : ∃ χ ∈ S, χ ∉ (S \ E m) ∪ σ '' (S \ E m) := by
    by_contra h
    push Not at h
    exact not_isMeagerSet_of_isOpen (PiNat.isOpen_cylinder _ χ₀ l)
      ⟨χ₀, PiNat.self_mem_cylinder χ₀ l⟩ (hZ.subset h)
  -- `K ∉ S \ E m`，所以 `K ∈ E m`。
  have hχE : χ ∈ E m := by
    by_contra h
    exact hχZ (Or.inl ⟨hχS, h⟩)
  -- `σ(K) ∈ S`；如果 `σ(K) ∉ E m`，那么 `K = σ(σ(K)) ∈ σ[S \ E m]`，矛盾。
  have hσχE : flipAt n χ ∈ E m := by
    by_contra h
    refine hχZ (Or.inr ⟨flipAt n χ, ⟨flipAt_mem_cylinder (by omega) hχS, h⟩, ?_⟩)
    rw [hσ, flipAt_flipAt]
  -- `K` 与 `σ(K)` 恰有一个不含 `n`，记它为 `K'`；`K'` 和 `K' ∪ {n}` 都属于 `E m`。
  obtain ⟨χ', hχ'n, hχ'E, hσχ'E⟩ : ∃ χ', χ' n = false ∧ χ' ∈ E m ∧ flipAt n χ' ∈ E m := by
    cases hc : χ n
    · exact ⟨χ, hc, hχE, hσχE⟩
    · exact ⟨flipAt n χ, by simp [flipAt, hc], hσχE, by rw [flipAt_flipAt]; exact hχE⟩
  -- `T x n = T v_{K' ∪ {n}} - T v_{K'}`，所以 `‖T x n‖ ≤ 2m < n`，与 `‖T x n‖ > n` 矛盾。
  have hTx : T (xs n) = T (v (flipAt n χ')) - T (v χ') := by
    rw [hv_flip χ' n hχ'n, map_add]
    abel
  have hle : ‖T (xs n)‖ ≤ 2 * m := by
    rw [hTx]
    calc ‖T (v (flipAt n χ')) - T (v χ')‖ ≤ ‖T (v (flipAt n χ'))‖ + ‖T (v χ')‖ := norm_sub_le _ _
      _ ≤ m + m := add_le_add hσχ'E hχ'E
      _ = 2 * m := by ring
  have hlt := (hxs n).2
  have hn : (2 * m : ℝ) < n := by
    rw [hn_def]
    push_cast
    linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  linarith

end AC.Ch22
