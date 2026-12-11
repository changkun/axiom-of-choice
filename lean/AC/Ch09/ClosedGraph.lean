import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Group.Quotient
import AC.Sec06.Topology
import AC.Defs

/-!
# 闭图像定理与开映射定理只用可数选择公理（定理 9.7、9.6）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

标量域是 `ℝ` 或 `ℂ`，写成 `RCLike 𝕜`；Banach 空间是带 `CompleteSpace` 的赋范空间；
线性算子 `T` 的图像是 Mathlib 的 `T.graph`。`X × Y` 带 Mathlib 的范数 `max ‖x‖ ‖y‖`，
它与正文的 `‖x‖ + ‖y‖` 给出同一个拓扑，图像是否为闭集不受影响。

* 定理 9.7：可数选择公理是显式假设，证明按正文定理 9.7 之后的第二个证明，用到两次假设：
  取一列 `x n`，以及在可分的子空间中为每对 `(i, j)` 取一个 `a i j`。可分空间上的 Baire 纲定理
  引用第 0.6 节的 `AC.Sec06.baire_of_separable`（定理 0.6.5）。与正文有四处小的不同：
  有内点的 `cl A_m` 由存在量词消去取出，不取最小的 `m`；正文在 `2^{-k}` 中取最小的 `k`，
  这里精度直接取 `r 2^{-(j+2)}`，所以只取 `a i j`，不取三元组；正文的部分和 `∑_{j<J} a j`
  在这里写成 `x - ρ J`；`X₀` 的可分性和稠密序列由 Mathlib 的 `IsSeparable.span` 和
  `TopologicalSpace.exists_dense_seq` 得到，标量域的可分性直接证明（`separableSpace_rclike`）。
  证明不引用 Mathlib 的闭图像定理。定理 0.6.5 的 Lean 证明是 Mathlib 的一般 Baire 纲定理。
* 定理 9.6：由定理 9.7 得到，用的是由闭图像定理推出开映射定理的通常论证，正文只引用这一推出，
  没有写出证明。把差属于 `ker T` 的点看作同一个点，`T` 成为商空间 `X ⧸ ker T` 到 `Y` 的有界
  线性双射 `T'`；`T'` 的逆的图像是闭集，由定理 9.7 有界，所以 `T'` 把开集映成开集，`T` 也是。
  商空间的完备性也由可数选择公理证明（`completeSpace_quotient_of_countableChoice`：为一列元素
  各取一个范数小的代表），不用 Mathlib 的实例。假设是 `CountableChoice.{max u v}`，由它得到
  `X` 和 `Y` 所在两层的可数选择公理（`countableChoice_of_max`）。
-/

namespace AC.Ch09

universe u v

open Set Filter Topology

variable {𝕜 : Type*} [RCLike 𝕜]

/-- 定理 9.7 的第二个证明的主要部分：设可数选择公理成立，`X` 是可分的 Banach 空间，
`Y` 是 Banach 空间，线性算子 `T : X → Y` 的图像是闭集，则 `T` 是有界线性算子。 -/
theorem bounded_of_isClosed_graph_of_separable (hCC : CountableChoice.{u})
    {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] (T : X →ₗ[𝕜] Y) (hT : IsClosed (T.graph : Set (X × Y))) :
    ∃ c : ℝ, ∀ x, ‖T x‖ ≤ c * ‖x‖ := by
  classical
  -- `d` 是一个稠密的序列。
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  -- `A c = {x : ‖T x‖ ≤ c}`，各个 `cl A_m` 的并集是 `X`。
  let A : ℝ → Set X := fun c => {x | ‖T x‖ ≤ c}
  have hcover : ∀ x : X, ∃ m : ℕ, x ∈ closure (A m) :=
    fun x => ⟨⌈‖T x‖⌉₊, subset_closure (show ‖T x‖ ≤ ((⌈‖T x‖⌉₊ : ℕ) : ℝ) from Nat.le_ceil _)⟩
  -- 各个 `cl A_m` 不能都没有内点：否则由定理 0.6.5，它们的补集的交非空，矛盾。
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (interior (closure (A m))).Nonempty := by
    by_contra h
    push Not at h
    have hU : ∀ m : ℕ, IsOpen (closure (A m))ᶜ := fun m => isClosed_closure.isOpen_compl
    have hD : ∀ m : ℕ, Dense (closure (A m))ᶜ := fun m =>
      interior_eq_empty_iff_dense_compl.1 (h m)
    obtain ⟨x, hx⟩ := (AC.Sec06.baire_of_separable _ hU hD).nonempty
    obtain ⟨k, hk⟩ := hcover x
    exact mem_iInter.1 hx k hk
  -- 取 `cl A_m` 包含的一个开球 `B(z, r)`。
  obtain ⟨z, hz⟩ := hm
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  have hball' : Metric.ball z r ⊆ closure (A m) := hball.trans interior_subset
  -- `A_c` 对称、凸：`a, b ∈ A_c` 推出 `(a - b) / 2 ∈ A_c`。
  have hhalf : ∀ c : ℝ, ∀ a ∈ A c, ∀ b ∈ A c, (((1 / 2 : ℝ)) : 𝕜) • (a - b) ∈ A c := by
    intro c a ha b hb
    have ha' : ‖T a‖ ≤ c := ha
    have hb' : ‖T b‖ ≤ c := hb
    show ‖T ((((1 / 2 : ℝ)) : 𝕜) • (a - b))‖ ≤ c
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (by norm_num), map_sub]
    linarith [norm_sub_le (T a) (T b)]
  -- 所以 `cl A_m ⊇ B(0, r)`：`u = ((z + u) - (z - u)) / 2`。
  have hball0 : Metric.ball (0 : X) r ⊆ closure (A m) := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    have h1 : z + u ∈ closure (A m) := hball' (by simpa [dist_eq_norm] using hu)
    have h2 : z - u ∈ closure (A m) := hball' (by simpa [dist_eq_norm] using hu)
    have hcont : Continuous (Function.uncurry fun a b : X => (((1 / 2 : ℝ)) : 𝕜) • (a - b)) :=
      continuous_const.smul (continuous_fst.sub continuous_snd)
    have := map_mem_closure₂ hcont h1 h2 (hhalf m)
    have e : (((1 / 2 : ℝ)) : 𝕜) • (z + u - (z - u)) = u := by
      rw [show z + u - (z - u) = (2 : 𝕜) • u by rw [two_smul]; abel, smul_smul]
      push_cast
      norm_num
    rwa [e] at this
  -- 由此 `cl A_{m 2^{-j}} ⊇ B(0, r 2^{-j})`。
  have hscale : ∀ j : ℕ, Metric.ball (0 : X) (r * (1 / 2) ^ j) ⊆ closure (A (m * (1 / 2) ^ j)) := by
    intro j u hu
    rw [mem_ball_zero_iff] at hu
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have hu' : (((2 : ℝ) ^ j : ℝ) : 𝕜) • u ∈ Metric.ball (0 : X) r := by
      rw [mem_ball_zero_iff, norm_smul, RCLike.norm_ofReal, abs_of_pos h2j]
      have : (2 : ℝ) ^ j * (r * (1 / 2) ^ j) = r := by
        rw [mul_left_comm, ← mul_pow]; norm_num
      nlinarith
    have hmaps : MapsTo (fun x : X => ((((1 / 2 : ℝ) ^ j : ℝ)) : 𝕜) • x) (A m) (A (m * (1 / 2) ^ j)) := by
      intro x hx
      have hx' : ‖T x‖ ≤ m := hx
      show ‖T (((((1 / 2 : ℝ) ^ j : ℝ)) : 𝕜) • x)‖ ≤ m * (1 / 2) ^ j
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right hx' (by positivity)
    have := map_mem_closure (continuous_const_smul _) (hball0 hu') hmaps
    have e : ((((1 / 2 : ℝ) ^ j : ℝ)) : 𝕜) • ((((2 : ℝ) ^ j : ℝ)) : 𝕜) • u = u := by
      rw [smul_smul, ← RCLike.ofReal_mul, ← mul_pow]
      norm_num
    rwa [e] at this
  -- 由可数选择公理，对每个满足 `‖d i‖ < r 2^{-j}` 的 `(i, j)`，取 `a i j ∈ A_{m 2^{-j}}`，
  -- 使 `‖a i j - d i‖ < r 2^{-(j+2)}`；这样的元素存在，因为 `d i ∈ cl A_{m 2^{-j}}`。
  obtain ⟨a', ha'⟩ := hCC (fun n : ℕ => {a : X | ‖d n.unpair.1‖ < r * (1 / 2) ^ n.unpair.2 →
      a ∈ A (m * (1 / 2) ^ n.unpair.2) ∧ ‖a - d n.unpair.1‖ < r * (1 / 2) ^ (n.unpair.2 + 2)})
    fun n => by
      by_cases hcond : ‖d n.unpair.1‖ < r * (1 / 2) ^ n.unpair.2
      · have hmem := hscale _ (mem_ball_zero_iff.2 hcond)
        obtain ⟨b, hb, hdb⟩ := Metric.mem_closure_iff.1 hmem _
          (by positivity : (0 : ℝ) < r * (1 / 2) ^ (n.unpair.2 + 2))
        exact ⟨b, fun _ => ⟨hb, by rwa [dist_comm, dist_eq_norm] at hdb⟩⟩
      · exact ⟨0, fun h => absurd h hcond⟩
  let a : ℕ → ℕ → X := fun i j => a' (Nat.pair i j)
  have ha : ∀ i j, ‖d i‖ < r * (1 / 2) ^ j →
      a i j ∈ A (m * (1 / 2) ^ j) ∧ ‖a i j - d i‖ < r * (1 / 2) ^ (j + 2) := by
    intro i j h
    have := ha' (Nat.pair i j)
    simp only [Nat.unpair_pair] at this
    exact this h
  -- 设 `‖x‖ < r`。递归地定义 `ρ 0 = x`，`ρ (j + 1) = ρ j - a i j`，`i` 是满足条件的最小的下标。
  have hbound : ∀ x : X, ‖x‖ < r → ‖T x‖ ≤ 2 * m := by
    intro x hx
    let P : ℕ → X → ℕ → Prop := fun j ρ i =>
      ‖d i‖ < r * (1 / 2) ^ j ∧ ‖d i - ρ‖ < r * (1 / 2) ^ (j + 2)
    let next : ℕ → X → X := fun j ρ => if h : ∃ i, P j ρ i then ρ - a (Nat.find h) j else ρ
    let ρ : ℕ → X := fun j => Nat.rec x (fun j ρ => next j ρ) j
    have hρ_succ : ∀ j, ρ (j + 1) = next j (ρ j) := fun j => rfl
    -- 两个开球的交包含 `ρ j`，`d` 稠密，所以满足条件的 `i` 存在。
    have hex : ∀ j, ‖ρ j‖ < r * (1 / 2) ^ j → ∃ i, P j (ρ j) i := by
      intro j hj
      obtain ⟨i, hi⟩ := hd.exists_mem_open
        ((Metric.isOpen_ball (x := (0 : X)) (ε := r * (1 / 2) ^ j)).inter
          (Metric.isOpen_ball (x := ρ j) (ε := r * (1 / 2) ^ (j + 2))))
        ⟨ρ j, mem_ball_zero_iff.2 hj, Metric.mem_ball_self (by positivity)⟩
      exact ⟨i, mem_ball_zero_iff.1 hi.1, by simpa [dist_eq_norm] using hi.2⟩
    -- 每一步：`ρ j - ρ (j + 1) = a i j ∈ A_{m 2^{-j}}`，`‖ρ (j + 1)‖ < r 2^{-(j+1)}`。
    have hstep : ∀ j, ‖ρ j‖ < r * (1 / 2) ^ j →
        ρ j - ρ (j + 1) ∈ A (m * (1 / 2) ^ j) ∧ ‖ρ (j + 1)‖ < r * (1 / 2) ^ (j + 1) := by
      intro j hj
      have h := hex j hj
      have hspec := Nat.find_spec h
      obtain ⟨haA, had⟩ := ha (Nat.find h) j hspec.1
      have hnext : ρ (j + 1) = ρ j - a (Nat.find h) j := by
        rw [hρ_succ]
        exact dite_eq_left h
      refine ⟨by rw [hnext, sub_sub_cancel]; exact haA, ?_⟩
      rw [hnext]
      calc ‖ρ j - a (Nat.find h) j‖
          ≤ ‖d (Nat.find h) - ρ j‖ + ‖a (Nat.find h) j - d (Nat.find h)‖ := by
            rw [← norm_neg (d _ - ρ j)]
            refine (norm_sub_le _ _).trans_eq' ?_
            congr 1
            abel
        _ < r * (1 / 2) ^ (j + 2) + r * (1 / 2) ^ (j + 2) := add_lt_add hspec.2 had
        _ = r * (1 / 2) ^ (j + 1) := by ring
    have hρ : ∀ j, ‖ρ j‖ < r * (1 / 2) ^ j := by
      intro j
      induction j with
      | zero =>
        show ‖x‖ < r * (1 / 2) ^ 0
        simpa using hx
      | succ j ih => exact (hstep j ih).2
    -- `s J = x - ρ J` 是部分和；`‖T (s J) - T (s (J + 1))‖ ≤ m 2^{-J}`。
    let s : ℕ → X := fun J => x - ρ J
    have hTs : ∀ J, dist (T (s J)) (T (s (J + 1))) ≤ m * (1 / 2) ^ J := by
      intro J
      rw [dist_eq_norm, ← map_sub]
      have : s J - s (J + 1) = -(ρ J - ρ (J + 1)) := by simp only [s]; abel
      rw [this, map_neg, norm_neg]
      exact (hstep J (hρ J)).1
    -- `Y` 完备，`T (s J)` 收敛到某个 `y`，`‖y‖ ≤ 2 m`。
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1 / 2 : ℝ) (m : ℝ) (by norm_num) hTs)
    have hy0 := dist_le_of_le_geometric_of_tendsto₀ (1 / 2 : ℝ) (m : ℝ) (by norm_num) hTs hy
    have hs0 : s 0 = 0 := sub_self x
    rw [hs0, map_zero, dist_zero_left] at hy0
    -- `ρ J → 0`，所以 `s J → x`。
    have hρ0 : Tendsto ρ atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun J => (hρ J).le) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul r
    have hs : Tendsto s atTop (𝓝 x) := by
      simpa [s] using (tendsto_const_nhds (x := x)).sub hρ0
    -- `(s J, T (s J))` 属于图像，收敛到 `(x, y)`；图像是闭集，所以 `T x = y`。
    have hgraph : (x, y) ∈ (T.graph : Set (X × Y)) :=
      hT.mem_of_tendsto (hs.prodMk_nhds hy)
        (Eventually.of_forall fun J => (LinearMap.mem_graph_iff _ _).2 rfl)
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff] at hgraph
    rw [← hgraph]
    have : (m : ℝ) / (1 - 1 / 2) = 2 * m := by ring
    linarith
  -- 由此 `‖x‖ ≤ 1` 时 `‖T x‖ ≤ 4 m / r`，`T` 是有界线性算子。
  refine ⟨4 * m / r, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set t : ℝ := r / (2 * ‖x‖) with ht_def
  have ht : 0 < t := by positivity
  have htx : t * ‖x‖ = r / 2 := by rw [ht_def]; field_simp
  have h1 := hbound ((t : 𝕜) • x) (by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos ht, htx]
    linarith)
  rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos ht] at h1
  have e : 2 * ‖x‖ * (t * ‖T x‖) = r * ‖T x‖ := by rw [ht_def]; field_simp
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * ‖x‖)
  rw [e] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  linarith

/-- 定理 9.7 的证明：标量域 `𝕜`（`ℝ` 或 `ℂ`）是可分的：实部和虚部都是有理数的数组成可数的
稠密子集。 -/
theorem separableSpace_rclike : TopologicalSpace.SeparableSpace 𝕜 := by
  refine ⟨⟨range fun q : ℚ × ℚ => ((q.1 : ℝ) : 𝕜) + ((q.2 : ℝ) : 𝕜) * RCLike.I,
    countable_range _, Metric.dense_iff.2 fun z r hr => ?_⟩⟩
  -- 取有理数 `a`、`b`，与 `z` 的实部、虚部相差都小于 `r / 2`。
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn
    (show RCLike.re z - r / 2 < RCLike.re z + r / 2 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn
    (show RCLike.im z - r / 2 < RCLike.im z + r / 2 by linarith)
  refine ⟨_, ?_, ⟨(a, b), rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  show ‖((a : ℝ) : 𝕜) + ((b : ℝ) : 𝕜) * RCLike.I - z‖ < r
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
    rw [RCLike.norm_I]
    split_ifs <;> norm_num
  have e : ((a : ℝ) : 𝕜) + ((b : ℝ) : 𝕜) * RCLike.I - z =
      (((a : ℝ) - RCLike.re z : ℝ) : 𝕜) + (((b : ℝ) - RCLike.im z : ℝ) : 𝕜) * RCLike.I := by
    conv_lhs => rw [← RCLike.re_add_im z]
    push_cast
    ring
  rw [e]
  calc ‖(((a : ℝ) - RCLike.re z : ℝ) : 𝕜) + (((b : ℝ) - RCLike.im z : ℝ) : 𝕜) * RCLike.I‖
      ≤ |(a : ℝ) - RCLike.re z| + |(b : ℝ) - RCLike.im z| * ‖(RCLike.I : 𝕜)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
    _ ≤ |(a : ℝ) - RCLike.re z| + |(b : ℝ) - RCLike.im z| * 1 := by gcongr
    _ < r / 2 + r / 2 * 1 := by
        gcongr
        · rw [abs_lt]; constructor <;> linarith
        · rw [abs_lt]; constructor <;> linarith
    _ = r := by ring

/-- 定理 9.7：设可数选择公理成立，`X`、`Y` 是 Banach 空间，线性算子 `T : X → Y` 的图像
是 `X × Y` 的闭集，则 `T` 是有界线性算子。按正文定理 9.7 之后的第二个证明：用可数选择公理
取一列 `x n`，化到它们张成的可分闭子空间上。 -/
theorem closedGraph_of_countableChoice (hCC : CountableChoice.{u})
    {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (T : X →ₗ[𝕜] Y) (hT : IsClosed (T.graph : Set (X × Y))) :
    ∃ c : ℝ, ∀ x, ‖T x‖ ≤ c * ‖x‖ := by
  by_contra hunb
  push Not at hunb
  -- 由可数选择公理，对每个 `n` 取 `‖x n‖ ≤ 1`，`‖T (x n)‖ > n`。
  obtain ⟨xs, hxs⟩ := hCC (fun n : ℕ => {x : X | ‖x‖ ≤ 1 ∧ (n : ℝ) < ‖T x‖}) fun n => by
    obtain ⟨x, hx⟩ := hunb n
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    refine ⟨((‖x‖⁻¹ : ℝ) : 𝕜) • x, ?_, ?_⟩
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hxpos), inv_mul_cancel₀ hxpos.ne']
    · rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hxpos),
        ← div_eq_inv_mul, lt_div_iff₀ hxpos]
      exact hx
  -- `X₀` 是各个 `x n` 张成的子空间的闭包，它是可分的 Banach 空间。
  let X₀ : Submodule 𝕜 X := (Submodule.span 𝕜 (range xs)).topologicalClosure
  have : CompleteSpace X₀ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  -- 标量域 `𝕜` 是 `ℝ` 或 `ℂ`，它是可分的。
  have : TopologicalSpace.SeparableSpace 𝕜 := separableSpace_rclike
  have : TopologicalSpace.SeparableSpace X₀ := by
    have : TopologicalSpace.IsSeparable (X₀ : Set X) := by
      rw [Submodule.topologicalClosure_coe]
      exact (countable_range xs).isSeparable.span.closure
    exact this.separableSpace
  -- `T` 在 `X₀` 上的限制 `T₀`，它的图像是闭集。
  let T₀ : X₀ →ₗ[𝕜] Y := T ∘ₗ X₀.subtype
  have hT₀ : IsClosed (T₀.graph : Set (X₀ × Y)) := by
    have : (T₀.graph : Set (X₀ × Y)) =
        (fun p : X₀ × Y => ((p.1 : X), p.2)) ⁻¹' (T.graph : Set (X × Y)) := by
      ext p
      simp [LinearMap.mem_graph_iff, T₀]
    rw [this]
    exact hT.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  -- 由上面的结论，`T` 在 `X₀` 上有界。
  obtain ⟨c, hc⟩ := bounded_of_isClosed_graph_of_separable hCC T₀ hT₀
  -- 取 `n > c`，与 `‖T (x n)‖ > n` 矛盾。
  obtain ⟨n, hn⟩ := exists_nat_gt (max c 0)
  have hmem : xs n ∈ X₀ := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
  have h1 : ‖T (xs n)‖ ≤ c * ‖xs n‖ := hc ⟨xs n, hmem⟩
  have h2 : c * ‖xs n‖ ≤ max c 0 :=
    (mul_le_mul_of_nonneg_right (le_max_left c 0) (norm_nonneg _)).trans
      (mul_le_of_le_one_right (le_max_right c 0) (hxs n).1)
  linarith [(hxs n).2]

/-- 定理 9.6 的证明：较高一层的可数选择公理推出较低一层的，把集合提升到较高的一层再选取。 -/
theorem countableChoice_of_max (hCC : CountableChoice.{max u v}) : CountableChoice.{u} := by
  intro α S hS
  obtain ⟨f, hf⟩ := hCC (fun n => ULift.down.{v} ⁻¹' S n) fun n =>
    let ⟨x, hx⟩ := hS n
    ⟨ULift.up x, hx⟩
  exact ⟨fun n => (f n).down, hf⟩

/-- 定理 9.6 的证明：设可数选择公理成立，Banach 空间对闭子空间 `N` 的商空间是完备的。
由可数选择公理为一列元素各取一个范数小的代表，代表的级数在 `X` 中收敛。 -/
theorem completeSpace_quotient_of_countableChoice (hCC : CountableChoice.{u}) {X : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] (N : Submodule 𝕜 X) :
    CompleteSpace (X ⧸ N) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2 : ℝ) ^ n)
    (fun n => by positivity) fun u hu => ?_
  -- 由可数选择公理，为每个 `k` 取 `w k`，它的类是 `u (k + 1) - u k`，`‖w k‖ < 2^{-k}`。
  obtain ⟨w, hw⟩ := hCC (fun k : ℕ => {w : X | N.mkQ w = u (k + 1) - u k ∧
      ‖w‖ < (1 / 2 : ℝ) ^ k}) fun k => by
    have h1 : ‖u (k + 1) - u k‖ < (1 / 2 : ℝ) ^ k := by
      rw [← dist_eq_norm, dist_comm]
      exact hu k k (k + 1) le_rfl (by omega)
    obtain ⟨m, hm, hm'⟩ := Submodule.Quotient.norm_mk_lt (u (k + 1) - u k) (sub_pos.2 h1)
    exact ⟨m, hm, by linarith⟩
  -- `u 0` 的一个代表 `x₀`。
  obtain ⟨x₀, hx₀⟩ := N.mkQ_surjective (u 0)
  -- `s K = x₀ + w 0 + ⋯ + w (K - 1)`，它的类是 `u K`。
  let s : ℕ → X := fun K => x₀ + ∑ k ∈ Finset.range K, w k
  have hs_succ : ∀ K, s (K + 1) = s K + w K := fun K => by
    simp only [s, Finset.sum_range_succ, add_assoc]
  have hs : ∀ K, N.mkQ (s K) = u K := by
    intro K
    induction K with
    | zero => simpa [s] using hx₀
    | succ K ih =>
      rw [hs_succ, map_add, ih, (hw K).1]
      abel
  -- `s` 是 Cauchy 序列，在 `X` 中收敛到 `x`，于是 `u K` 收敛到 `x` 的类。
  have hdist : ∀ K, dist (s K) (s (K + 1)) ≤ 1 * (1 / 2 : ℝ) ^ K := by
    intro K
    rw [hs_succ, dist_eq_norm, sub_add_cancel_left, norm_neg, one_mul]
    exact (hw K).2.le
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) hdist)
  refine ⟨N.mkQ x, ?_⟩
  have hu' : u = fun K => N.mkQ (s K) := funext fun K => (hs K).symm
  rw [hu']
  exact (N.isQuotientMap_mkQ.continuous.tendsto x).comp hx

/-- 定理 9.6：设可数选择公理成立，`X`、`Y` 是 Banach 空间，`T : X → Y` 是满射的有界线性算子，
则 `T` 把开集映成开集。由闭图像定理（定理 9.7）得到：`T` 诱导商空间 `X ⧸ ker T` 到 `Y` 的
有界线性双射，它的逆的图像是闭集，由定理 9.7 有界。 -/
theorem openMapping_of_countableChoice (hCC : CountableChoice.{max u v})
    {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (T : X →L[𝕜] Y) (hsurj : Function.Surjective T) : IsOpenMap T := by
  -- `N = ker T` 是闭子空间，`Q = X ⧸ N` 是商空间。
  let N : Submodule 𝕜 X := LinearMap.ker (T : X →ₗ[𝕜] Y)
  have : IsClosed (N : Set X) := T.isClosed_ker
  -- `T` 诱导 `T' : Q → Y`，`T' (x + N) = T x`。
  let T' : (X ⧸ N) →ₗ[𝕜] Y := N.liftQ (T : X →ₗ[𝕜] Y) le_rfl
  have hT' : (T : X → Y) = T' ∘ N.mkQ := rfl
  have hT'cont : Continuous T' := N.isQuotientMap_mkQ.continuous_iff.2 T.continuous
  -- `T'` 是双射。
  have hinj : Function.Injective T' :=
    LinearMap.ker_eq_bot.1 (N.ker_liftQ_eq_bot _ _ le_rfl)
  have hsurj' : Function.Surjective T' := fun y =>
    let ⟨x, hx⟩ := hsurj y
    ⟨N.mkQ x, hx⟩
  let e : (X ⧸ N) ≃ₗ[𝕜] Y := LinearEquiv.ofBijective T' ⟨hinj, hsurj'⟩
  have he : ∀ q, e q = T' q := fun _ => rfl
  -- `T'` 的逆 `S` 的图像是闭集：它是 `T'` 的图像交换两个坐标。
  have hS : IsClosed (((e.symm : Y →ₗ[𝕜] (X ⧸ N))).graph : Set (Y × (X ⧸ N))) := by
    have : ((e.symm : Y →ₗ[𝕜] (X ⧸ N)).graph : Set (Y × (X ⧸ N))) = {p | p.1 = T' p.2} := by
      ext p
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, LinearEquiv.coe_coe]
      show p.2 = e.symm p.1 ↔ p.1 = T' p.2
      rw [LinearEquiv.eq_symm_apply, eq_comm, he]
    rw [this]
    exact isClosed_eq continuous_fst (hT'cont.comp continuous_snd)
  -- 由定理 9.7，`S` 有界，从而连续。定理 9.7 用于从 `Y` 到 `Q` 的算子，`Q` 的完备性
  -- 也由可数选择公理证明，不用 Mathlib 的实例。
  have hQ : CompleteSpace (X ⧸ N) :=
    completeSpace_quotient_of_countableChoice (countableChoice_of_max.{u, v} hCC) N
  obtain ⟨c, hc⟩ := @closedGraph_of_countableChoice 𝕜 _ (countableChoice_of_max.{v, u} hCC)
    Y _ _ _ (X ⧸ N) _ _ hQ (e.symm : Y →ₗ[𝕜] (X ⧸ N)) hS
  have hScont : Continuous e.symm :=
    AddMonoidHomClass.continuous_of_bound (e.symm : Y →ₗ[𝕜] (X ⧸ N)) c hc
  -- 所以 `T'` 把开集映成开集，商映射也是，`T = T' ∘ mkQ` 把开集映成开集。
  have hopen : IsOpenMap T' := by
    intro U hU
    have : T' '' U = e.symm ⁻¹' U := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        show e.symm (T' q) ∈ U
        rw [← he, LinearEquiv.symm_apply_apply]
        exact hq
      · intro hy
        exact ⟨e.symm y, hy, by rw [← he, LinearEquiv.apply_symm_apply]⟩
    rw [this]
    exact hU.preimage hScont
  rw [hT']
  exact hopen.comp N.isOpenMap_mkQ

end AC.Ch09
