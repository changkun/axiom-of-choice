import AC.Sec05
import AC.Sec06.Measure
import AC.Ch02.Sequences
import AC.Ch20.Dedekind

/-!
# 可数选择失效时的分析（定理 20.12 至 20.14）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

在一点序列连续是第 2 章的 `AC.Ch02.SeqContinuousAt`，在一点连续是 Mathlib 的 `ContinuousAt`。
σ-代数和测度是第 0.6 节的 `AC.Sec06.IsSigmaAlgebra` 和 `AC.Sec06.IsMeasureOn`，测度写成定义在全体
子集上、取值在 `[0, ∞]` 中的函数，它在 σ-代数以外的值不起作用；σ-代数 `Σ` 在代码中记作 `𝒮`。
可数是第 0.5 节的 `AC.Sec05.IsCountable`。

* 定理 20.12：按正文的三步。第一步把 `D` 的元素按"所在的最小的 `D_k`"、再按大小排序，把元素送到
  它前面的元素个数，即这个有限集作为 `Finset` 的元素个数。所在的最小的 `D_k` 由 `Nat.find` 取出，`f` 按一个点是否属于 `E`
  分情形定义，这些都要判断命题。
* 定理 20.13：它是定理 0.6.7 第 1 条的一部分 `AC.Sec06.lebesgueOuter_iUnion_le`，这里不另写声明。
* 定理 20.14：先对任意集合 `X` 证明（`measure_univ_eq_zero`），再取 `X = ℝ`。正文分 `A_n` 有限和
  可数无穷两种情形，这里合在一起：取单射 `g : A_n → ℕ`，`A_n` 是两两不相交的 `g⁻¹[{k}]` 的并，
  每个 `g⁻¹[{k}]` 是空集或单元素集。
-/

namespace AC.Ch20

universe u

open Filter Topology
open scoped ENNReal

/-! ## 定理 20.12 -/

/-- 定理 20.12：设 `ℝ` 有一个 Dedekind 有限的无穷子集 `D`，则存在 `f : ℝ → ℝ` 和 `x ∈ ℝ`，
使 `f` 在 `x` 处序列连续而不连续。 -/
theorem exists_seqContinuousAt_not_continuousAt
    (hD : ∃ D : Set ℝ, Ch02.DedekindFinite D ∧ ¬ Finite D) :
    ∃ (f : ℝ → ℝ) (x : ℝ), Ch02.SeqContinuousAt f x ∧ ¬ ContinuousAt f x := by
  classical
  obtain ⟨D, hDF, hDinf⟩ := hD
  -- `D_k = {z ∈ D : -k ≤ z ≤ k}`。
  let Dk : ℕ → Set ℝ := fun k => {z | z ∈ D ∧ -(k : ℝ) ≤ z ∧ z ≤ k}
  have hmono : ∀ {k k' : ℕ}, k ≤ k' → Dk k ⊆ Dk k' := by
    intro k k' hkk' z hz
    have : (k : ℝ) ≤ k' := Nat.cast_le.2 hkk'
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  -- 第一步：有 `k` 使 `D_k` 是无穷集。
  have step1 : ∃ k, (Dk k).Infinite := by
    by_contra hall
    push Not at hall
    have hfin : ∀ k, (Dk k).Finite := hall
    have hex : ∀ z : D, ∃ k : ℕ, (z : ℝ) ∈ Dk k := fun z => by
      obtain ⟨k, hk⟩ := exists_nat_ge |(z : ℝ)|
      exact ⟨k, z.2, by linarith [neg_abs_le (z : ℝ)], by linarith [le_abs_self (z : ℝ)]⟩
    -- `k(z)`：`z` 所在的最小的 `D_k`。
    let kz : D → ℕ := fun z => Nat.find (hex z)
    have hkz : ∀ z, (z : ℝ) ∈ Dk (kz z) := fun z => Nat.find_spec (hex z)
    -- `w` 排在 `z` 前面：`k(w) < k(z)`，或者 `k(w) = k(z)` 并且 `w < z`。
    let lt' : D → D → Prop := fun w z => kz w < kz z ∨ (kz w = kz z ∧ (w : ℝ) < z)
    have htrans : ∀ a b c, lt' a b → lt' b c → lt' a c := by
      intro a b c hab hbc
      rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
      · exact Or.inl (h1.trans h2)
      · exact Or.inl (h2 ▸ h1)
      · exact Or.inl (h1 ▸ h2)
      · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩
    have hirr : ∀ a, ¬ lt' a a := fun a h => by
      rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
    have htri : ∀ a b, a ≠ b → lt' a b ∨ lt' b a := by
      intro a b hab
      rcases lt_trichotomy (kz a) (kz b) with h | h | h
      · exact Or.inl (Or.inl h)
      · rcases lt_trichotomy (a : ℝ) b with h' | h' | h'
        · exact Or.inl (Or.inr ⟨h, h'⟩)
        · exact absurd (Subtype.ext h') hab
        · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
      · exact Or.inr (Or.inl h)
    -- 每个元素前面只有有限多个元素：它们都属于 `D_{k(z)}`。
    let prec : D → Set D := fun z => {w | lt' w z}
    have hprecfin : ∀ z, (prec z).Finite := by
      intro z
      refine ((hfin (kz z)).preimage Subtype.val_injective.injOn).subset ?_
      intro w hw
      have hle : kz w ≤ kz z := by
        rcases hw with h | ⟨h, _⟩
        · exact h.le
        · exact h.le
      exact hmono hle (hkz w)
    -- 把元素送到它前面的元素个数，是从 `D` 到 `ℕ` 的单射。
    let cnt : D → ℕ := fun z => (hprecfin z).toFinset.card
    have hlt : ∀ a b, lt' a b → cnt a < cnt b := fun a b hab =>
      Finset.card_lt_card (Set.Finite.toFinset_ssubset_toFinset.2
        ⟨fun w hw => htrans w a b hw hab, fun hsub => hirr a (hsub hab)⟩)
    have hinj : Function.Injective cnt := by
      intro a b h
      by_contra hab
      rcases htri a b hab with h' | h'
      · exact (hlt a b h').ne h
      · exact (hlt b a h').ne h.symm
    -- `D` 于是可数，又是无穷集，与推论 20.1 第 3 条矛盾。
    exact (not_embedding_nat hDF hDinf).false ⟨_, hinj⟩
  obtain ⟨k, hk⟩ := step1
  -- 第二步，找聚点。`S = {y : {z ∈ D' : z < y} 有限}`，`x = sup S`。
  let D' : Set ℝ := Dk k
  let S : Set ℝ := {y | {z | z ∈ D' ∧ z < y}.Finite}
  have hS : (-(k : ℝ)) ∈ S := by
    refine Set.finite_empty.subset fun z hz => ?_
    exact absurd hz.2 (not_lt.2 hz.1.2.1)
  have hSbdd : BddAbove S := by
    refine ⟨k, fun y hy => ?_⟩
    by_contra hyk
    push Not at hyk
    exact hk (hy.subset fun z hz => ⟨hz, lt_of_le_of_lt hz.2.2 hyk⟩)
  let x := sSup S
  -- 对每个 `δ > 0`，`D'` 中满足 `|z - x| < δ` 的点有无穷多个。
  have hnear : ∀ δ > 0, {z | z ∈ D' ∧ |z - x| < δ}.Infinite := by
    intro δ hδ hfin
    -- `x + δ ∉ S`。
    have h1 : x + δ ∉ S := fun h => by linarith [le_csSup hSbdd h]
    -- 有 `y ∈ S` 使 `y > x - δ`。
    obtain ⟨y, hyS, hy⟩ := exists_lt_of_lt_csSup ⟨_, hS⟩ (show x - δ < x by linarith)
    apply h1
    refine (hfin.union hyS).subset ?_
    rintro z ⟨hz, hzlt⟩
    by_cases hz' : z < y
    · exact Or.inr ⟨hz, hz'⟩
    · push Not at hz'
      exact Or.inl ⟨hz, abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩⟩
  -- 第三步。`E = D' ∖ {x}`，`f` 在 `E` 上取值 `1`，在其余的点取值 `0`。
  let E : Set ℝ := D' \ {x}
  let f : ℝ → ℝ := fun y => if y ∈ E then 1 else 0
  have hfx : f x = 0 := by simp [f, E]
  refine ⟨f, x, ?_, ?_⟩
  · -- `f` 在 `x` 处序列连续。设 `y n → x`，`N₁ = {n : y n ∈ E}`。
    intro y hy
    let N₁ : Set ℕ := {n | y n ∈ E}
    have hN₁ : N₁.Finite := by
      by_contra hN₁inf
      -- 对 `v ∈ E`，`v ≠ x`，所以使 `y n = v` 的 `n` 只有有限多个。
      have hfib : ∀ v ∈ E, {n | y n = v}.Finite := by
        intro v hv
        obtain ⟨N, hN⟩ := eventually_atTop.1 (hy.eventually_ne (show x ≠ v from fun h => hv.2 h.symm))
        refine (Set.finite_lt_nat N).subset fun n hn => ?_
        by_contra h
        exact hN n (not_lt.1 h) hn
      -- `V = {y n : n ∈ N₁}` 是 `E` 的子集。`V` 有限时，`N₁` 是有限多个有限集的并。
      let V : Set ℝ := y '' N₁
      have hVE : V ⊆ E := by
        rintro _ ⟨n, hn, rfl⟩
        exact hn
      have hVinf : V.Infinite := by
        intro hVfin
        apply hN₁inf
        refine (hVfin.biUnion fun v hv => hfib v (hVE hv)).subset fun n hn => ?_
        exact Set.mem_biUnion (Set.mem_image_of_mem y hn) rfl
      -- `V` 是 `N₁` 的像，可数：把 `v` 送到使 `y n = v` 的最小的 `n ∈ N₁`。
      have hVex : ∀ v : V, ∃ n, n ∈ N₁ ∧ y n = v := fun v => v.2
      have hVemb : Nonempty (V ↪ ℕ) := ⟨⟨fun v => Nat.find (hVex v), fun v w h => by
        apply Subtype.ext
        rw [← (Nat.find_spec (hVex v)).2, ← (Nat.find_spec (hVex w)).2]
        exact congrArg y h⟩⟩
      -- `V` 是可数无穷的，它是 `D` 的子集，与 `D` 是 Dedekind 有限的矛盾。
      obtain ⟨eV⟩ := ((Sec05.isCountable_iff_embedding V).2 hVemb).resolve_left
        fun h => hVinf (Set.finite_coe_iff.1 h)
      have hVD : V ⊆ D := fun v hv => (hVE hv).1.1
      exact (not_nat_embedding hDF).false (eV.symm.toEmbedding.trans
        ⟨Set.inclusion hVD, Set.inclusion_injective hVD⟩)
    -- 因此 `N₁` 有限，`n` 充分大时 `f (y n) = 0 = f x`。
    obtain ⟨M, hM⟩ := hN₁.bddAbove
    have hev : (fun _ : ℕ => f x) =ᶠ[atTop] fun n => f (y n) := by
      refine eventually_atTop.2 ⟨M + 1, fun n hn => ?_⟩
      have hyn : y n ∉ E := fun h => by
        have := hM h
        omega
      simp only [f, hyn, ite_false, hfx]
    exact tendsto_const_nhds.congr' hev
  · -- `f` 在 `x` 处不连续：每个 `δ > 0` 都有 `z ∈ E` 使 `|z - x| < δ`，而 `|f(z) - f(x)| = 1`。
    intro hc
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨δ, hδ, hδ'⟩ := hc 1 one_pos
    obtain ⟨z, hz, hzx⟩ := ((hnear δ hδ).sdiff (Set.finite_singleton x)).nonempty
    have hzE : z ∈ E := ⟨hz.1, hzx⟩
    have h := hδ' (show dist z x < δ by rw [Real.dist_eq]; exact hz.2)
    simp [f, hzE, hfx] at h

/-! ## 定理 20.14 -/

section Measure

variable {X : Type u} {𝒮 : Set (Set X)}

/-- 定理 20.14 的证明所用：σ-代数对两个集合的并封闭。 -/
theorem union_mem_of_isSigmaAlgebra (h𝒮 : Sec06.IsSigmaAlgebra 𝒮) {A B : Set X} (hA : A ∈ 𝒮)
    (hB : B ∈ 𝒮) : A ∪ B ∈ 𝒮 := by
  have hU : (⋃ k : ℕ, if k = 0 then A else B) = A ∪ B := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨k, hk⟩
      split_ifs at hk
      · exact Or.inl hk
      · exact Or.inr hk
    · rintro (hx | hx)
      · exact ⟨0, by simpa using hx⟩
      · exact ⟨1, by simpa using hx⟩
  rw [← hU]
  exact h𝒮.2.2 _ fun k => by split_ifs <;> assumption

/-- 定理 20.14 的证明所用：σ-代数对差集封闭，`A ∖ B` 是 `Aᶜ ∪ B` 的补集。 -/
theorem diff_mem_of_isSigmaAlgebra (h𝒮 : Sec06.IsSigmaAlgebra 𝒮) {A B : Set X} (hA : A ∈ 𝒮)
    (hB : B ∈ 𝒮) : A \ B ∈ 𝒮 := by
  have hU : A \ B = (Aᶜ ∪ B)ᶜ := by
    ext x
    simp
  rw [hU]
  exact h𝒮.2.1 _ (union_mem_of_isSigmaAlgebra h𝒮 (h𝒮.2.1 _ hA) hB)

/-- 定理 20.14 的证明所用：`A ⊆ B` 都属于 `𝒮` 时 `μ(A) ≤ μ(B)`：`B` 是两两不相交的 `A`、`B ∖ A`、`∅`、
`∅`、… 的并。 -/
theorem measure_mono_of_isMeasureOn (h𝒮 : Sec06.IsSigmaAlgebra 𝒮) {μ : Set X → ℝ≥0∞}
    (hμ : Sec06.IsMeasureOn 𝒮 μ) {A B : Set X} (hA : A ∈ 𝒮) (hB : B ∈ 𝒮) (hAB : A ⊆ B) :
    μ A ≤ μ B := by
  let E : ℕ → Set X := fun k => if k = 0 then A else if k = 1 then B \ A else ∅
  have hE : ∀ k, E k ∈ 𝒮 := fun k => by
    simp only [E]
    split_ifs
    · exact hA
    · exact diff_mem_of_isSigmaAlgebra h𝒮 hB hA
    · exact h𝒮.1
  have hd : Pairwise fun i j => Disjoint (E i) (E j) := by
    intro i j hij
    simp only [E]
    split_ifs <;> first
      | omega
      | exact Set.disjoint_sdiff_right
      | exact Set.disjoint_sdiff_left
      | exact Set.disjoint_empty _
      | exact Set.empty_disjoint _
  have hU : ⋃ k, E k = B := by
    ext x
    simp only [Set.mem_iUnion, E]
    constructor
    · rintro ⟨k, hk⟩
      split_ifs at hk
      · exact hAB hk
      · exact hk.1
      · exact hk.elim
    · intro hx
      by_cases hxA : x ∈ A
      · exact ⟨0, by simpa using hxA⟩
      · exact ⟨1, by simpa using ⟨hx, hxA⟩⟩
  calc μ A = μ (E 0) := rfl
    _ ≤ ∑' k, μ (E k) := ENNReal.le_tsum (f := fun k => μ (E k)) 0
    _ = μ B := by rw [← hμ.2 E hE hd, hU]

/-- 定理 20.14 的证明的第一段：可数集 `A` 属于 `𝒮`，并且 `μ(A) = 0`。取单射 `g : A → ℕ`，`A` 是两两
不相交的 `g⁻¹[{k}]` 的并，每个 `g⁻¹[{k}]` 是空集或单元素集。 -/
theorem mem_and_measure_zero_of_isCountable (h𝒮 : Sec06.IsSigmaAlgebra 𝒮)
    (hsing : ∀ x, {x} ∈ 𝒮) {μ : Set X → ℝ≥0∞} (hμ : Sec06.IsMeasureOn 𝒮 μ)
    (h0 : ∀ x, μ {x} = 0) {A : Set X} (hA : Sec05.IsCountable A) : A ∈ 𝒮 ∧ μ A = 0 := by
  obtain ⟨g⟩ := (Sec05.isCountable_iff_embedding A).1 hA
  let P : ℕ → Set X := fun k => {x | ∃ hx : x ∈ A, g ⟨x, hx⟩ = k}
  -- 每个 `P k` 是空集或单元素集，所以属于 `𝒮`，测度为 `0`。
  have hP : ∀ k, P k ∈ 𝒮 ∧ μ (P k) = 0 := by
    intro k
    rcases (P k).eq_empty_or_nonempty with he | ⟨x, hx, hxk⟩
    · rw [he]
      exact ⟨h𝒮.1, hμ.1⟩
    · have hPx : P k = {x} := by
        ext y
        constructor
        · rintro ⟨hy, hyk⟩
          exact congrArg Subtype.val (g.injective (hyk.trans hxk.symm))
        · rintro rfl
          exact ⟨hx, hxk⟩
      rw [hPx]
      exact ⟨hsing x, h0 x⟩
  have hd : Pairwise fun i j => Disjoint (P i) (P j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨hx, hxi⟩ ⟨hx', hxj⟩
    exact hij (hxi.symm.trans hxj)
  have hU : ⋃ k, P k = A := by
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨_, hx, rfl⟩⟩
  rw [← hU]
  refine ⟨h𝒮.2.2 _ fun k => (hP k).1, ?_⟩
  rw [hμ.2 P (fun k => (hP k).1) hd]
  simp only [fun k => (hP k).2, tsum_zero]

/-- 定理 20.14（对任意集合 `X`）：设 `X` 是可数多个可数集 `A n` 的并集，`𝒮` 是 `X` 的子集组成的
σ-代数，含每个单元素集，`μ` 是 `𝒮` 上的测度，每个单元素集的测度为 `0`。则 `μ(X) = 0`。 -/
theorem measure_univ_eq_zero (A : ℕ → Set X) (hA : ∀ n, Sec05.IsCountable (A n))
    (hAU : ⋃ n, A n = Set.univ) (h𝒮 : Sec06.IsSigmaAlgebra 𝒮) (hsing : ∀ x, {x} ∈ 𝒮)
    {μ : Set X → ℝ≥0∞} (hμ : Sec06.IsMeasureOn 𝒮 μ) (h0 : ∀ x, μ {x} = 0) :
    μ Set.univ = 0 := by
  classical
  have hAn : ∀ n, A n ∈ 𝒮 ∧ μ (A n) = 0 := fun n =>
    mem_and_measure_zero_of_isCountable h𝒮 hsing hμ h0 (hA n)
  -- `C n = ⋃_{i<n} A i`，`B n = A n ∖ C n`。
  let C : ℕ → Set X := fun n => ⋃ i, if i < n then A i else ∅
  let B : ℕ → Set X := fun n => A n \ C n
  have hC : ∀ n, C n ∈ 𝒮 := fun n => h𝒮.2.2 _ fun i => by
    split_ifs
    · exact (hAn i).1
    · exact h𝒮.1
  have hB : ∀ n, B n ∈ 𝒮 := fun n => diff_mem_of_isSigmaAlgebra h𝒮 (hAn n).1 (hC n)
  have hB0 : ∀ n, μ (B n) = 0 := fun n =>
    le_antisymm ((measure_mono_of_isMeasureOn h𝒮 hμ (hB n) (hAn n).1 Set.sdiff_subset).trans
      (hAn n).2.le) zero_le
  -- 各个 `B n` 两两不相交，并集是 `X`。
  have hd : Pairwise fun i j => Disjoint (B i) (B j) := by
    have key : ∀ i j, i < j → Disjoint (B i) (B j) := by
      intro i j hij
      rw [Set.disjoint_left]
      rintro x ⟨hxi, _⟩ ⟨_, hxj⟩
      exact hxj (Set.mem_iUnion.2 ⟨i, by simpa [hij] using hxi⟩)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  have hU : ⋃ n, B n = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    have hx : ∃ n, x ∈ A n := Set.mem_iUnion.1 (hAU.symm ▸ Set.mem_univ x)
    refine Set.mem_iUnion.2 ⟨Nat.find hx, Nat.find_spec hx, fun hC' => ?_⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hC'
    by_cases hin : i < Nat.find hx
    · simp only [hin, ite_true] at hi
      exact Nat.find_min hx hin hi
    · simp only [hin, ite_false] at hi
      exact hi
  rw [← hU, hμ.2 B hB hd]
  simp only [hB0, tsum_zero]

end Measure

/-- 定理 20.14：设 `ℝ` 是可数多个可数集的并集，`𝒮` 是 `ℝ` 的子集组成的 σ-代数，含每个单元素集，
`μ` 是 `𝒮` 上的测度，每个单元素集的测度为 `0`。则 `μ(ℝ) = 0`。 -/
theorem measure_real_eq_zero
    (hA : ∃ A : ℕ → Set ℝ, (∀ n, Sec05.IsCountable (A n)) ∧ ⋃ n, A n = Set.univ)
    {𝒮 : Set (Set ℝ)} (h𝒮 : Sec06.IsSigmaAlgebra 𝒮) (hsing : ∀ x : ℝ, {x} ∈ 𝒮)
    {μ : Set ℝ → ℝ≥0∞} (hμ : Sec06.IsMeasureOn 𝒮 μ) (h0 : ∀ x, μ {x} = 0) :
    μ Set.univ = 0 := by
  obtain ⟨A, hAc, hAU⟩ := hA
  exact measure_univ_eq_zero A hAc hAU h𝒮 hsing hμ h0

end AC.Ch20
