import Mathlib.Analysis.Real.OfDigits
import AC.Ch22.Baire
import AC.Ch38.Ultrafilter

/-!
# 从实数集到 `{0,1}^ℕ` 的 Baire 性质（推论 39.1 第 3 条的证明所用）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

推论 39.1 第 3 条的证明引用第 22 章 22.5 节：每个实数集都有 Baire 性质推出 `{0,1}^ℕ` 的每个子集都有
Baire 性质。第 22 章只引用了这个结论（Karagila 的讲义），没有 Lean 声明；这里证明它，`cantorBaire_of_baire`。

证明用二进制展开 `binVal χ = ∑ χ(n) 2^{-(n+1)}`，即 Mathlib 的 `Real.ofDigits`（底为 `2`）：
* `binVal` 连续，把每个基本开集 `N_s`（`PiNat.cylinder χ₀ l`）映满一个长为 `2^{-l}` 的闭区间
  （`Real.ofDigits_SurjOn`），所以无处稠密集的原像无处稠密，贫集的原像是贫集。
* 两个不同的点值相同时，两者从某一项起都是常数（二进制展开只在二进分数处不唯一）；从某一项起是
  常数的点组成贫集 `eventuallyConst`，它是一列无处稠密的闭集 `tailConst n` 之并。翻转全部各项的映射
  是第 38 章的 `AC.Ch38.complMap`。
* 对 `E ⊆ {0,1}^ℕ`，取 `A = binVal '' E`，它有 Baire 性质：有开集 `U`，`A` 与 `U` 的对称差是贫集；
  `E` 与开集 `binVal⁻¹ U` 的对称差包含于这个贫集的原像与 `eventuallyConst` 之并。
证明中没有用到选择原理的假设：贫集原像的那一列无处稠密集由给定的一列得到，`eventuallyConst` 由公式给出。
-/

namespace AC.Ch39

open Set Filter Topology Real
open AC.Sec06 (IsMeagerSet HasBaireProperty)

/-! ## 二进制展开 -/

/-- 推论 39.1 第 3 条的证明所用：`0`、`1` 两个数字，`true` 对应 `1`。 -/
def bit (b : Bool) : Fin 2 := if b then 1 else 0

/-- 推论 39.1 第 3 条的证明所用：二进制展开 `binVal χ = ∑ χ(n) 2^{-(n+1)}`，取值在 `[0,1]` 中。 -/
noncomputable def binVal (χ : ℕ → Bool) : ℝ := ofDigits (fun n => bit (χ n))

/-- 推论 39.1 第 3 条的证明所用：`binVal` 连续（Mathlib 的 `Real.continuous_ofDigits`）。 -/
theorem continuous_binVal : Continuous binVal :=
  continuous_ofDigits.comp (continuous_pi fun n =>
    (continuous_of_discreteTopology (f := bit)).comp (continuous_apply n))

/-- 推论 39.1 第 3 条的证明所用：前 `l` 项与 `χ₀` 相同的点的值，前 `l` 项的部分和 `a` 是共同的。 -/
noncomputable def prefixVal (χ₀ : ℕ → Bool) (l : ℕ) : ℝ :=
  ∑ i ∈ Finset.range l, ofDigitsTerm (fun n => bit (χ₀ n)) i

/-- 推论 39.1 第 3 条的证明所用：`binVal` 把 `N_s` 映满闭区间 `[a, a + 2^{-l}]`，`a` 是前 `l` 项的部分和。 -/
theorem Icc_subset_image_cylinder (χ₀ : ℕ → Bool) (l : ℕ) :
    Icc (prefixVal χ₀ l) (prefixVal χ₀ l + ((2 : ℝ) ^ l)⁻¹) ⊆ binVal '' PiNat.cylinder χ₀ l := by
  intro y hy
  set a := prefixVal χ₀ l
  have h2l : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  set t := (y - a) * (2 : ℝ) ^ l with ht_def
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (sub_nonneg.2 hy.1) h2l.le, ?_⟩
    have : y - a ≤ ((2 : ℝ) ^ l)⁻¹ := by linarith [hy.2]
    calc t ≤ ((2 : ℝ) ^ l)⁻¹ * (2 : ℝ) ^ l := by rw [ht_def]; gcongr
      _ = 1 := inv_mul_cancel₀ h2l.ne'
  -- `t` 有二进制展开 `d`。
  obtain ⟨d, -, hd⟩ := ofDigits_SurjOn (b := 2) (by norm_num) ht
  let χ : ℕ → Bool := fun i => if i < l then χ₀ i else decide (d (i - l) = 1)
  refine ⟨χ, fun i hi => by simp [χ, hi], ?_⟩
  rw [binVal, ofDigits_eq_sum_add_ofDigits _ l]
  have h1 : ∑ i ∈ Finset.range l, ofDigitsTerm (fun n => bit (χ n)) i = a :=
    Finset.sum_congr rfl fun i hi => by simp [ofDigitsTerm, χ, Finset.mem_range.1 hi]
  have hbit : ∀ x : Fin 2, bit (decide (x = 1)) = x := by decide
  have h2 : (fun i => bit (χ (i + l))) = d := by
    funext i
    simp only [χ, show ¬ (i + l < l) by omega, ite_false, Nat.add_sub_cancel]
    exact hbit (d i)
  rw [h1, h2, hd, ht_def]
  push_cast
  field_simp
  ring

/-- 推论 39.1 第 3 条的证明所用：无处稠密集在 `binVal` 下的原像无处稠密。否则原像的闭包的内部含有
某个 `N_s`，它的像，一个非空区间，包含于原集合的闭包。 -/
theorem isNowhereDense_preimage_binVal {N : Set ℝ} (hN : IsNowhereDense N) :
    IsNowhereDense (binVal ⁻¹' N) := by
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro χ hχ
  have hsub : interior (closure (binVal ⁻¹' N)) ⊆ binVal ⁻¹' closure N :=
    interior_subset.trans (continuous_binVal.closure_preimage_subset N)
  obtain ⟨l, hl⟩ := Ch22.exists_cylinder_subset isOpen_interior hχ
  have hIoo : Ioo (prefixVal χ l) (prefixVal χ l + ((2 : ℝ) ^ l)⁻¹) ⊆ closure N := by
    intro y hy
    obtain ⟨ψ, hψ, rfl⟩ := Icc_subset_image_cylinder χ l (Ioo_subset_Icc_self hy)
    exact hsub (hl hψ)
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ l)⁻¹ := by positivity
  obtain ⟨y, hy⟩ := nonempty_Ioo.2 (lt_add_of_pos_right (prefixVal χ l) hpos)
  have hy' : y ∈ interior (closure N) := interior_maximal hIoo isOpen_Ioo hy
  rw [hN] at hy'
  exact hy'

/-- 推论 39.1 第 3 条的证明所用：贫集在 `binVal` 下的原像是贫集。 -/
theorem IsMeagerSet.preimage_binVal {A : Set ℝ} (hA : IsMeagerSet A) :
    IsMeagerSet (binVal ⁻¹' A) := by
  obtain ⟨N, hN, rfl⟩ := hA
  exact ⟨fun n => binVal ⁻¹' N n, fun n => isNowhereDense_preimage_binVal (hN n), preimage_iUnion⟩

/-! ## 二进制展开不唯一的点 -/

/-- 推论 39.1 第 3 条的证明所用：前 `n` 项相同、第 `n` 项分别是 `1` 和 `0` 的两个点值相同，则前一个点
第 `n` 项以后全是 `0`。 -/
theorem tail_false_of_binVal_eq {χ ψ : ℕ → Bool} {n : ℕ} (hlt : ∀ i < n, χ i = ψ i)
    (hχ : χ n = true) (hψ : ψ n = false) (heq : binVal χ = binVal ψ) :
    ∀ k, n < k → χ k = false := by
  rw [binVal, binVal, ofDigits_eq_sum_add_ofDigits _ (n + 1),
    ofDigits_eq_sum_add_ofDigits (fun n => bit (ψ n)) (n + 1),
    Finset.sum_range_succ, Finset.sum_range_succ] at heq
  have hsum : ∑ i ∈ Finset.range n, ofDigitsTerm (fun n => bit (χ n)) i =
      ∑ i ∈ Finset.range n, ofDigitsTerm (fun n => bit (ψ n)) i :=
    Finset.sum_congr rfl fun i hi => by simp [ofDigitsTerm, hlt i (Finset.mem_range.1 hi)]
  set Tχ := ofDigits (fun i => bit (χ (i + (n + 1))))
  set Tψ := ofDigits (fun i => bit (ψ (i + (n + 1))))
  have h0 : 0 ≤ Tχ := ofDigits_nonneg _
  have h1 : Tψ ≤ 1 := ofDigits_le_one _
  rw [hsum] at heq
  simp only [ofDigitsTerm, hχ, hψ, bit, ite_true, Bool.false_eq_true, ite_false] at heq
  norm_num at heq
  have hc : (0 : ℝ) < (2 ^ (n + 1))⁻¹ := by positivity
  have hT : Tχ = 0 := by
    have : (2 ^ (n + 1) : ℝ)⁻¹ * Tχ ≤ 0 := by nlinarith
    have : Tχ ≤ 0 := by nlinarith
    linarith
  -- 和为 `0` 的非负项都是 `0`。
  intro k hk
  have hterm := (summable_ofDigitsTerm (digits := fun i => bit (χ (i + (n + 1))))).le_tsum
    (k - (n + 1)) (fun _ _ => ofDigitsTerm_nonneg)
  change _ ≤ Tχ at hterm
  rw [hT] at hterm
  have hk' : k - (n + 1) + (n + 1) = k := by omega
  simp only [ofDigitsTerm, hk'] at hterm
  cases hχk : χ k
  · rfl
  · simp only [hχk, bit, ite_true, Fin.isValue, Fin.val_one, Nat.cast_one, one_mul] at hterm
    have : (0 : ℝ) < ((2 : ℝ) ^ (k - (n + 1) + 1))⁻¹ := by positivity
    push_cast at hterm
    linarith

/-- 推论 39.1 第 3 条的证明所用：翻转全部各项（第 38 章的 `AC.Ch38.complMap`）把 `binVal χ` 变成
`1 - binVal χ`。 -/
theorem binVal_complMap (χ : ℕ → Bool) : binVal (Ch38.complMap χ) = 1 - binVal χ := by
  have h1 : ofDigits (fun _ : ℕ => (1 : Fin 2)) = 1 :=
    ofDigits_const_last_eq_one' (b := 2) (by norm_num)
  rw [eq_sub_iff_add_eq, ← h1, binVal, binVal, ofDigits, ofDigits, ofDigits,
    ← Summable.tsum_add summable_ofDigitsTerm summable_ofDigitsTerm]
  refine tsum_congr fun i => ?_
  simp only [ofDigitsTerm, Ch38.complMap]
  cases χ i <;> simp [bit]

/-- 推论 39.1 第 3 条的证明所用：从第 `n` 项起是常数的点。 -/
def tailConst (n : ℕ) : Set (ℕ → Bool) := {χ | ∀ k, n ≤ k → χ k = χ n}

/-- 推论 39.1 第 3 条的证明所用：`tailConst n` 是闭集，不含任何 `N_s`，所以无处稠密。 -/
theorem isNowhereDense_tailConst (n : ℕ) : IsNowhereDense (tailConst n) := by
  have hc : IsClosed (tailConst n) := by
    have : tailConst n = ⋂ k, ⋂ (_ : n ≤ k), {χ : ℕ → Bool | χ k = χ n} := by
      ext χ
      simp [tailConst]
    rw [this]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply k) (continuous_apply n)
  rw [hc.isNowhereDense_iff, eq_empty_iff_forall_notMem]
  intro χ hχ
  obtain ⟨l, hl⟩ := Ch22.exists_cylinder_subset isOpen_interior hχ
  -- 改动第 `l + n + 1` 项，仍在 `N_s` 中，却不再从第 `n` 项起是常数。
  have hψ : Function.update χ (l + n + 1) (!χ n) ∈ PiNat.cylinder χ l := fun i hi => by
    rw [Function.update_of_ne (by omega)]
  have := interior_subset (hl hψ) (l + n + 1) (by omega)
  rw [Function.update_self, Function.update_of_ne (by omega)] at this
  cases h : χ n <;> simp [h] at this

/-- 推论 39.1 第 3 条的证明所用：从某一项起是常数的点组成的集合。 -/
def eventuallyConst : Set (ℕ → Bool) := ⋃ n, tailConst n

/-- 推论 39.1 第 3 条的证明所用：`eventuallyConst` 是贫集，它就是一列无处稠密集 `tailConst n` 之并。 -/
theorem isMeagerSet_eventuallyConst : IsMeagerSet eventuallyConst :=
  ⟨tailConst, isNowhereDense_tailConst, rfl⟩

/-- 推论 39.1 第 3 条的证明所用：两个不同的点值相同时，第一个点从某一项起是常数。取第一个不同的项
`n`；第 `n` 项为 `1` 的那个点此后全是 `0`，为 `0` 的那个点翻转后同样如此，即此后全是 `1`。 -/
theorem mem_eventuallyConst_of_binVal_eq {χ ψ : ℕ → Bool} (hne : χ ≠ ψ)
    (heq : binVal χ = binVal ψ) : χ ∈ eventuallyConst := by
  classical
  have hex : ∃ n, χ n ≠ ψ n := by
    by_contra h
    push Not at h
    exact hne (funext h)
  set n := Nat.find hex
  have hlt : ∀ i < n, χ i = ψ i := fun i hi => not_not.1 (Nat.find_min hex hi)
  have hn : χ n ≠ ψ n := Nat.find_spec hex
  refine mem_iUnion.2 ⟨n + 1, fun k hk => ?_⟩
  cases hχn : χ n
  · -- `χ` 的第 `n` 项为 `0`：翻转两点，用上面的引理，`χ` 此后全是 `1`。
    have hψn : ψ n = true := by
      cases h : ψ n
      · exact absurd (hχn.trans h.symm) hn
      · rfl
    have htail := tail_false_of_binVal_eq (χ := Ch38.complMap χ) (ψ := Ch38.complMap ψ) (n := n)
      (fun i hi => by simp [Ch38.complMap, hlt i hi]) (by simp [Ch38.complMap, hχn])
      (by simp [Ch38.complMap, hψn]) (by rw [binVal_complMap, binVal_complMap, heq])
    have e1 := htail k (by omega)
    have e2 := htail (n + 1) (by omega)
    simp only [Ch38.complMap, Bool.not_eq_false'] at e1 e2
    rw [e1, e2]
  · have hψn : ψ n = false := by
      cases h : ψ n
      · rfl
      · exact absurd (hχn.trans h.symm) hn
    have htail := tail_false_of_binVal_eq hlt hχn hψn heq
    rw [htail k (by omega), htail (n + 1) (by omega)]

/-! ## 每个实数集都有 Baire 性质推出 `{0,1}^ℕ` 的每个子集都有 Baire 性质 -/

/-- 推论 39.1 第 3 条的证明所用（第 22 章 22.5 节）：如果每个实数集都有 Baire 性质，那么 `{0,1}^ℕ` 的
每个子集都有 Baire 性质，即第 22 章的 `CantorBaire`。 -/
theorem cantorBaire_of_baire (hBP : ∀ A : Set ℝ, HasBaireProperty A) : Ch22.CantorBaire := by
  intro E
  obtain ⟨U, hU, hM⟩ := hBP (binVal '' E)
  refine ⟨binVal ⁻¹' U, hU.preimage continuous_binVal, ?_⟩
  refine ((IsMeagerSet.preimage_binVal hM).union isMeagerSet_eventuallyConst).subset ?_
  rintro χ (⟨hχE, hχU⟩ | ⟨hχU, hχE⟩)
  · exact Or.inl (Or.inl ⟨⟨χ, hχE, rfl⟩, hχU⟩)
  · by_cases h : binVal χ ∈ binVal '' E
    · obtain ⟨ψ, hψE, hψ⟩ := h
      exact Or.inr (mem_eventuallyConst_of_binVal_eq (fun h => hχE (h ▸ hψE)) hψ.symm)
    · exact Or.inl (Or.inr ⟨hχU, h⟩)

end AC.Ch39
