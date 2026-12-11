import Mathlib.ModelTheory.Encoding
import Mathlib.SetTheory.Cardinal.Aleph
import AC.Ch12.Ultraproduct
import AC.Ch12.ModelTheory

/-!
# 可数指标超积的饱和性（定理 12.7）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

定理 12.7 照正文的证明思路证明，可数选择公理是显式假设，用在三处：为 `B` 的元素取代表函数，
Łoś 定理（定理 12.4，经由 `witnessProperty_of_countableChoice`），取 `g(n)`。
加入 `B` 中元素的名字的公式 `φ`，由 Mathlib 的 `BoundedFormula.constantsVarsEquiv` 换成以
`B ⊕ Fin 1` 为自由变元的 `L` 公式（`realize_constantsVarsEquiv`），在 `M n` 中把 `B` 的变元
解释为代表函数在 `n` 处的值，这就是正文的"在 `M_n` 中把参数解释为代表函数在 `n` 处的值"。
-/

namespace AC.Ch12

universe u v w

open Filter FirstOrder FirstOrder.Language Structure Cardinal

/-- 定理 12.7（可数指标超积的饱和性）：可数选择公理推出，可数语言的一列结构对 `ℕ` 上的非主超滤子
的超积是 `ℵ₁` 饱和的。证明照正文的证明思路。 -/
theorem countableUltraproductSaturated : CountableUltraproductSaturated.{u, v, w} := by
  intro hCC L _ 𝓤 h𝓤 M _ hP B hB p hp
  classical
  obtain ⟨h₀⟩ := hP
  -- `B` 可数。
  have hBc : Countable B := Cardinal.mk_le_aleph0_iff.1 (lt_aleph_one_iff.1 hB)
  -- 为 `B` 的每个元素取一个代表函数。这里用一次可数选择公理。
  obtain ⟨rep, hrep⟩ : ∃ rep : B → ∀ n, M n,
      ∀ b, ((rep b : ∀ n, M n) : (𝓤 : Filter ℕ).Product M) = (b : (𝓤 : Filter ℕ).Product M) := by
    rcases (Set.eq_empty_or_nonempty B) with hBe | hBne
    · exact ⟨fun b => absurd b.2 (hBe ▸ Set.notMem_empty b.1), fun b => absurd b.2 (hBe ▸ Set.notMem_empty b.1)⟩
    obtain ⟨f, hf⟩ := (Set.to_countable B).exists_eq_range hBne
    obtain ⟨r, hr⟩ := hCC (fun k => {h : ∀ n, M n | ((h : ∀ n, M n) : (𝓤 : Filter ℕ).Product M) = f k})
      (fun k => Quotient.exists_rep (f k))
    have hk : ∀ b : B, ∃ k, f k = (b : (𝓤 : Filter ℕ).Product M) := fun b => by
      have h : (b : (𝓤 : Filter ℕ).Product M) ∈ Set.range f := hf ▸ b.2
      exact h
    exact ⟨fun b => r (Nat.find (hk b)), fun b => (hr _).trans (Nat.find_spec (hk b))⟩
  -- 定理 12.4 所用的选取：`WitnessProperty`，由可数选择公理得到。
  have hW := witnessProperty_of_countableChoice hCC 𝓤 M ⟨h₀⟩
  -- `val n c`：在 `M n` 中把 `B` 的元素的名字解释为代表函数在 `n` 处的值，把 `x` 解释为 `c`。
  let val : ∀ n, M n → (B ⊕ Fin 1 → M n) := fun n c => Sum.elim (fun b => rep b n) ![c]
  -- 公式 `θ` 换成以 `B ⊕ Fin 1` 为自由变元的 `L` 公式 `θ'`。`θ` 在超积中对 `[h]` 成立，当且仅当
  -- `{n | M n ⊨ θ'[val n (h n)]} ∈ 𝓤`（定理 12.4）。
  have key : ∀ (θ : L[[B]].Formula (Fin 1)) (h : ∀ n, M n),
      θ.Realize (![(h : (𝓤 : Filter ℕ).Product M)] : Fin 1 → (𝓤 : Filter ℕ).Product M) ↔
        ∀ᶠ n in (𝓤 : Filter ℕ),
          Formula.Realize (BoundedFormula.constantsVarsEquiv θ) (val n (h n)) := by
    intro θ h
    have e : (Sum.elim (fun b : B => ((L.con b : L[[B]].Constants) : (𝓤 : Filter ℕ).Product M))
        (![(h : (𝓤 : Filter ℕ).Product M)] : Fin 1 → (𝓤 : Filter ℕ).Product M)) =
        fun z => (((Sum.elim rep ![h] z : ∀ n, M n)) : (𝓤 : Filter ℕ).Product M) := by
      funext z
      rcases z with b | i
      · simp only [coe_con, Sum.elim_inl]
        exact (hrep b).symm
      · fin_cases i
        rfl
    have e' : ∀ n, (fun z => (Sum.elim rep ![h] z : ∀ n, M n) n) = val n (h n) := by
      intro n
      funext z
      rcases z with b | i
      · rfl
      · fin_cases i
        rfl
    have h₁ := realize_formula_of_witness hW (BoundedFormula.constantsVarsEquiv θ)
      (Sum.elim rep ![h])
    simp only [e'] at h₁
    rw [← h₁, ← e]
    exact (BoundedFormula.realize_constantsVarsEquiv (L := L) (α := B)
      (M := (𝓤 : Filter ℕ).Product M)).symm
  -- `p` 可数，因为语言 `L[[B]]` 可数；`p` 空时任取超积的一个元素。否则把 `p` 排成 `φ₀, φ₁, …`。
  have hpc : p.Countable := Set.to_countable p
  rcases p.eq_empty_or_nonempty with hpe | hpne
  · exact ⟨(h₀ : (𝓤 : Filter ℕ).Product M), fun φ hφ => absurd hφ (hpe ▸ Set.notMem_empty φ)⟩
  obtain ⟨φ, hφ⟩ := hpc.exists_eq_range hpne
  -- `sat j n c`：`M n ⊨ φⱼ'[val n c]`。
  let sat : ℕ → ∀ n, M n → Prop := fun j n c =>
    Formula.Realize (BoundedFormula.constantsVarsEquiv (φ j)) (val n c)
  -- `X k`：满足 `n ≥ k` 并且 `M n ⊨ ∃ x (φ₀ ∧ ⋯ ∧ φₖ)` 的 `n` 组成的集合。
  let X : ℕ → Set ℕ := fun k => {n | k ≤ n ∧ ∃ c, ∀ j ≤ k, sat j n c}
  have hX : ∀ k, X k ∈ 𝓤 := by
    intro k
    -- `φ₀, …, φₖ` 能在超积中同时满足，取满足它们的元素 `[h]`。
    obtain ⟨m, hm⟩ := hp ((Finset.range (k + 1)).image φ) (by
      intro θ hθ
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range] at hθ
      obtain ⟨j, -, rfl⟩ := hθ
      rw [hφ]
      exact ⟨j, rfl⟩)
    obtain ⟨h, rfl⟩ := Quotient.exists_rep m
    -- 由定理 12.4，使 `M n ⊨ φⱼ'[val n (h n)]` 的 `n` 组成 `𝓤` 的成员。
    have hall : ∀ᶠ n in (𝓤 : Filter ℕ), ∀ j ∈ Finset.range (k + 1), sat j n (h n) := by
      rw [Filter.eventually_all_finset]
      intro j hj
      exact (key (φ j) h).1 (hm (φ j) (Finset.mem_image_of_mem φ hj))
    -- 再与余有限集 `{n | n ≥ k}` 相交，它由定理 12.1 第 3 条属于 `𝓤`。
    have hge : {n | k ≤ n} ∈ 𝓤 := mem_of_compl_finite 𝓤 h𝓤 (by
      refine (Set.finite_lt_nat k).subset fun n hn => ?_
      simpa using hn)
    exact mem_of_superset (inter_mem hall hge) fun n hn =>
      ⟨hn.2, h n, fun j hj => hn.1 j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))⟩
  -- `k(n)`：使 `n ∈ X k` 的最大的 `k ≤ n`。`W n`：同时满足 `φ₀, …, φ_{k(n)}` 的元素。
  let kn : ℕ → ℕ := fun n => Nat.findGreatest (fun k => n ∈ X k) n
  let W : ∀ n, Set (M n) := fun n => {c | ∀ j ≤ kn n, sat j n c}
  have hWne : {n | (W n).Nonempty} ∈ 𝓤 := by
    refine mem_of_superset (hX 0) fun n hn => ?_
    have : n ∈ X (kn n) := Nat.findGreatest_spec (P := fun k => n ∈ X k) (Nat.zero_le n) hn
    obtain ⟨-, c, hc⟩ := this
    exact ⟨c, hc⟩
  -- 在 `M n` 中取 `g(n) ∈ W n`：由 `WitnessProperty`，即可数选择公理。
  obtain ⟨g, hg⟩ := hW W hWne
  refine ⟨(g : (𝓤 : Filter ℕ).Product M), ?_⟩
  -- 对每个 `k`，使 `g(n)` 满足 `φₖ` 的 `n` 包含 `X k` 中（并且 `g(n) ∈ W n`）的全部指标，
  -- 由定理 12.4，`[g]` 满足 `φₖ`。
  intro θ hθ
  rw [hφ] at hθ
  obtain ⟨k, rfl⟩ := hθ
  rw [key]
  refine mem_of_superset (inter_mem (hX k) hg) fun n hn => ?_
  have hk : k ≤ kn n := Nat.le_findGreatest hn.1.1 hn.1
  exact hn.2 k hk

end AC.Ch12
