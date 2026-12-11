import AC.Ch17.AtomSets

/-!
# 第二 Fraenkel 模型（定理 17.3）

原子组成的集合是 `ℕ × Bool`：`(n, false)` 是正文的 `a_n`，`(n, true)` 是 `b_n`，第 `n` 双袜子是
`P_n = {a_n, b_n}`（`sockPair n`）。这相当于正文取定的从 `ℕ × {0, 1}` 到 `A` 的双射。
`sockGroup` 是保持每一双的置换组成的群：`π` 把每个原子送到同一双中。集合族 `(P_n)` 写成有序对
`(n, P_n)` 组成的集合 `socks`。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里
Lean 没有检查选择公理的使用。
-/

namespace AC.Ch17

open Obj

/-- 17.4 节：保持每一双袜子的置换组成的群，即对每个 `n`，`π[P_n] = P_n`。 -/
def sockGroup : Subgroup (Equiv.Perm (ℕ × Bool)) where
  carrier := {π | ∀ x, (π x).1 = x.1}
  one_mem' := fun _ => rfl
  mul_mem' := fun hπ hσ x => (hπ _).trans (hσ x)
  inv_mem' := fun {π} hπ x => by
    have := hπ (π⁻¹ x)
    rw [show π (π⁻¹ x) = x from π.apply_symm_apply x] at this
    exact this.symm

/-- 17.4 节：第二 Fraenkel 模型。 -/
def socksU : Set (Obj (ℕ × Bool)) := U sockGroup (finSupp sockGroup)

/-- 17.4 节：第 `n` 双袜子 `P_n = {a_n, b_n}`。 -/
noncomputable def sockPair (n : ℕ) : Obj (ℕ × Bool) := pair (atom (n, false)) (atom (n, true))

/-- 17.4 节：集合族 `(P_n)_{n ∈ ℕ}`，即有序对 `(n, P_n)` 组成的集合。 -/
noncomputable def socks : Obj (ℕ × Bool) := graphNat sockPair

/-- 定理 17.3 的证明所用：`π (graphNat g) = graphNat (π ∘ g)`。 -/
theorem smul_graphNat {A : Type*} (π : Equiv.Perm A) (g : ℕ → Obj A) :
    π • graphNat g = graphNat fun n => π • g n := by
  simp [graphNat, smul_range, smul_opair, smul_nat]

/-- 定理 17.3 第一步：`G` 的每个元素满足 `π P_n = P_n`。 -/
theorem smul_sockPair {π : Equiv.Perm (ℕ × Bool)} (hπ : π ∈ sockGroup) (n : ℕ) :
    π • sockPair n = sockPair n := by
  have h₁ : π (n, false) = (n, (π (n, false)).2) := Prod.ext (hπ _) rfl
  have h₂ : π (n, true) = (n, (π (n, true)).2) := Prod.ext (hπ _) rfl
  have hne : (π (n, false)).2 ≠ (π (n, true)).2 := fun h => by
    have := π.injective (h₁.trans (h.symm ▸ h₂.symm))
    simp at this
  simp only [sockPair, smul_pair, smul_atom]
  rw [h₁, h₂]
  revert hne
  cases (π (n, false)).2 <;> cases (π (n, true)).2 <;> intro hne
  · exact absurd rfl hne
  · rfl
  · exact pair_comm _ _
  · exact absurd rfl hne

/-- 定理 17.3 第四步：只对调第 `k` 双的两只的置换属于 `G`。 -/
theorem swap_mem_sockGroup (k : ℕ) : Equiv.swap (k, false) (k, true) ∈ sockGroup := fun x => by
  rw [Equiv.swap_apply_def]
  split_ifs with h₁ h₂
  · rw [h₁]
  · rw [h₂]
  · rfl

/-- 定理 17.3：`P_n` 和集合族 `(P_n)` 都属于第二 Fraenkel 模型，而在模型中这个集合族没有选择函数：
没有定义域为 `ω`、对每个 `n` 都有 `g(n) ∈ P_n` 的 `g`。 -/
theorem socks_no_choice :
    (∀ n, sockPair n ∈ socksU) ∧ socks ∈ socksU ∧
      ¬ ∃ g ∈ socksU, IsFunctionOn g omega ∧ ∀ n v, opair (nat n) v ∈ g → v ∈ sockPair n := by
  have hF := isNormalFilter_finSupp sockGroup
  -- 第一步：袜子在模型中。
  have hP : ∀ n, sockPair n ∈ socksU := fun n =>
    mem_U_iff.2 ⟨isSymmetric_of_forall hF fun π hπ => smul_sockPair hπ n, fun z hz => by
      rcases mem_pair.1 hz with rfl | rfl <;> exact atom_mem_U hF _⟩
  refine ⟨hP, mem_U_iff.2 ⟨isSymmetric_of_forall hF fun π hπ => ?_, fun z hz => ?_⟩, ?_⟩
  · rw [socks, smul_graphNat]
    simp only [smul_sockPair hπ]
  · obtain ⟨n, rfl⟩ := mem_range.1 hz
    exact opair_mem_U hF (mem_U_of_isPure hF (isPure_nat _)) (hP _)
  -- 第二步：取选择函数 `g` 的有限支撑 `E`。
  rintro ⟨g, hgU, hg, hgP⟩
  obtain ⟨E, hE⟩ := isSymmetric_finSupp_iff.1 (mem_U_iff.1 hgU).1
  -- 第三步：取 `k`，使 `P_k` 与 `E` 不相交。
  obtain ⟨k, hk⟩ := (hE.1.image Prod.fst).exists_notMem
  have hkf : (k, false) ∉ E := fun h => hk ⟨_, h, rfl⟩
  have hkt : (k, true) ∉ E := fun h => hk ⟨_, h, rfl⟩
  -- 第四步：`τ` 只对调第 `k` 双的两只。
  have hτ := swap_mem_fix hkf hkt (swap_mem_sockGroup k)
  -- 第五步：`τ (g(k)) = g(k)`，但 `τ` 把 `g(k)` 换成另一只。
  obtain ⟨v, hv⟩ := hg.exists_value k
  have h := smul_value_of_isSupport hE hτ hg.1 (isPure_nat k) hv
  rcases mem_pair.1 (hgP k v hv) with rfl | rfl
  · rw [smul_atom, Equiv.swap_apply_left, atom_inj] at h; simp at h
  · rw [smul_atom, Equiv.swap_apply_right, atom_inj] at h; simp at h

/-- 定理 17.3 之后的说明：在整个宇宙中，`n ↦ a_n` 是集合族 `(P_n)` 的选择函数；由定理 17.3，它和别的
选择函数都不在第二 Fraenkel 模型中。 -/
theorem exists_socks_choice :
    ∃ g, IsFunctionOn g omega ∧ ∀ n v, opair (nat n) v ∈ g → v ∈ sockPair n :=
  ⟨graphNat fun n => atom (n, false), isFunctionOn_graphNat _, fun n v h => by
    obtain ⟨m, hm, rfl⟩ := opair_mem_graphNat.1 h
    rw [nat_inj.1 hm]
    exact mem_pair.2 (Or.inl rfl)⟩

end AC.Ch17
