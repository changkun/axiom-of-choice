import AC.Ch18.Forcing

/-!
# 脱殊滤子的存在（定理 18.1）

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

证明照正文：取定从 `ℕ` 映满 `M` 的 `e`；第 `k` 步的稠密集 `D k` 是 `e k`（它是稠密集时）或 `ℙ`；
`p₀ = p`，`p_{k+1}` 是使 `e i ∈ D k` 并且 `e i ≥ p_k` 的最小的 `i` 给出的 `e i`（Mathlib 的 `Nat.find`）；
`G` 由比某个 `p_k` 弱的条件组成。证明只用到 `M` 可数、传递。
-/

namespace AC.Ch18

universe u

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace ForcingPoset

variable (ℙ : ForcingPoset.{u})

/-- 定理 18.1 所用：`≤` 是传递的，写成 `Le` 的形式。 -/
theorem Le.trans' {p q r : ZFSet.{u}} (h₁ : ℙ.Le p q) (h₂ : ℙ.Le q r) : ℙ.Le p r :=
  ℙ.le_trans p q r h₁ h₂

/-- 定理 18.1 的证明：设 `M` 是可数传递集，`ℙ ∈ M`，`p ∈ ℙ`。则有 `M` 上的脱殊滤子 `G`，`p ∈ G`。 -/
theorem exists_generic_of_countable {M : ZFSet.{u}} (hMt : M.IsTransitive)
    (hMc : (M : Set ZFSet.{u}).Countable) (hℙ : ℙ.carrier ∈ M) {p : ZFSet.{u}}
    (hp : p ∈ ℙ.carrier) : ∃ G, ℙ.IsGeneric M G ∧ p ∈ G := by
  classical
  -- 取定一个从 `ℕ` 到 `M` 的满射 `e`，这是唯一的一次取出。
  obtain ⟨e, he⟩ := hMc.exists_eq_range ⟨ℙ.carrier, hℙ⟩
  have hsurj : ∀ x ∈ M, ∃ i, e i = x := fun x hx => by
    have : x ∈ Set.range e := he ▸ (show x ∈ (M : Set ZFSet.{u}) from hx)
    exact this
  -- `D k` 是 `e k`（它是稠密集时），否则是 `ℙ`。
  let D : ℕ → ZFSet.{u} := fun k => if ℙ.IsDense (e k) then e k else ℙ.carrier
  have hD : ∀ k, ℙ.IsDense (D k) := fun k => by
    by_cases h : ℙ.IsDense (e k)
    · simp only [D, h, ite_true]
    · simp only [D, h, ite_false]
      exact ⟨fun x hx => hx, fun q hq => ⟨q, hq, ℙ.le_refl q hq⟩⟩
  -- `D k` 稠密并且 `ℙ ⊆ M`，所以总有使 `e i ∈ D k`、`e i ≥ q` 的 `i`。
  have hex : ∀ k (q : ℙ.carrier), ∃ i, e i ∈ D k ∧ ℙ.Le q.1 (e i) := fun k q => by
    obtain ⟨r, hr, hqr⟩ := (hD k).2 q.1 q.2
    obtain ⟨i, rfl⟩ := hsurj r (hMt.mem_trans ((hD k).1 hr) hℙ)
    exact ⟨i, hr, hqr⟩
  -- 由递归定理，`p₀ = p`，`p_{k+1} = e i`，`i` 是最小的这样的数。
  let next : ℕ → ℙ.carrier → ℙ.carrier := fun k q =>
    ⟨e (Nat.find (hex k q)), (hD k).1 (Nat.find_spec (hex k q)).1⟩
  let seq : ℕ → ℙ.carrier := fun k => Nat.rec ⟨p, hp⟩ next k
  have hseq_succ : ∀ k, seq (k + 1) = next k (seq k) := fun k => rfl
  have hstep : ∀ k, ℙ.Le (seq k).1 (seq (k + 1)).1 := fun k => by
    rw [hseq_succ]
    exact (Nat.find_spec (hex k (seq k))).2
  have hmono : ∀ k l, k ≤ l → ℙ.Le (seq k).1 (seq l).1 := by
    intro k l hkl
    induction hkl with
    | refl => exact ℙ.le_refl _ (seq k).2
    | step _ ih => exact ih.trans' ℙ (hstep _)
  have hmeet : ∀ k, (seq (k + 1)).1 ∈ D k := fun k => by
    rw [hseq_succ]
    exact (Nat.find_spec (hex k (seq k))).1
  -- `G` 由比某个 `p_k` 弱的条件组成。
  let G : ZFSet.{u} := ZFSet.sep (fun q => ∃ k, ℙ.Le q (seq k).1) ℙ.carrier
  have hmemG : ∀ q, q ∈ G ↔ q ∈ ℙ.carrier ∧ ∃ k, ℙ.Le q (seq k).1 := fun q => ZFSet.mem_sep
  have hseqG : ∀ k, (seq k).1 ∈ G := fun k =>
    (hmemG _).2 ⟨(seq k).2, k, ℙ.le_refl _ (seq k).2⟩
  refine ⟨G, ⟨⟨fun q hq => ((hmemG q).1 hq).1, ⟨p, hseqG 0⟩, ?_, ?_⟩, ?_⟩, hseqG 0⟩
  · -- `G` 对变弱封闭。
    intro q hq r hrq
    obtain ⟨-, k, hk⟩ := (hmemG q).1 hq
    exact (hmemG r).2 ⟨(ℙ.mem_of_le hrq).1, k, hrq.trans' ℙ hk⟩
  · -- `q ≤ p_k`、`q' ≤ p_{k'}` 时，`p_{max(k,k')}` 比二者都强。
    intro q hq q' hq'
    obtain ⟨-, k, hk⟩ := (hmemG q).1 hq
    obtain ⟨-, k', hk'⟩ := (hmemG q').1 hq'
    exact ⟨_, hseqG (max k k'), hk.trans' ℙ (hmono _ _ (le_max_left k k')),
      hk'.trans' ℙ (hmono _ _ (le_max_right k k'))⟩
  · -- 属于 `M` 的稠密集都是某个 `D k`，`p_{k+1} ∈ G ∩ D k`。
    intro E hEM hE
    obtain ⟨k, rfl⟩ := hsurj E hEM
    have hDk : D k = e k := by simp only [D, hE, ite_true]
    exact ⟨_, hDk ▸ hmeet k, hseqG (k + 1)⟩

end ForcingPoset

/-- 定理 18.1：设 `M` 是 ZF 的可数传递模型，`ℙ ∈ M` 是力迫偏序，`p ∈ ℙ`。则存在 `M` 上的脱殊滤子
`G`，`p ∈ G`。 -/
theorem exists_generic {M : ZFSet.{u}} (hM : Ch15.IsCountableTransitiveModel 𝗭𝗙 M)
    (ℙ : ForcingPoset.{u}) (hℙ : ℙ.carrier ∈ M) {p : ZFSet.{u}} (hp : p ∈ ℙ.carrier) :
    ∃ G, ℙ.IsGeneric M G ∧ p ∈ G :=
  ℙ.exists_generic_of_countable hM.1.1 hM.2 hℙ hp

end AC.Ch18
