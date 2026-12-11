import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Halting
import AC.Ch42.Ultrafilter

/-!
# 不能计算的规则（第 42 章 42.4 节：命题 42.2，推论 42.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

程序与第 28 章相同，是 Mathlib 的 `Nat.Partrec.Code`：第 `e` 个程序是 `Denumerable.ofNat Code e`，
它在输入 `u` 上的计算是部分值 `eval`，`v ∈ eval c u` 说它停机并输出 `v`。"运行 `u` 步"是以 `u` 为界的
计算 `evaln u`：结果不是 `none` 时程序在这个界之内停机；界变大时已得到的输出不变（`evaln_mono`），
停机的计算在某个界上得到输出（`evaln_complete`）。

* 命题 42.2：`ComputesChar e A` 说程序 `e` 计算 `A` 的特征函数，`DecidesFamily g 𝓕` 说程序 `g`
  在这样的程序上判定 `𝓕`。证明照正文：程序 `a(e)` 在输入 `u` 上以 `u` 为界运行程序 `e`，它由 `e`
  按固定的规则（Mathlib 的 `Code.curry`）写出；于是停机集合可以计算，与 `not_computable_halting`
  矛盾。
* 推论 42.1：`X = {x, y, z}`，`profA A` 是偏好组合 `P^A`。
-/

namespace AC.Ch42

universe v

open Set Function
open Nat.Partrec (Code)

/-! ### 停机集合不可计算 -/

/-- 命题 42.2 的证明：第 28 章的停机集合，程序 `e` 在输入 `e` 上停机。 -/
def Halts (e : ℕ) : Prop := ((Denumerable.ofNat Code e).eval e).Dom

/-- 命题 42.2 的证明：停机集合不可计算（第 0.6 节、第 28 章）。对角线论证：假如能判定，取程序 `d`，它在输入 `x` 上，
`x` 属于停机集合时永不停机，否则输出 `0`，再看 `d` 在自己的编号上是否停机。 -/
theorem not_computable_halting : ¬ ComputablePred Halts := by
  intro hK
  obtain ⟨b, hb, hbK⟩ := ComputablePred.computable_iff.1 hK
  -- 程序 `d`：`b x = true` 时永不停机，否则输出 `0`。
  have hd : Partrec fun x => Nat.casesOn (motive := fun _ => Part ℕ) (cond (b x) 1 0)
      (Part.some 0) (fun _ => Part.none) := by
    refine Partrec.nat_casesOn_right (f := fun x => cond (b x) 1 0) (g := fun _ => 0)
      (h := fun _ _ => Part.none) ?_ (Computable.const 0) Partrec.none.to₂
    exact Computable.cond hb (Computable.const 1) (Computable.const 0)
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hd)
  have hK' : Halts (Encodable.encode c) ↔ b (Encodable.encode c) = true := by
    have := congrFun hbK (Encodable.encode c)
    simpa using this
  have hself : Halts (Encodable.encode c) ↔ (c.eval (Encodable.encode c)).Dom := by
    simp [Halts, Denumerable.ofNat_encode]
  rw [hself, hc] at hK'
  cases h : b (Encodable.encode c) <;> simp_all

/-! ### 命题 42.2 -/

/-- 命题 42.2：程序 `e` 计算集合 `A ⊆ ℕ` 的特征函数：在每个输入 `u` 上停机，`u ∈ A` 时输出 `1`，
否则输出 `0`。 -/
def ComputesChar (e : ℕ) (A : Set ℕ) : Prop :=
  ∀ u, (u ∈ A → 1 ∈ (Denumerable.ofNat Code e).eval u) ∧
    (u ∉ A → 0 ∈ (Denumerable.ofNat Code e).eval u)

/-- 命题 42.2：程序 `g` 判定族 `𝓕`：对每个计算某个集合 `A` 的特征函数的程序 `e`，`g` 在输入 `e` 上
停机，`A ∈ 𝓕` 时输出 `1`，`A ∉ 𝓕` 时输出 `0`。 -/
def DecidesFamily (g : ℕ) (𝓕 : Set (Set ℕ)) : Prop :=
  ∀ e A, ComputesChar e A →
    (A ∈ 𝓕 → 1 ∈ (Denumerable.ofNat Code g).eval e) ∧
      (A ∉ 𝓕 → 0 ∈ (Denumerable.ofNat Code g).eval e)

/-- 命题 42.2 的证明：`A_e`，即程序 `e` 在输入 `e` 上 `u` 步之内停机的 `u` 组成的集合。 -/
def haltSet (e : ℕ) : Set ℕ := {u | (Code.evaln u (Denumerable.ofNat Code e) e).isSome}

/-- 命题 42.2 的证明：`(e, u) ↦` "程序 `e` 在输入 `e` 上 `u` 步之内停机时为 `1`，否则为 `0`"。 -/
def haltBit (p : ℕ × ℕ) : ℕ :=
  cond (Code.evaln p.2 (Denumerable.ofNat Code p.1) p.1).isSome 1 0

/-- 命题 42.2 的证明：`haltBit` 是原始递归函数。 -/
theorem haltBit_primrec : Primrec haltBit := by
  have hev : Primrec fun p : ℕ × ℕ => Code.evaln p.2 (Denumerable.ofNat Code p.1) p.1 :=
    Code.primrec_evaln.comp
      (Primrec.pair (Primrec.pair Primrec.snd ((Primrec.ofNat Code).comp Primrec.fst)) Primrec.fst)
  exact Primrec.cond (Primrec.option_isSome.comp hev) (Primrec.const 1) (Primrec.const 0)

/-- 命题 42.2 的证明：有程序 `c₀` 计算 `haltBit`，输入是 `(e, u)` 的编号 `Nat.pair e u`。 -/
theorem exists_code_haltBit : ∃ c₀ : Code, ∀ e u, c₀.eval (Nat.pair e u) = Part.some (haltBit (e, u)) := by
  have h : Nat.Partrec fun n => Part.some (haltBit (Nat.unpair n)) := by
    refine Partrec.nat_iff.1 ?_
    exact (haltBit_primrec.comp Primrec.unpair).to_comp.partrec
  obtain ⟨c₀, hc₀⟩ := Code.exists_code.1 h
  exact ⟨c₀, fun e u => by rw [hc₀]; simp⟩

/-- 命题 42.2 的证明：`A_e` 或者是空集，或者补集有限。若 `e` 在输入 `e` 上停机，有 `s` 使
`u ≥ s` 时 `u ∈ A_e`；否则 `A_e = ∅`。 -/
theorem haltSet_cases (e : ℕ) :
    (Halts e → (haltSet e)ᶜ.Finite) ∧ (¬ Halts e → haltSet e = ∅) := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.1 h
    obtain ⟨s, hs⟩ := Code.evaln_complete.1 hv
    refine (Set.finite_lt_nat s).subset fun u hu => ?_
    by_contra hsu
    exact hu (by
      show (Code.evaln u (Denumerable.ofNat Code e) e).isSome
      rw [Code.evaln_mono (not_lt.1 hsu) hs]
      rfl)
  · intro h
    ext u
    simp only [haltSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hu
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hu
    exact h (Part.dom_iff_mem.2 ⟨v, Code.evaln_sound hv⟩)

/-- 命题 42.2（非主超滤子不能判定）：设 `𝓕` 是由 `ℕ` 的子集组成的族，每个补集有限的子集都属于
`𝓕`，`∅ ∉ 𝓕`。则没有程序 `g` 对每个计算某个集合 `A ⊆ ℕ` 的特征函数的程序 `e`，在输入 `e` 上停机，
`A ∈ 𝓕` 时输出 `1`，`A ∉ 𝓕` 时输出 `0`。 -/
theorem not_decidesFamily (𝓕 : Set (Set ℕ)) (hcof : ∀ A : Set ℕ, Aᶜ.Finite → A ∈ 𝓕)
    (hempty : ∅ ∉ 𝓕) : ¬ ∃ g : ℕ, DecidesFamily g 𝓕 := by
  classical
  rintro ⟨g, hg⟩
  obtain ⟨c₀, hc₀⟩ := exists_code_haltBit
  -- 程序 `a(e)`：输入 `u` 时，让程序 `e` 在输入 `e` 上运行 `u` 步，停机就输出 `1`，否则输出 `0`。
  -- 它的程序文本由 `e` 按固定的规则写出，即 `Code.curry c₀ e` 的编号。
  let a : ℕ → ℕ := fun e => Encodable.encode (Code.curry c₀ e)
  have ha : Computable a :=
    (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c₀) Primrec.id)).to_comp
  -- `a(e)` 计算 `A_e` 的特征函数。
  have hchar : ∀ e, ComputesChar (a e) (haltSet e) := by
    intro e u
    have hrun : (Denumerable.ofNat Code (a e)).eval u = Part.some (haltBit (e, u)) := by
      simp only [a, Denumerable.ofNat_encode, Code.eval_curry, hc₀]
    rw [hrun]
    simp only [haltSet, mem_ofPred_eq, haltBit]
    constructor
    · intro hu; rw [hu]; exact Part.mem_some _
    · intro hu; rw [Bool.not_eq_true] at hu; rw [hu]; exact Part.mem_some _
  -- "输入 `e`，写出 `a(e)`，再在 `a(e)` 上运行 `g`"也是一个程序，它判定停机集合。
  have hrun : Partrec fun e => (Denumerable.ofNat Code g).eval (a e) :=
    Code.eval_part.comp (Computable.const _) ha
  have hval : ∀ e, (if Halts e then 1 else 0) ∈ (Denumerable.ofNat Code g).eval (a e) := by
    intro e
    by_cases h : Halts e
    · rw [ite_eq_left h]
      exact (hg (a e) (haltSet e) (hchar e)).1 (hcof _ ((haltSet_cases e).1 h))
    · rw [ite_eq_right h]
      refine (hg (a e) (haltSet e) (hchar e)).2 ?_
      rw [(haltSet_cases e).2 h]
      exact hempty
  have hcomp : Computable fun e => if Halts e then 1 else 0 := Partrec.of_eq_tot hrun hval
  apply not_computable_halting
  refine ComputablePred.computable_iff.2 ⟨fun e => (if Halts e then 1 else 0) == 1, ?_, ?_⟩
  · exact Primrec.beq.to_comp.comp hcomp (Computable.const 1)
  · funext e
    by_cases h : Halts e <;> simp [h]

/-! ### 推论 42.1 -/

section Corollary

variable {X : Type v} {x y z : X}

/-- 推论 42.1：`X = {x, y, z}` 上的偏好 `x y z`：`x` 优于其余两个，`y` 优于 `z`。 -/
def ord3 (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hX : ∀ w, w = x ∨ w = y ∨ w = z) : LO X where
  rel u w := (u = x ∧ w ≠ x) ∨ (u = y ∧ w = z)
  irrefl u h := by
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact h₂ h₁
    · exact hyz (h₁.symm.trans h₂)
  trans u v w h₁ h₂ := by
    rcases h₁ with ⟨rfl, hv⟩ | ⟨rfl, rfl⟩
    · rcases h₂ with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hv
      · exact Or.inl ⟨rfl, Ne.symm hxz⟩
    · rcases h₂ with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h.symm hxz
      · exact absurd h.symm hyz
  total u w huw := by
    rcases hX u with rfl | rfl | rfl <;> rcases hX w with rfl | rfl | rfl <;> simp_all [Ne.symm]

/-- 推论 42.1：偏好组合 `P^A`，`A` 的成员取 `x y z`，其余选民取 `y x z`。 -/
noncomputable def profA (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hX : ∀ w, w = x ∨ w = y ∨ w = z) (A : Set ℕ) : ℕ → LO X := by
  classical
  exact fun i => if i ∈ A then ord3 hxy hxz hyz hX
    else ord3 (Ne.symm hxy) hyz hxz fun w => (hX w).elim (fun h => Or.inr (Or.inl h)) fun h => h.elim
      (fun h => Or.inl h) fun h => Or.inr (Or.inr h)

/-- 推论 42.1 的证明：`I_{P^A}(x, y) = A`。 -/
theorem voters_profA (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hX : ∀ w, w = x ∨ w = y ∨ w = z) (A : Set ℕ) :
    voters (profA hxy hxz hyz hX A) x y = A := by
  classical
  ext i
  by_cases hi : i ∈ A
  · simp only [voters, profA, mem_ofPred_eq, hi, ↓reduceIte, iff_true]
    exact Or.inl ⟨rfl, Ne.symm hxy⟩
  · simp only [voters, profA, mem_ofPred_eq, hi, ↓reduceIte, iff_false]
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact hxy h
    · exact hyz h

/-- 推论 42.1（可计算的规则都有独裁者）：设 `I = ℕ`，`X = {x, y, z}`，社会福利函数 `F` 满足
Pareto 条件和无关选项独立性。如果有程序 `g`，对每个可计算集合 `A` 和计算 `A` 的特征函数的每个
程序 `e`，`g` 在输入 `e` 上停机，`x F(P^A) y` 时输出 `1`，否则输出 `0`，那么 `F` 有独裁者。 -/
theorem dictator_of_computable (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hX : ∀ w, w = x ∨ w = y ∨ w = z) {F : (ℕ → LO X) → LO X} (hP : Pareto F) (hI : IIA F)
    (hg : ∃ g : ℕ, ∀ e A, ComputesChar e A →
      ((F (profA hxy hxz hyz hX A)).rel x y → 1 ∈ (Denumerable.ofNat Code g).eval e) ∧
        (¬ (F (profA hxy hxz hyz hX A)).rel x y → 0 ∈ (Denumerable.ofNat Code g).eval e)) :
    ∃ d, IsDictator F d := by
  have : Finite X := Finite.of_surjective (fun k : Fin 3 => ![x, y, z] k) fun w => by
    rcases hX w with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have h3 : AtLeastThree X := ⟨x, y, z, hxy, hxz, hyz⟩
  by_contra hd
  -- 如果 `F` 没有独裁者，`𝒟_F` 是非主超滤子（定理 42.1）。
  have hnp : ¬ Ch12.IsPrincipal (decisiveUltrafilter h3 hP hI) :=
    fun h => hd ((exists_dictator_iff_isPrincipal h3 hP hI).2 h)
  -- 由定理 12.1 第 3 条，`𝒟_F` 含有每个补集有限的子集；`∅ ∉ 𝒟_F`。由定理 42.1 第 2 条，
  -- `x F(P^A) y` 当且仅当 `A ∈ 𝒟_F`，所以 `g` 判定 `𝒟_F`，与命题 42.2 矛盾。
  refine not_decidesFamily (decisive F)
    (fun A hA => Ch12.mem_of_compl_finite (decisiveUltrafilter h3 hP hI) hnp hA)
    (isUltrafilterSets_decisive h3 hP hI).1.2.1 ?_
  obtain ⟨g, hg⟩ := hg
  refine ⟨g, fun e A hA => ?_⟩
  have hiff : (F (profA hxy hxz hyz hX A)).rel x y ↔ A ∈ decisive F := by
    rw [rel_iff_mem_decisive h3 hP hI _ hxy, voters_profA]
  exact ⟨fun h => (hg e A hA).1 (hiff.2 h), fun h => (hg e A hA).2 (fun h' => h (hiff.1 h'))⟩

end Corollary

end AC.Ch42
