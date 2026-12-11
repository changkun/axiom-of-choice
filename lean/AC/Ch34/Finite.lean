import AC.Ch34.Specker
import AC.Ch34.Cantor

/-!
# 有限集有良序（推论 34.2 的证明）

推论 34.2 的证明分两段：每个有限集都有良序，对 Frege 自然数归纳；于是全集若有限就有良序，与定理 34.4
第一句矛盾。第一段对任意结构 `(V, mem)` 进行，外延公理、配对公理和用到的分层概括实例是假设：归纳
所用的集合 `{n : n 的每个元素上都有良序}`，`0` 和后继，把 `x` 排在 `A` 的所有元素之后得到的关系，
以及交集。`*_of_model` 说明 `NF` 的每个模型满足这些实例。`universeInfinite_of_speckerNoWellOrder`
说：如果 `NF` 证明全集上没有良序（定理 34.4 第一句），那么 `NF` 证明全集不属于任何 Frege 自然数
（推论 34.2）。定理 34.4 本身没有证明，所以推论 34.2 仍只有陈述。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch34

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open AC.Ch30 (Extensionality IsPair Pairing IsOrdPair Value isPair_unique ordPair_eq_iff
  exists_ordPair)

universe u

section Structure

variable {V : Type u} (mem : V → V → Prop)

/-- 推论 34.2 的证明：`R` 是 `A` 上的良序（第 0.3 节）。 -/
def IsWellOrderOn (R A : V) : Prop :=
  (∀ q, mem q R → ∃ x y, mem x A ∧ mem y A ∧ IsOrdPair mem x y q) ∧
    (∀ x, mem x A → Value mem R x x) ∧
    (∀ x y, Value mem R x y → Value mem R y x → x = y) ∧
    (∀ x y z, Value mem R x y → Value mem R y z → Value mem R x z) ∧
    (∀ x y, mem x A → mem y A → Value mem R x y ∨ Value mem R y x) ∧
    ∀ S, (∃ x, mem x S) → (∀ x, mem x S → mem x A) →
      ∃ a, mem a S ∧ ∀ x, mem x S → Value mem R a x

/-- 推论 34.2 的证明用到的分层概括实例：`{n : n 的每个元素 A 上都有良序}`。 -/
def WellOrderInductionInstance : Prop :=
  ∃ I, ∀ n, mem n I ↔ ∀ A, mem A n → ∃ R, IsWellOrderOn mem R A

/-- 推论 34.2 的证明用到的分层概括实例：`0 = {A : ∀ w, w ∉ A}`。 -/
def FregeZeroInstance : Prop := ∃ z, IsFregeZero mem z

/-- 推论 34.2 的证明用到的分层概括实例：`n` 的后继 `{A ∪ {x} : A ∈ n, x ∉ A}`，参数 `n`。 -/
def FregeSuccInstance : Prop := ∀ n, ∃ s, IsFregeSucc mem s n

/-- 推论 34.2 的证明用到的分层概括实例：`R ∪ {(y, x) : y ∈ A ∪ {x}}`，参数 `R`、`A`、`x`。 -/
def ExtendInstance : Prop :=
  ∀ R A x, ∃ R', ∀ z, mem z R' ↔ mem z R ∨ ∃ y, (mem y A ∨ y = x) ∧ IsOrdPair mem y x z

/-- 推论 34.2 的证明用到的分层概括实例：`S ∩ A`，参数 `S`、`A`。 -/
def InterInstance : Prop := ∀ S A, ∃ T, ∀ x, mem x T ↔ mem x S ∧ mem x A

variable {mem}

/-- 推论 34.2 的证明：`R` 是 `A` 上的良序时，`(a, b) ∈ R` 推出 `a, b ∈ A`。 -/
lemma IsWellOrderOn.mem_of_value (hext : Extensionality mem) {R A a b : V}
    (hR : IsWellOrderOn mem R A) (h : Value mem R a b) : mem a A ∧ mem b A := by
  obtain ⟨q, hq, hqR⟩ := h
  obtain ⟨x, y, hx, hy, hq'⟩ := hR.1 q hqR
  obtain ⟨rfl, rfl⟩ := (ordPair_eq_iff hext hq hq').1 rfl
  exact ⟨hx, hy⟩

/-- 推论 34.2 的证明：扩张后的关系 `R'` 中，`(a, b) ∈ R'` 当且仅当 `(a, b) ∈ R`，或者 `a ∈ A ∪ {x}` 并且
`b = x`。 -/
lemma value_extend_iff (hext : Extensionality mem) (hpair : Pairing mem) {R A x R' : V}
    (hR' : ∀ z, mem z R' ↔ mem z R ∨ ∃ y, (mem y A ∨ y = x) ∧ IsOrdPair mem y x z) (a b : V) :
    Value mem R' a b ↔ Value mem R a b ∨ ((mem a A ∨ a = x) ∧ b = x) := by
  constructor
  · rintro ⟨q, hq, hqR'⟩
    rcases (hR' q).1 hqR' with h | ⟨y, hy, hq'⟩
    · exact Or.inl ⟨q, hq, h⟩
    · obtain ⟨rfl, rfl⟩ := (ordPair_eq_iff hext hq hq').1 rfl
      exact Or.inr ⟨hy, rfl⟩
  · rintro (⟨q, hq, hqR⟩ | ⟨ha, rfl⟩)
    · exact ⟨q, hq, (hR' q).2 (Or.inl hqR)⟩
    · obtain ⟨q, hq⟩ := exists_ordPair hpair a b
      exact ⟨q, hq, (hR' q).2 (Or.inr ⟨a, ha, hq⟩)⟩

/-- 推论 34.2 的证明：`R` 是 `A` 上的良序，`x ∉ A`，`B = A ∪ {x}`。把 `x` 排在 `A` 的所有元素之后，
得到 `B` 上的良序（例 4.3）。 -/
theorem wellOrderOn_extend (hext : Extensionality mem) (hpair : Pairing mem)
    (hinter : InterInstance mem) {R A x B R' : V} (hR : IsWellOrderOn mem R A) (hx : ¬mem x A)
    (hB : ∀ w, mem w B ↔ mem w A ∨ w = x)
    (hR' : ∀ z, mem z R' ↔ mem z R ∨ ∃ y, (mem y A ∨ y = x) ∧ IsOrdPair mem y x z) :
    IsWellOrderOn mem R' B := by
  have hv := value_extend_iff hext hpair hR'
  have hmem := fun {a b : V} (h : Value mem R a b) => hR.mem_of_value hext h
  refine ⟨fun q hq => ?_, fun w hw => ?_, fun a b hab hba => ?_, fun a b c hab hbc => ?_,
    fun a b ha hb => ?_, fun S hS hSB => ?_⟩
  · rcases (hR' q).1 hq with h | ⟨y, hy, hq'⟩
    · obtain ⟨a, b, ha, hb, hq'⟩ := hR.1 q h
      exact ⟨a, b, (hB a).2 (Or.inl ha), (hB b).2 (Or.inl hb), hq'⟩
    · exact ⟨y, x, (hB y).2 hy, (hB x).2 (Or.inr rfl), hq'⟩
  · rcases (hB w).1 hw with h | rfl
    · exact (hv w w).2 (Or.inl (hR.2.1 w h))
    · exact (hv w w).2 (Or.inr ⟨Or.inr rfl, rfl⟩)
  · -- `x` 不属于 `A`，而 `R` 的有序对的分量都属于 `A`。
    rcases (hv a b).1 hab with h | ⟨-, rfl⟩ <;> rcases (hv b a).1 hba with h' | ⟨-, h''⟩
    · exact hR.2.2.1 a b h h'
    · exact absurd (h'' ▸ (hmem h).1) hx
    · exact absurd (hmem h').1 hx
    · exact h''
  · rcases (hv a b).1 hab with h | ⟨ha, hbx⟩ <;> rcases (hv b c).1 hbc with h' | ⟨-, hcx⟩
    · exact (hv a c).2 (Or.inl (hR.2.2.2.1 a b c h h'))
    · exact (hv a c).2 (Or.inr ⟨Or.inl (hmem h).1, hcx⟩)
    · exact absurd (hbx ▸ (hmem h').1) hx
    · exact (hv a c).2 (Or.inr ⟨ha, hcx⟩)
  · rcases (hB a).1 ha with ha | ha <;> rcases (hB b).1 hb with hb | hb
    · exact ((hR.2.2.2.2.1 a b ha hb).imp (fun h => (hv a b).2 (Or.inl h))
        fun h => (hv b a).2 (Or.inl h))
    · exact Or.inl ((hv a b).2 (Or.inr ⟨Or.inl ha, hb⟩))
    · exact Or.inr ((hv b a).2 (Or.inr ⟨Or.inl hb, ha⟩))
    · exact Or.inl ((hv a b).2 (Or.inr ⟨Or.inr ha, hb⟩))
  · -- `S ∩ A` 非空时取它按 `R` 的最小元，否则 `S = {x}`。
    obtain ⟨T, hT⟩ := hinter S A
    by_cases hTne : ∃ t, mem t T
    · obtain ⟨m, hmT, hmin⟩ := hR.2.2.2.2.2 T hTne fun t ht => ((hT t).1 ht).2
      refine ⟨m, ((hT m).1 hmT).1, fun s hs => ?_⟩
      rcases (hB s).1 (hSB s hs) with h | rfl
      · exact (hv m s).2 (Or.inl (hmin s ((hT s).2 ⟨hs, h⟩)))
      · exact (hv m s).2 (Or.inr ⟨Or.inl ((hT m).1 hmT).2, rfl⟩)
    · have honly : ∀ s, mem s S → s = x := fun s hs =>
        ((hB s).1 (hSB s hs)).resolve_left fun h => hTne ⟨s, (hT s).2 ⟨hs, h⟩⟩
      obtain ⟨s, hs⟩ := hS
      obtain rfl := honly s hs
      exact ⟨s, hs, fun t ht => honly t ht ▸ (hv s s).2 (Or.inr ⟨Or.inr rfl, rfl⟩)⟩

/-- 推论 34.2 的证明第一段：每个有限集都有良序。对 Frege 自然数归纳，归纳的条件"`n` 的每个元素上
都有良序"是分层公式。 -/
theorem wellOrderOn_of_fregeNat (hext : Extensionality mem) (hpair : Pairing mem)
    (hind : WellOrderInductionInstance mem) (hzero : FregeZeroInstance mem)
    (hsucc : FregeSuccInstance mem) (hextend : ExtendInstance mem) (hinter : InterInstance mem)
    {n : V} (hn : IsFregeNat mem n) : ∀ A, mem A n → ∃ R, IsWellOrderOn mem R A := by
  obtain ⟨I, hI⟩ := hind
  refine (hI n).1 (hn I ⟨?_, fun m hm => ?_⟩)
  · -- `0` 的唯一元素 `∅` 上，`∅` 本身就是良序。
    obtain ⟨z, hz⟩ := hzero
    refine ⟨z, (hI z).2 fun A hA => ⟨A, ?_⟩, hz⟩
    have he : ∀ w, ¬mem w A := (hz A).1 hA
    refine ⟨fun q hq => (he q hq).elim, fun w hw => (he w hw).elim, ?_, ?_, fun a _ ha => ?_,
      fun S ⟨s, hs⟩ hSA => (he s (hSA s hs)).elim⟩
    · rintro a b ⟨q, -, hq⟩
      exact (he q hq).elim
    · rintro a b c ⟨q, -, hq⟩
      exact (he q hq).elim
    · exact (he a ha).elim
  · -- `n` 的后继的元素是 `A ∪ {x}`，把 `x` 排在 `A` 的所有元素之后。
    obtain ⟨s, hs⟩ := hsucc m
    refine ⟨s, (hI s).2 fun B hBs => ?_, hs⟩
    obtain ⟨A, hAm, x, hx, hB⟩ := (hs B).1 hBs
    obtain ⟨R, hR⟩ := (hI m).1 hm A hAm
    obtain ⟨R', hR'⟩ := hextend R A x
    exact ⟨R', wellOrderOn_extend hext hpair hinter hR hx hB hR'⟩

/-- 推论 34.2 的证明第二段：全集上没有良序时，全集不属于任何 Frege 自然数。 -/
theorem univ_not_mem_fregeNat (hext : Extensionality mem) (hpair : Pairing mem)
    (hind : WellOrderInductionInstance mem) (hzero : FregeZeroInstance mem)
    (hsucc : FregeSuccInstance mem) (hextend : ExtendInstance mem) (hinter : InterInstance mem)
    (hU : UnivInstance mem) (hno : ¬∃ R, IsWellOrderOfUniv mem R) :
    ∃ v, (∀ x, mem x v) ∧ ∀ n, IsFregeNat mem n → ¬mem v n := by
  obtain ⟨v, hv⟩ := hU
  have hv' : ∀ x, mem x v := fun x => (hv x).2 rfl
  refine ⟨v, hv', fun n hn hvn => hno ?_⟩
  obtain ⟨R, h1, h2, h3, h4, h5, h6⟩ :=
    wellOrderOn_of_fregeNat hext hpair hind hzero hsucc hextend hinter hn v hvn
  exact ⟨R, fun q hq => (h1 q hq).imp fun x ⟨y, _, _, h⟩ => ⟨y, h⟩, fun x => h2 x (hv' x), h3, h4,
    fun x y => h5 x y (hv' x) (hv' y), fun S hS => h6 S hS fun x _ => hv' x⟩

end Structure

/-! ### `NF` 的模型满足这些实例 -/

section model

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* NF]

set_option maxHeartbeats 2000000 in
/-- 推论 34.2 的证明：归纳所用的公式"`n` 的每个元素 `A` 上都有良序"是分层的，`A` 的元素在第 0 层时，
`A` 在第 1 层，`n` 在第 2 层，`R` 在第 3 层；`NF` 的模型满足这个实例。 -/
lemma wellOrderInductionInstance_of_model : WellOrderInductionInstance (V := V) (· ∈ ·) := by
  obtain ⟨I, hI⟩ := comprehension_eval (V := V)
    (“n. ∀ A, A ∈ n → ∃ R, (∀ q, q ∈ R → ∃ x y, x ∈ A ∧ y ∈ A ∧ (∃ s t, (∀ w, w ∈ s ↔ w = x ∨ w = x) ∧ (∀ w, w ∈ t ↔ w = x ∨ w = y) ∧ (∀ w, w ∈ q ↔ w = s ∨ w = t))) ∧
        (∀ x, x ∈ A → (∃ q, (∃ s t, (∀ w, w ∈ s ↔ w = x ∨ w = x) ∧ (∀ w, w ∈ t ↔ w = x ∨ w = x) ∧ (∀ w, w ∈ q ↔ w = s ∨ w = t)) ∧ q ∈ R)) ∧
        (∀ x y, (∃ q, (∃ s t, (∀ w, w ∈ s ↔ w = x ∨ w = x) ∧ (∀ w, w ∈ t ↔ w = x ∨ w = y) ∧ (∀ w, w ∈ q ↔ w = s ∨ w = t)) ∧ q ∈ R) → (∃ q, (∃ s t, (∀ w, w ∈ s ↔ w = y ∨ w = y) ∧ (∀ w, w ∈ t ↔ w = y ∨ w = x) ∧ (∀ w, w ∈ q ↔ w = s ∨ w = t)) ∧ q ∈ R) → x = y) ∧
        (∀ x y z, (∃ q, (∃ s t, (∀ w, w ∈ s ↔ w = x ∨ w = x) ∧ (∀ w, w ∈ t ↔ w = x ∨ w = y) ∧ (∀ w, w ∈ q ↔ w = s ∨ w = t)) ∧ q ∈ R) → (∃ q, (∃ s t, (∀ w, w ∈ s ↔ w = y ∨ w = y) ∧ (∀ w, w ∈ t ↔ w = y ∨ w = z) ∧ (∀ w, w ∈ q ↔ w = s ∨ w = t)) ∧ q ∈ R) →
          (∃ q, (∃ s t, (∀ w, w ∈ s ↔ w = x ∨ w = x) ∧ (∀ w, w ∈ t ↔ w = x ∨ w = z) ∧ (∀ w, w ∈ q ↔ w = s ∨ w = t)) ∧ q ∈ R)) ∧
        (∀ x y, x ∈ A → y ∈ A → (∃ q, (∃ s t, (∀ w, w ∈ s ↔ w = x ∨ w = x) ∧ (∀ w, w ∈ t ↔ w = x ∨ w = y) ∧ (∀ w, w ∈ q ↔ w = s ∨ w = t)) ∧ q ∈ R) ∨ (∃ q, (∃ s t, (∀ w, w ∈ s ↔ w = y ∨ w = y) ∧ (∀ w, w ∈ t ↔ w = y ∨ w = x) ∧ (∀ w, w ∈ q ↔ w = s ∨ w = t)) ∧ q ∈ R)) ∧
        ∀ S, (∃ x, x ∈ S) → (∀ x, x ∈ S → x ∈ A) → ∃ a, a ∈ S ∧ ∀ x, x ∈ S → (∃ q, (∃ s t, (∀ w, w ∈ s ↔ w = a ∨ w = a) ∧ (∀ w, w ∈ t ↔ w = a ∨ w = x) ∧ (∀ w, w ∈ q ↔ w = s ∨ w = t)) ∧ q ∈ R)” : SetTheorySemiproposition 1)
    ⟨2, fun _ => 0, by simp⟩ (fun _ => Classical.arbitrary V)
  exact ⟨I, fun n => by simpa [IsWellOrderOn, IsPair, IsOrdPair, Value] using hI n⟩

/-- 推论 34.2 的证明：`0 = {A : ∀ w, w ∉ A}` 的公式是分层的；`NF` 的模型满足这个实例。 -/
lemma fregeZeroInstance_of_model : FregeZeroInstance (V := V) (· ∈ ·) := by
  obtain ⟨z, hz⟩ := comprehension_eval (V := V) (“A. ∀ w, w ∉ A” : SetTheorySemiproposition 1)
    ⟨1, fun _ => 0, by simp⟩ (fun _ => Classical.arbitrary V)
  exact ⟨z, fun A => by simpa using hz A⟩

/-- 推论 34.2 的证明：后继的公式是分层的，`A ∪ {x}` 与 `A` 同层（34.4 节）；`NF` 的模型满足这个实例。 -/
lemma fregeSuccInstance_of_model : FregeSuccInstance (V := V) (· ∈ ·) := by
  intro n
  obtain ⟨s, hs⟩ := comprehension_eval (V := V)
    (“B. ∃ A, A ∈ &0 ∧ ∃ x, x ∉ A ∧ ∀ w, w ∈ B ↔ w ∈ A ∨ w = x” : SetTheorySemiproposition 1)
    ⟨1, fun _ => 2, by simp⟩ (fun _ => n)
  exact ⟨s, fun B => by simpa using hs B⟩

/-- 推论 34.2 的证明：`R ∪ {(y, x) : y ∈ A ∪ {x}}` 的公式是分层的，`x`、`y` 在第 0 层，有序对在第 2 层，
`R` 在第 3 层；`NF` 的模型满足这个实例。 -/
lemma extendInstance_of_model : ExtendInstance (V := V) (· ∈ ·) := by
  intro R A x
  obtain ⟨R', hR'⟩ := comprehension_eval (V := V)
    (“z. z ∈ &0 ∨ ∃ y, (y ∈ &1 ∨ y = &2) ∧ (∃ s t, (∀ w, w ∈ s ↔ w = y ∨ w = y) ∧ (∀ w, w ∈ t ↔ w = y ∨ w = &2) ∧ (∀ w, w ∈ z ↔ w = s ∨ w = t))” : SetTheorySemiproposition 1)
    ⟨2, fun i => if i = 0 then 3 else if i = 1 then 1 else 0, by simp⟩
    (fun i => if i = 0 then R else if i = 1 then A else x)
  exact ⟨R', fun z => by simpa [IsPair, IsOrdPair] using hR' z⟩

/-- 推论 34.2 的证明：`S ∩ A` 的公式是分层的；`NF` 的模型满足这个实例。 -/
lemma interInstance_of_model : InterInstance (V := V) (· ∈ ·) := by
  intro S A
  obtain ⟨T, hT⟩ := comprehension_eval (V := V) (“x. x ∈ &0 ∧ x ∈ &1” : SetTheorySemiproposition 1)
    ⟨0, fun _ => 1, by simp⟩ (fun i => if i = 0 then S else A)
  exact ⟨T, fun x => by simpa using hT x⟩

end model

/-- 推论 34.2 由定理 34.4 第一句得到：如果 `NF` 证明全集上没有良序，那么 `NF` 证明全集不属于任何
Frege 自然数。证明照正文：在 `NF` 的模型中，有限集都有良序，全集若有限就有良序。 -/
theorem universeInfinite_of_speckerNoWellOrder (h : SpeckerNoWellOrder) : UniverseInfinite := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ hV => ?_
  have hno := (models_noWellOrder_iff (V := V)).1 (models_of_provable hV h)
  rw [models_universeInfinite_iff]
  exact univ_not_mem_fregeNat extensionality_of_model pairing_of_model
    wellOrderInductionInstance_of_model fregeZeroInstance_of_model fregeSuccInstance_of_model
    extendInstance_of_model interInstance_of_model univInstance_of_model hno

end AC.Ch34
