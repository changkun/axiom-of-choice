import AC.Ch34.Formulas

/-!
# 分层的 Cantor 定理（定理 34.3、推论 34.1）

正文的论证对任意结构 `(V, mem)` 进行，外延公理、配对公理和用到的分层概括实例都是假设。
对角线集合 `D = {a : a ∈ A ∧ ∃ u Y, u = {a} ∧ (u, Y) ∈ g ∧ a ∉ Y}` 是实例 `DiagonalInstance`；
`diagonalInstance_of_model` 等说明 `NF` 的每个模型满足这些实例，其中的公式由 Lean 检查为分层的。
定理 34.3 的假设可以同时成立，见 `Models.lean` 中的 `zfset_cantor_instances`。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch34

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open AC.Ch30 (Extensionality IsPair Pairing IsOrdPair Value IsFunctionOn isPair_unique
  ordPair_eq_iff exists_ordPair)

universe u

section Structure

variable {V : Type u} (mem : V → V → Prop)

/-- 定理 34.3 的证明用到的分层概括实例：对 `A` 和 `g`，
`D = {a : a ∈ A ∧ ∃ u Y, u = {a} ∧ (u, Y) ∈ g ∧ a ∉ Y}`。 -/
def DiagonalInstance : Prop :=
  ∀ A g, ∃ D, ∀ a, mem a D ↔ mem a A ∧ ∃ u Y, IsPair mem a a u ∧ Value mem g u Y ∧ ¬mem a Y

variable {mem}

/-- 定理 34.3 第一句前一半：没有从 `𝒫₁(A)` 到 `𝒫(A)` 的满射。 -/
theorem no_surjection_singletons_power (hext : Extensionality mem) (hdiag : DiagonalInstance mem)
    {A P1 PA g : V} (h1 : IsSingletonsOf mem A P1) (hP : IsPowerOf mem A PA)
    (hg : IsFunctionFromTo mem g P1 PA) : ¬IsSurjectiveOnto mem g PA := by
  intro hsurj
  -- 对角线集合 `D` 是 `A` 的子集，属于 `𝒫(A)`。
  obtain ⟨D, hD⟩ := hdiag A g
  have hDP : mem D PA := (hP D).2 fun a ha => ((hD a).1 ha).1
  -- `g` 是满射，有 `u ∈ 𝒫₁(A)` 使 `g(u) = D`，`u = {d}`，`d ∈ A`。
  obtain ⟨u, hu⟩ := hsurj D hDP
  obtain ⟨d, hdA, hdu⟩ := (h1 u).1 (value_mem_dom hext hg.1 hu)
  -- `d ∈ D` 当且仅当 `d ∉ g({d}) = D`。
  have key : mem d D ↔ ¬mem d D := by
    constructor
    · intro hd
      obtain ⟨-, u', Y, hu', hY, hdY⟩ := (hD d).1 hd
      obtain rfl : u' = u := isPair_unique hext hu' hdu
      obtain rfl : Y = D := value_unique hext hg.1 hY hu
      exact hdY
    · intro hd
      exact (hD d).2 ⟨hdA, u, D, hdu, hu, hd⟩
  exact iff_not_self key

/-- 定理 34.3：没有从 `𝒫₁(A)` 到 `𝒫(A)` 的满射，并且 `|𝒫₁(A)| < |𝒫(A)|`，即 `|𝒫₁(A)| ≤ |𝒫(A)|` 而两者
不等势。`𝒫₁(A)` 上的恒等函数由分层公式给出。 -/
theorem stratified_cantor (hext : Extensionality mem) (hpair : Pairing mem)
    (hdiag : DiagonalInstance mem) (hid : IdentityInstance mem) {A P1 PA : V}
    (h1 : IsSingletonsOf mem A P1) (hP : IsPowerOf mem A PA) :
    (¬∃ g, IsFunctionFromTo mem g P1 PA ∧ IsSurjectiveOnto mem g PA) ∧
      CardLe mem P1 PA ∧ ¬Equinum mem P1 PA := by
  have hno : ¬∃ g, IsFunctionFromTo mem g P1 PA ∧ IsSurjectiveOnto mem g PA :=
    fun ⟨g, hg, hs⟩ => no_surjection_singletons_power hext hdiag h1 hP hg hs
  refine ⟨hno, cardLe_of_subset hext hpair hid fun u hu => ?_, ?_⟩
  · -- `𝒫₁(A) ⊆ 𝒫(A)`：`{a}` 的元素只有 `a`，它属于 `A`。
    obtain ⟨a, ha, hau⟩ := (h1 u).1 hu
    exact (hP u).2 fun w hw => ((hau w).1 hw).elim (· ▸ ha) (· ▸ ha)
  · -- 双射是满射。
    rintro ⟨g, hg, -, hs⟩
    exact hno ⟨g, hg, hs⟩

/-- 推论 34.1 第 1 条：全集 `V` 存在，`|𝒫₁(V)| < |V|`，并且 `𝒫(V) = V`（定理 34.1 第 4 条），
所以 `2^{T(|V|)} = |𝒫(V)| = |V|`。 -/
theorem singletons_univ_lt (hext : Extensionality mem) (hpair : Pairing mem)
    (hdiag : DiagonalInstance mem) (hid : IdentityInstance mem) (hU : UnivInstance mem)
    (hS : SingletonsInstance mem) (hP : PowerInstance mem) :
    ∃ v, (∀ x, mem x v) ∧ ∃ P1, IsSingletonsOf mem v P1 ∧
      (CardLe mem P1 v ∧ ¬Equinum mem P1 v) ∧ ∃ p, IsPowerOf mem v p ∧ p = v := by
  obtain ⟨v, hv, p, hp, rfl⟩ := power_univ_eq hext hU hP
  obtain ⟨P1, h1⟩ := hS p
  -- 对 `A = V` 用定理 34.3，再用 `𝒫(V) = V`。
  exact ⟨p, hv, P1, h1, (stratified_cantor hext hpair hdiag hid h1 hp).2, p, hp, rfl⟩

/-- 推论 34.1 第 2 条所用：若全体有序对 `(x, {x})` 组成集合 `S`，则 `(x, y) ∈ S` 当且仅当 `y = {x}`。 -/
lemma value_singleton_graph_iff (hext : Extensionality mem) (hpair : Pairing mem) {S : V}
    (hS : ∀ z, mem z S ↔ ∃ x s, IsPair mem x x s ∧ IsOrdPair mem x s z) (x y : V) :
    Value mem S x y ↔ IsPair mem x x y := by
  constructor
  · rintro ⟨q, hq, hqS⟩
    obtain ⟨x', s, hs, hq'⟩ := (hS q).1 hqS
    obtain ⟨rfl, rfl⟩ := (ordPair_eq_iff hext hq hq').1 rfl
    exact hs
  · intro h
    obtain ⟨q, hq⟩ := exists_ordPair hpair x y
    exact ⟨q, hq, (hS q).2 ⟨x, y, h, hq⟩⟩

/-- 推论 34.1 第 2 条：没有从 `V` 到 `𝒫₁(V)` 的双射；特别地，没有一个集合恰好由全体有序对
`(x, {x})` 组成。 -/
theorem no_bijection_univ_singletons (hext : Extensionality mem) (hpair : Pairing mem)
    (hdiag : DiagonalInstance mem) (hid : IdentityInstance mem) (hU : UnivInstance mem)
    (hS : SingletonsInstance mem) (hP : PowerInstance mem) (hswap : SwapInstance mem) :
    (∃ v, (∀ x, mem x v) ∧ ∃ P1, IsSingletonsOf mem v P1 ∧ ¬Equinum mem v P1) ∧
      ¬∃ S, ∀ z, mem z S ↔ ∃ x s, IsPair mem x x s ∧ IsOrdPair mem x s z := by
  obtain ⟨v, hv, P1, h1, ⟨-, hlt⟩, -⟩ := singletons_univ_lt hext hpair hdiag hid hU hS hP
  -- 由第 1 条：从 `V` 到 `𝒫₁(V)` 的双射的逆是从 `𝒫₁(V)` 到 `V` 的双射。
  have hno : ¬Equinum mem v P1 := fun h => hlt (h.symm hext hpair hswap)
  refine ⟨⟨v, hv, P1, h1, hno⟩, ?_⟩
  rintro ⟨S, hS⟩
  have hval := value_singleton_graph_iff hext hpair hS
  -- 这样的集合就是从 `V` 到 `𝒫₁(V)` 的双射。
  refine hno ⟨S, ⟨⟨fun q hq => ?_, fun x _ => ?_⟩, fun x y h => ?_⟩, fun x x' y h h' => ?_,
    fun y hy => ?_⟩
  · obtain ⟨x, s, -, hq⟩ := (hS q).1 hq
    exact ⟨x, s, hv x, hq⟩
  · obtain ⟨s, hs⟩ := hpair x x
    exact ⟨s, (hval x s).2 hs, fun y hy => isPair_unique hext ((hval x y).1 hy) hs⟩
  · exact (h1 y).2 ⟨x, hv x, (hval x y).1 h⟩
  · exact eq_of_singleton_eq ((hval x y).1 h) ((hval x' y).1 h')
  · obtain ⟨a, -, ha⟩ := (h1 y).1 hy
    exact ⟨a, (hval a y).2 ha⟩

end Structure

/-! ### Cantor 的对角线集合 -/

/-- 34.3 节：Cantor 定理的对角线集合 `{x ∈ X : x ∉ f(x)}` 的公式 `x ∈ X ∧ ∃ Y, (x, Y) ∈ f ∧ x ∉ Y`
不分层：有序对 `(x, Y)` 要求 `τ(Y) = τ(x)`，`x ∉ Y` 要求 `τ(Y) = τ(x) + 1`。`f` 是参数 `&0`，`X` 是 `&1`。 -/
theorem not_stratified_cantor_diagonal :
    ¬Stratified (“x. x ∈ &1 ∧ ∃ Y, (∃ q, (∃ s t, (∀ w, w ∈ s ↔ w = x ∨ w = x) ∧
      (∀ w, w ∈ t ↔ w = x ∨ w = Y) ∧ (∀ w, w ∈ q ↔ w = s ∨ w = t)) ∧ q ∈ &0) ∧ x ∉ Y” :
      SetTheorySemiproposition 1) := by
  rintro ⟨k, f, h⟩
  simp at h

/-! ### `NF` 的模型满足这些实例 -/

section model

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* NF]

/-- 定义 34.3 第 2 条：`𝒫₁(A)` 的公式 `∃ a, a ∈ A ∧ y = {a}` 是分层的，取 `τ(a) = 0`，
`τ(A) = τ(y) = 1`；`NF` 的模型满足这个实例。 -/
lemma singletonsInstance_of_model : SingletonsInstance (V := V) (· ∈ ·) := by
  intro A
  obtain ⟨y, hy⟩ := comprehension_eval (V := V)
    (“y. ∃ a, a ∈ &0 ∧ ∀ w, w ∈ y ↔ w = a ∨ w = a” : SetTheorySemiproposition 1)
    ⟨1, fun _ => 1, by simp⟩ (fun _ => A)
  exact ⟨y, fun x => by simpa [IsPair] using hy x⟩

/-- 定理 34.3：对角线集合的公式是分层的，取 `τ(a) = 0`，`τ(A) = τ(u) = τ(Y) = 1`，有序对 `(u, Y)` 在
第 3 层，`τ(g) = 4`；`NF` 的模型满足这个实例。 -/
lemma diagonalInstance_of_model : DiagonalInstance (V := V) (· ∈ ·) := by
  intro A g
  obtain ⟨y, hy⟩ := comprehension_eval (V := V)
    (“a. a ∈ &0 ∧ ∃ u Y, (∀ w, w ∈ u ↔ w = a ∨ w = a) ∧
      (∃ q, (∃ s t, (∀ w, w ∈ s ↔ w = u ∨ w = u) ∧ (∀ w, w ∈ t ↔ w = u ∨ w = Y) ∧
        (∀ w, w ∈ q ↔ w = s ∨ w = t)) ∧ q ∈ &1) ∧ a ∉ Y” : SetTheorySemiproposition 1)
    ⟨0, fun i => if i = 0 then 1 else 4, by simp⟩
    (fun i => if i = 0 then A else g)
  exact ⟨y, fun x => by simpa [IsPair, IsOrdPair, Value] using hy x⟩

/-- 定理 34.3：恒等函数 `{z : ∃ u, u ∈ c ∧ z = (u, u)}` 的公式是分层的；`NF` 的模型满足这个实例。 -/
lemma identityInstance_of_model : IdentityInstance (V := V) (· ∈ ·) := by
  intro c
  obtain ⟨y, hy⟩ := comprehension_eval (V := V)
    (“z. ∃ u, u ∈ &0 ∧ ∃ s t, (∀ w, w ∈ s ↔ w = u ∨ w = u) ∧ (∀ w, w ∈ t ↔ w = u ∨ w = u) ∧
        (∀ w, w ∈ z ↔ w = s ∨ w = t)” : SetTheorySemiproposition 1)
    ⟨2, fun _ => 1, by simp⟩
    (fun _ => c)
  exact ⟨y, fun x => by simpa [IsPair, IsOrdPair] using hy x⟩

/-- 推论 34.1 第 2 条：交换分量的公式 `∃ a b, (a, b) ∈ f ∧ z = (b, a)` 是分层的，`a`、`b` 同层；
`NF` 的模型满足这个实例。 -/
lemma swapInstance_of_model : SwapInstance (V := V) (· ∈ ·) := by
  intro f
  obtain ⟨y, hy⟩ := comprehension_eval (V := V)
    (“z. ∃ a b, (∃ q, (∃ s t, (∀ w, w ∈ s ↔ w = a ∨ w = a) ∧ (∀ w, w ∈ t ↔ w = a ∨ w = b) ∧
        (∀ w, w ∈ q ↔ w = s ∨ w = t)) ∧ q ∈ &0) ∧
      ∃ s t, (∀ w, w ∈ s ↔ w = b ∨ w = b) ∧ (∀ w, w ∈ t ↔ w = b ∨ w = a) ∧
        (∀ w, w ∈ z ↔ w = s ∨ w = t)” : SetTheorySemiproposition 1)
    ⟨2, fun _ => 3, by simp⟩
    (fun _ => f)
  exact ⟨y, fun x => by simpa [IsPair, IsOrdPair, Value] using hy x⟩

end model

/-! ### `NF` 证明的句子 -/

/-- 定理 34.3：`NF` 证明对每个集合 `A`，`𝒫₁(A)` 和 `𝒫(A)` 存在，没有从 `𝒫₁(A)` 到 `𝒫(A)` 的满射，
并且 `|𝒫₁(A)| < |𝒫(A)|`。 -/
theorem nf_proves_stratified_cantor :
    NF ⊢ (“∀ A, ∃ P1 PA, !isSingletonsOfF A P1 ∧ !isPowerOfF A PA ∧
      (¬∃ g, !isFunctionFromToF g P1 PA ∧ !isSurjectiveOntoF g PA) ∧
      !cardLeF P1 PA ∧ ¬!equinumF P1 PA” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff]
  intro A
  obtain ⟨P1, h1⟩ := singletonsInstance_of_model (V := V) A
  obtain ⟨PA, hP⟩ := powerInstance_of_model (V := V) A
  have h := stratified_cantor extensionality_of_model pairing_of_model
    diagonalInstance_of_model identityInstance_of_model h1 hP
  refine ⟨P1, h1, PA, hP, ?_, h.2⟩
  intro g
  exact not_and_or.mp fun hg => h.1 ⟨g, hg⟩

/-- 推论 34.1 第 1 条：`NF` 证明全集 `v` 存在，`|𝒫₁(v)| < |v|`，并且 `𝒫(v) = v`。 -/
theorem nf_proves_singletons_univ_lt :
    NF ⊢ (“∃ v, (∀ x, x ∈ v) ∧ ∃ P1, !isSingletonsOfF v P1 ∧ (!cardLeF P1 v ∧ ¬!equinumF P1 v) ∧
      ∃ p, !isPowerOfF v p ∧ p = v” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff]
  obtain ⟨v, hv, P1, h1, hlt, p, hp, rfl⟩ := singletons_univ_lt extensionality_of_model
    pairing_of_model diagonalInstance_of_model identityInstance_of_model univInstance_of_model
    singletonsInstance_of_model powerInstance_of_model (V := V)
  exact ⟨p, hv, P1, h1, hlt, hp⟩

/-- 推论 34.1 第 2 条：`NF` 证明没有从 `V` 到 `𝒫₁(V)` 的双射，也没有一个集合恰好由全体有序对
`(x, {x})` 组成。 -/
theorem nf_proves_no_bijection_univ_singletons :
    NF ⊢ (“(∃ v, (∀ x, x ∈ v) ∧ ∃ P1, !isSingletonsOfF v P1 ∧ ¬!equinumF v P1) ∧
      ¬∃ S, ∀ z, z ∈ S ↔ ∃ x s, !isPairF s x x ∧ !isOrdPairF z x s” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp only [models_iff]
  have h := no_bijection_univ_singletons extensionality_of_model pairing_of_model
    diagonalInstance_of_model identityInstance_of_model univInstance_of_model
    singletonsInstance_of_model powerInstance_of_model swapInstance_of_model (V := V)
  simpa using h

end AC.Ch34
