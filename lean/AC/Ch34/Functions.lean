import AC.Ch34.Sets

/-!
# 单元素集、函数与等势（34.3 节所用）

在第 30 章的写法中，`IsPair mem a b c` 说 `c = {a, b}`，`IsOrdPair mem a b p` 说 `p = (a, b)`，
`Value mem f x y` 说 `(x, y) ∈ f`，`IsFunctionOn mem f d` 说 `f` 是定义域为 `d` 的函数。本文件补上
34.3 节用到的几个说法：`𝒫₁(A)`、`𝒫(A)`、从 `X` 到 `Y` 的函数、单射、满射、`|X| ≤ |Y|` 和 `X ≈ Y`
（定义 0.5.1），以及两个分层概括的实例：交换有序对的两个分量，`c` 上的恒等函数。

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

/-- 定义 34.3 第 2 条：`c = 𝒫₁(A)`，`c` 的元素恰好是 `A` 的元素的单元素集。 -/
def IsSingletonsOf (A c : V) : Prop := ∀ y, mem y c ↔ ∃ a, mem a A ∧ IsPair mem a a y

/-- 定理 34.1 第 2 条：`c = 𝒫(A)`，`c` 的元素恰好是 `A` 的子集。 -/
def IsPowerOf (A c : V) : Prop := ∀ y, mem y c ↔ ∀ w, mem w y → mem w A

/-- 第 0.3 节：`f` 是从 `X` 到 `Y` 的函数。 -/
def IsFunctionFromTo (f X Y : V) : Prop :=
  IsFunctionOn mem f X ∧ ∀ x y, Value mem f x y → mem y Y

/-- 第 0.3 节：`f` 是单射。 -/
def IsInjective (f : V) : Prop := ∀ x x' y, Value mem f x y → Value mem f x' y → x = x'

/-- 第 0.3 节：`f` 的值取遍 `Y` 的每个元素。 -/
def IsSurjectiveOnto (f Y : V) : Prop := ∀ y, mem y Y → ∃ x, Value mem f x y

/-- 定义 0.5.1：`|X| ≤ |Y|`，有从 `X` 到 `Y` 的单射。 -/
def CardLe (X Y : V) : Prop := ∃ f, IsFunctionFromTo mem f X Y ∧ IsInjective mem f

/-- 定义 0.5.1：`X ≈ Y`，有从 `X` 到 `Y` 的双射。 -/
def Equinum (X Y : V) : Prop :=
  ∃ f, IsFunctionFromTo mem f X Y ∧ IsInjective mem f ∧ IsSurjectiveOnto mem f Y

/-- 定义 34.3 第 2 条用到的分层概括实例：`𝒫₁(A) = {y : ∃ a, a ∈ A ∧ y = {a}}`，参数 `A`。 -/
def SingletonsInstance : Prop := ∀ A, ∃ c, IsSingletonsOf mem A c

/-- 推论 34.1 第 2 条用到的分层概括实例：`{z : ∃ a b, (a, b) ∈ f ∧ z = (b, a)}`，参数 `f`。 -/
def SwapInstance : Prop :=
  ∀ f, ∃ g, ∀ z, mem z g ↔ ∃ a b, Value mem f a b ∧ IsOrdPair mem b a z

/-- 定理 34.3 的证明用到的分层概括实例：`c` 上的恒等函数 `{z : ∃ u, u ∈ c ∧ z = (u, u)}`，参数 `c`。 -/
def IdentityInstance : Prop := ∀ c, ∃ i, ∀ z, mem z i ↔ ∃ u, mem u c ∧ IsOrdPair mem u u z

variable {mem}

/-- 34.3 节所用：`{a} = {b}` 推出 `a = b`。 -/
lemma eq_of_singleton_eq {a b s : V} (ha : IsPair mem a a s) (hb : IsPair mem b b s) : a = b :=
  ((hb a).1 ((ha a).2 (Or.inl rfl))).elim id id

/-- 34.3 节所用：`(x, y) ∈ f` 时 `x` 属于 `f` 的定义域。 -/
lemma value_mem_dom (hext : Extensionality mem) {f d x y : V} (hf : IsFunctionOn mem f d)
    (h : Value mem f x y) : mem x d := by
  obtain ⟨q, hq, hqf⟩ := h
  obtain ⟨x', y', hx', hq'⟩ := hf.1 q hqf
  exact ((ordPair_eq_iff hext hq hq').1 rfl).1 ▸ hx'

/-- 34.3 节所用：函数在一点的值只有一个。 -/
lemma value_unique (hext : Extensionality mem) {f d x y y' : V} (hf : IsFunctionOn mem f d)
    (h : Value mem f x y) (h' : Value mem f x y') : y = y' := by
  obtain ⟨z, -, hz⟩ := hf.2 x (value_mem_dom hext hf h)
  exact (hz y h).trans (hz y' h').symm

/-- 34.3 节所用：由配对公理，`(x, y)` 存在；`(x, y)` 属于 `f` 当且仅当 `(x, y) ∈ f`。 -/
lemma value_of_mem (hext : Extensionality mem) {f x y q : V} (hq : IsOrdPair mem x y q)
    (h : Value mem f x y) : mem q f := by
  obtain ⟨q', hq', hq'f⟩ := h
  exact ((ordPair_eq_iff hext hq hq').2 ⟨rfl, rfl⟩) ▸ hq'f

/-- 推论 34.1 第 2 条所用：交换两个分量所得的 `g` 中，`(y, x) ∈ g` 当且仅当 `(x, y) ∈ f`。 -/
lemma value_swap_iff (hext : Extensionality mem) (hpair : Pairing mem) {f g : V}
    (hg : ∀ z, mem z g ↔ ∃ a b, Value mem f a b ∧ IsOrdPair mem b a z) (x y : V) :
    Value mem g y x ↔ Value mem f x y := by
  constructor
  · rintro ⟨q, hq, hqg⟩
    obtain ⟨a, b, hab, hq'⟩ := (hg q).1 hqg
    obtain ⟨rfl, rfl⟩ := (ordPair_eq_iff hext hq hq').1 rfl
    exact hab
  · intro h
    obtain ⟨q, hq⟩ := exists_ordPair hpair y x
    exact ⟨q, hq, (hg q).2 ⟨x, y, h, hq⟩⟩

/-- 推论 34.1 第 2 条所用：`X ≈ Y` 推出 `Y ≈ X`。逆映射 `{(b, a) : (a, b) ∈ f}` 由分层公式给出。 -/
theorem Equinum.symm (hext : Extensionality mem) (hpair : Pairing mem) (hswap : SwapInstance mem)
    {X Y : V} (h : Equinum mem X Y) : Equinum mem Y X := by
  obtain ⟨f, ⟨hfun, hfY⟩, hinj, hsurj⟩ := h
  obtain ⟨g, hg⟩ := hswap f
  have hv := value_swap_iff hext hpair hg
  refine ⟨g, ⟨⟨fun q hq => ?_, fun y hy => ?_⟩, fun y x h => ?_⟩, fun y y' x h h' => ?_, fun x hx => ?_⟩
  · -- `g` 的元素是有序对 `(b, a)`，`b ∈ Y`。
    obtain ⟨a, b, hab, hq⟩ := (hg q).1 hq
    exact ⟨b, a, hfY a b hab, hq⟩
  · -- `y ∈ Y` 是某个 `f(x)`，`g(y) = x`，由 `f` 是单射，这样的 `x` 只有一个。
    obtain ⟨x, hx⟩ := hsurj y hy
    exact ⟨x, (hv x y).2 hx, fun x' hx' => hinj x' x y ((hv x' y).1 hx') hx⟩
  · exact value_mem_dom hext hfun ((hv x y).1 h)
  · exact value_unique hext hfun ((hv x y).1 h) ((hv x y').1 h')
  · obtain ⟨y, hy, -⟩ := hfun.2 x hx
    exact ⟨y, (hv x y).2 hy⟩

/-- 定理 34.3 所用：`c` 上的恒等函数 `i` 中，`(u, y) ∈ i` 当且仅当 `u ∈ c` 并且 `y = u`。 -/
lemma value_identity_iff (hext : Extensionality mem) (hpair : Pairing mem) {c i : V}
    (hi : ∀ z, mem z i ↔ ∃ u, mem u c ∧ IsOrdPair mem u u z) (u y : V) :
    Value mem i u y ↔ mem u c ∧ y = u := by
  constructor
  · rintro ⟨q, hq, hqi⟩
    obtain ⟨u', hu', hq'⟩ := (hi q).1 hqi
    obtain ⟨rfl, rfl⟩ := (ordPair_eq_iff hext hq hq').1 rfl
    exact ⟨hu', rfl⟩
  · rintro ⟨hu, hy⟩
    rw [hy]
    obtain ⟨q, hq⟩ := exists_ordPair hpair u u
    exact ⟨q, hq, (hi q).2 ⟨u, hu, hq⟩⟩

/-- 定理 34.3 所用：`X` 的元素都属于 `Y` 时，`X` 上的恒等函数是从 `X` 到 `Y` 的单射，`|X| ≤ |Y|`。 -/
theorem cardLe_of_subset (hext : Extensionality mem) (hpair : Pairing mem)
    (hid : IdentityInstance mem) {X Y : V} (hXY : ∀ x, mem x X → mem x Y) : CardLe mem X Y := by
  obtain ⟨i, hi⟩ := hid X
  have hv := value_identity_iff hext hpair hi
  refine ⟨i, ⟨⟨fun q hq => ?_, fun u hu => ?_⟩, fun u y h => ?_⟩, fun x x' y h h' => ?_⟩
  · obtain ⟨u, hu, hq⟩ := (hi q).1 hq
    exact ⟨u, u, hu, hq⟩
  · exact ⟨u, (hv u u).2 ⟨hu, rfl⟩, fun y hy => ((hv u y).1 hy).2⟩
  · obtain ⟨hu, rfl⟩ := (hv u y).1 h
    exact hXY y hu
  · exact ((hv x y).1 h).2.symm.trans ((hv x' y).1 h').2

end Structure

end AC.Ch34
