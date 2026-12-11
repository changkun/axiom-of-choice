import AC.Ch34.Cantor

/-!
# 运算 T 的性质（引理 34.1）

正文的论证对任意结构 `(V, mem)` 进行，外延公理、配对公理和用到的分层概括实例都是假设。
三条中构造的函数都是这样的实例：第 1 条的 `{({a}, {b}) : (a, b) ∈ f}` 和它的反方向，第 2 条的
`f[X]`、`{(X, f[X]) : X ⊆ A}` 和 `f⁻¹[Y]`，第 3 条的 `⋃ X` 和 `{(X, {⋃ X}) : X ⊆ 𝒫₁(B)}`。
`*_of_model` 说明 `NF` 的每个模型满足它们，公式由 Lean 检查为分层的。

基数和运算 `T` 按定义 34.3 换成集合：`T(|A|) = |𝒫₁(A)|`，`2^{T(|B|)} = |𝒫(B)|`，两个基数相等或
`≤` 就是代表之间等势或 `|X| ≤ |Y|`。最后一段中 `T` 不依赖代表、是单射并保持 `≤`，就是第 1 条；
`T(2^κ) = 2^{T(κ)}` 就是第 3 条；`2^κ` 不依赖代表并保持 `≤` 是 `power_equinum_of_singletons_equinum`
和 `power_cardLe_of_singletons_cardLe`。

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

/-- 引理 34.1 第 1 条用到的分层概括实例：`{z : ∃ a b, (a, b) ∈ f ∧ z = ({a}, {b})}`，参数 `f`。 -/
def SingletonMapInstance : Prop :=
  ∀ f, ∃ g, ∀ z, mem z g ↔ ∃ a b, Value mem f a b ∧
    ∃ sa sb, IsPair mem a a sa ∧ IsPair mem b b sb ∧ IsOrdPair mem sa sb z

/-- 引理 34.1 第 1 条用到的分层概括实例：`{z : ∃ a b, ({a}, {b}) ∈ g ∧ z = (a, b)}`，参数 `g`。 -/
def SingletonUnmapInstance : Prop :=
  ∀ g, ∃ f, ∀ z, mem z f ↔ ∃ a b,
    (∃ sa sb, IsPair mem a a sa ∧ IsPair mem b b sb ∧ Value mem g sa sb) ∧ IsOrdPair mem a b z

/-- 引理 34.1 第 2 条用到的分层概括实例：`f[X] = {y : ∃ x, x ∈ X ∧ (x, y) ∈ f}`，参数 `f`、`X`。 -/
def ImageInstance : Prop := ∀ f X, ∃ Y, ∀ y, mem y Y ↔ ∃ x, mem x X ∧ Value mem f x y

/-- 引理 34.1 第 2 条用到的分层概括实例：`{(X, f[X]) : X ⊆ A}`，参数 `f`、`A`。 -/
def ImageMapInstance : Prop :=
  ∀ f A, ∃ h, ∀ z, mem z h ↔ ∃ X Y, (∀ w, mem w X → mem w A) ∧
    (∀ y, mem y Y ↔ ∃ x, mem x X ∧ Value mem f x y) ∧ IsOrdPair mem X Y z

/-- 引理 34.1 第 2 条用到的分层概括实例：`f⁻¹[Y] = {x : x ∈ A ∧ ∃ y, (x, y) ∈ f ∧ y ∈ Y}`，
参数 `f`、`A`、`Y`。 -/
def PreimageInstance : Prop :=
  ∀ f A Y, ∃ X, ∀ x, mem x X ↔ mem x A ∧ ∃ y, Value mem f x y ∧ mem y Y

/-- 引理 34.1 第 3 条用到的分层概括实例：`⋃ X = {x : ∃ y, x ∈ y ∧ y ∈ X}`，参数 `X`。 -/
def UnionInstance : Prop := ∀ X, ∃ U, ∀ x, mem x U ↔ ∃ y, mem x y ∧ mem y X

/-- 引理 34.1 第 3 条用到的分层概括实例：`{(X, {⋃ X}) : X ⊆ C}`，参数 `C`。 -/
def UnionSingletonMapInstance : Prop :=
  ∀ C, ∃ h, ∀ z, mem z h ↔ ∃ X s, (∀ w, mem w X → mem w C) ∧
    (∃ U, (∀ x, mem x U ↔ ∃ y, mem x y ∧ mem y X) ∧ IsPair mem U U s) ∧ IsOrdPair mem X s z

variable {mem}

/-! ### 第 1 条 -/

/-- 引理 34.1 第 1 条：`g = {({a}, {b}) : (a, b) ∈ f}` 中，`(u, v) ∈ g` 当且仅当 `u = {a}`、`v = {b}`，
`(a, b) ∈ f`。 -/
lemma value_singletonMap_iff (hext : Extensionality mem) (hpair : Pairing mem) {f g : V}
    (hg : ∀ z, mem z g ↔ ∃ a b, Value mem f a b ∧
      ∃ sa sb, IsPair mem a a sa ∧ IsPair mem b b sb ∧ IsOrdPair mem sa sb z) (u v : V) :
    Value mem g u v ↔ ∃ a b, Value mem f a b ∧ IsPair mem a a u ∧ IsPair mem b b v := by
  constructor
  · rintro ⟨q, hq, hqg⟩
    obtain ⟨a, b, hab, sa, sb, ha, hb, hq'⟩ := (hg q).1 hqg
    obtain ⟨rfl, rfl⟩ := (ordPair_eq_iff hext hq hq').1 rfl
    exact ⟨a, b, hab, ha, hb⟩
  · rintro ⟨a, b, hab, ha, hb⟩
    obtain ⟨q, hq⟩ := exists_ordPair hpair u v
    exact ⟨q, hq, (hg q).2 ⟨a, b, hab, u, v, ha, hb, hq⟩⟩

/-- 引理 34.1 第 1 条：`f = {(a, b) : ({a}, {b}) ∈ g}` 中，`(a, b) ∈ f` 当且仅当 `({a}, {b}) ∈ g`。 -/
lemma value_singletonUnmap_iff (hext : Extensionality mem) (hpair : Pairing mem) {f g : V}
    (hf : ∀ z, mem z f ↔ ∃ a b,
      (∃ sa sb, IsPair mem a a sa ∧ IsPair mem b b sb ∧ Value mem g sa sb) ∧ IsOrdPair mem a b z)
    (a b : V) :
    Value mem f a b ↔ ∃ sa sb, IsPair mem a a sa ∧ IsPair mem b b sb ∧ Value mem g sa sb := by
  constructor
  · rintro ⟨q, hq, hqf⟩
    obtain ⟨a', b', h, hq'⟩ := (hf q).1 hqf
    obtain ⟨rfl, rfl⟩ := (ordPair_eq_iff hext hq hq').1 rfl
    exact h
  · intro h
    obtain ⟨q, hq⟩ := exists_ordPair hpair a b
    exact ⟨q, hq, (hf q).2 ⟨a, b, h, hq⟩⟩

/-- 引理 34.1 第 1 条，从左到右：`f` 是从 `A` 到 `B` 的函数时，`g` 是从 `𝒫₁(A)` 到 `𝒫₁(B)` 的函数；
`f` 是单射时 `g` 是单射，`f` 是满射时 `g` 是满射。 -/
theorem singletonMap_props (hext : Extensionality mem) (hpair : Pairing mem)
    {A B P1A P1B f g : V} (h1A : IsSingletonsOf mem A P1A) (h1B : IsSingletonsOf mem B P1B)
    (hg : ∀ z, mem z g ↔ ∃ a b, Value mem f a b ∧
      ∃ sa sb, IsPair mem a a sa ∧ IsPair mem b b sb ∧ IsOrdPair mem sa sb z)
    (hf : IsFunctionFromTo mem f A B) :
    IsFunctionFromTo mem g P1A P1B ∧ (IsInjective mem f → IsInjective mem g) ∧
      (IsSurjectiveOnto mem f B → IsSurjectiveOnto mem g P1B) := by
  have hv := value_singletonMap_iff hext hpair hg
  refine ⟨⟨⟨fun q hq => ?_, fun u hu => ?_⟩, fun u v huv => ?_⟩, fun hinj u u' v h h' => ?_,
    fun hsurj v hv' => ?_⟩
  · obtain ⟨a, b, hab, sa, sb, ha, hb, hq⟩ := (hg q).1 hq
    exact ⟨sa, sb, (h1A sa).2 ⟨a, value_mem_dom hext hf.1 hab, ha⟩, hq⟩
  · -- `u = {a}`，`a ∈ A`，`f(a) = b`，`g(u) = {b}`。
    obtain ⟨a, ha, hau⟩ := (h1A u).1 hu
    obtain ⟨b, hab, -⟩ := hf.1.2 a ha
    obtain ⟨sb, hsb⟩ := hpair b b
    refine ⟨sb, (hv u sb).2 ⟨a, b, hab, hau, hsb⟩, fun v' hv'' => ?_⟩
    obtain ⟨a', b', hab', hau', hb'⟩ := (hv u v').1 hv''
    obtain rfl : a' = a := eq_of_singleton_eq hau' hau
    obtain rfl : b' = b := value_unique hext hf.1 hab' hab
    exact isPair_unique hext hb' hsb
  · obtain ⟨a, b, hab, -, hb⟩ := (hv u v).1 huv
    exact (h1B v).2 ⟨b, hf.2 a b hab, hb⟩
  · -- `{b} = {b'}` 推出 `b = b'`，`f` 是单射，所以 `a = a'`。
    obtain ⟨a, b, hab, hau, hb⟩ := (hv u v).1 h
    obtain ⟨a', b', hab', hau', hb'⟩ := (hv u' v).1 h'
    obtain rfl : b' = b := eq_of_singleton_eq hb' hb
    obtain rfl : a' = a := hinj a' a b' hab' hab
    exact isPair_unique hext hau hau'
  · obtain ⟨b, hb, hbv⟩ := (h1B v).1 hv'
    obtain ⟨a, hab⟩ := hsurj b hb
    obtain ⟨sa, hsa⟩ := hpair a a
    exact ⟨sa, (hv sa v).2 ⟨a, b, hab, hsa, hbv⟩⟩

/-- 引理 34.1 第 1 条，从右到左：`g` 是从 `𝒫₁(A)` 到 `𝒫₁(B)` 的函数时，`f` 是从 `A` 到 `B` 的函数；
`g` 是单射时 `f` 是单射，`g` 是满射时 `f` 是满射。 -/
theorem singletonUnmap_props (hext : Extensionality mem) (hpair : Pairing mem)
    {A B P1A P1B f g : V} (h1A : IsSingletonsOf mem A P1A) (h1B : IsSingletonsOf mem B P1B)
    (hf : ∀ z, mem z f ↔ ∃ a b,
      (∃ sa sb, IsPair mem a a sa ∧ IsPair mem b b sb ∧ Value mem g sa sb) ∧ IsOrdPair mem a b z)
    (hg : IsFunctionFromTo mem g P1A P1B) :
    IsFunctionFromTo mem f A B ∧ (IsInjective mem g → IsInjective mem f) ∧
      (IsSurjectiveOnto mem g P1B → IsSurjectiveOnto mem f B) := by
  have hv := value_singletonUnmap_iff hext hpair hf
  refine ⟨⟨⟨fun q hq => ?_, fun a ha => ?_⟩, fun a b hab => ?_⟩, fun hinj a a' b h h' => ?_,
    fun hsurj b hb => ?_⟩
  · obtain ⟨a, b, ⟨sa, sb, ha, -, hsab⟩, hq⟩ := (hf q).1 hq
    obtain ⟨a', ha', ha'sa⟩ := (h1A sa).1 (value_mem_dom hext hg.1 hsab)
    obtain rfl : a = a' := eq_of_singleton_eq ha ha'sa
    exact ⟨a, b, ha', hq⟩
  · -- `{a} ∈ 𝒫₁(A)`，`g({a}) = {b}`，`b ∈ B`，`f(a) = b`。
    obtain ⟨sa, hsa⟩ := hpair a a
    obtain ⟨v, hsav, -⟩ := hg.1.2 sa ((h1A sa).2 ⟨a, ha, hsa⟩)
    obtain ⟨b, -, hbv⟩ := (h1B v).1 (hg.2 sa v hsav)
    refine ⟨b, (hv a b).2 ⟨sa, v, hsa, hbv, hsav⟩, fun b' hb' => ?_⟩
    obtain ⟨sa', sb', hsa', hsb', hsab'⟩ := (hv a b').1 hb'
    obtain rfl : sa' = sa := isPair_unique hext hsa' hsa
    obtain rfl : sb' = v := value_unique hext hg.1 hsab' hsav
    exact eq_of_singleton_eq hsb' hbv
  · obtain ⟨sa, sb, -, hsb, hsab⟩ := (hv a b).1 hab
    obtain ⟨b', hb', hb'sb⟩ := (h1B sb).1 (hg.2 sa sb hsab)
    obtain rfl : b = b' := eq_of_singleton_eq hsb hb'sb
    exact hb'
  · -- `g({a}) = {b} = g({a'})`，`g` 是单射，所以 `{a} = {a'}`，`a = a'`。
    obtain ⟨sa, sb, hsa, hsb, hsab⟩ := (hv a b).1 h
    obtain ⟨sa', sb', hsa', hsb', hsab'⟩ := (hv a' b).1 h'
    obtain rfl : sb' = sb := isPair_unique hext hsb' hsb
    obtain rfl : sa' = sa := hinj sa' sa sb' hsab' hsab
    exact eq_of_singleton_eq hsa hsa'
  · obtain ⟨sb, hsb⟩ := hpair b b
    obtain ⟨u, hu⟩ := hsurj sb ((h1B sb).2 ⟨b, hb, hsb⟩)
    obtain ⟨a, -, hau⟩ := (h1A u).1 (value_mem_dom hext hg.1 hu)
    exact ⟨a, (hv a b).2 ⟨u, sb, hau, hsb, hu⟩⟩

/-- 引理 34.1 第 1 条：`A ≈ B` 当且仅当 `𝒫₁(A) ≈ 𝒫₁(B)`；`|A| ≤ |B|` 当且仅当 `|𝒫₁(A)| ≤ |𝒫₁(B)|`。 -/
theorem singletons_equinum_iff (hext : Extensionality mem) (hpair : Pairing mem)
    (hmap : SingletonMapInstance mem) (hunmap : SingletonUnmapInstance mem)
    {A B P1A P1B : V} (h1A : IsSingletonsOf mem A P1A) (h1B : IsSingletonsOf mem B P1B) :
    (Equinum mem A B ↔ Equinum mem P1A P1B) ∧ (CardLe mem A B ↔ CardLe mem P1A P1B) := by
  refine ⟨⟨fun ⟨f, hf, hinj, hsurj⟩ => ?_, fun ⟨g, hg, hinj, hsurj⟩ => ?_⟩,
    ⟨fun ⟨f, hf, hinj⟩ => ?_, fun ⟨g, hg, hinj⟩ => ?_⟩⟩
  · obtain ⟨g, hgdef⟩ := hmap f
    obtain ⟨hg, hgi, hgs⟩ := singletonMap_props hext hpair h1A h1B hgdef hf
    exact ⟨g, hg, hgi hinj, hgs hsurj⟩
  · obtain ⟨f, hfdef⟩ := hunmap g
    obtain ⟨hf, hfi, hfs⟩ := singletonUnmap_props hext hpair h1A h1B hfdef hg
    exact ⟨f, hf, hfi hinj, hfs hsurj⟩
  · obtain ⟨g, hgdef⟩ := hmap f
    obtain ⟨hg, hgi, -⟩ := singletonMap_props hext hpair h1A h1B hgdef hf
    exact ⟨g, hg, hgi hinj⟩
  · obtain ⟨f, hfdef⟩ := hunmap g
    obtain ⟨hf, hfi, -⟩ := singletonUnmap_props hext hpair h1A h1B hfdef hg
    exact ⟨f, hf, hfi hinj⟩

/-! ### 第 2 条 -/

/-- 引理 34.1 第 2 条：`h = {(X, f[X]) : X ⊆ A}` 中，`(X, Y) ∈ h` 当且仅当 `X ⊆ A` 并且 `Y = f[X]`。 -/
lemma value_imageMap_iff (hext : Extensionality mem) (hpair : Pairing mem) {f A h : V}
    (hh : ∀ z, mem z h ↔ ∃ X Y, (∀ w, mem w X → mem w A) ∧
      (∀ y, mem y Y ↔ ∃ x, mem x X ∧ Value mem f x y) ∧ IsOrdPair mem X Y z) (X Y : V) :
    Value mem h X Y ↔
      (∀ w, mem w X → mem w A) ∧ ∀ y, mem y Y ↔ ∃ x, mem x X ∧ Value mem f x y := by
  constructor
  · rintro ⟨q, hq, hqh⟩
    obtain ⟨X', Y', hX', hY', hq'⟩ := (hh q).1 hqh
    obtain ⟨rfl, rfl⟩ := (ordPair_eq_iff hext hq hq').1 rfl
    exact ⟨hX', hY'⟩
  · rintro ⟨hX, hY⟩
    obtain ⟨q, hq⟩ := exists_ordPair hpair X Y
    exact ⟨q, hq, (hh q).2 ⟨X, Y, hX, hY, hq⟩⟩

/-- 引理 34.1 第 2 条：`f` 是从 `A` 到 `B` 的单射时，`X ↦ f[X]` 是从 `𝒫(A)` 到 `𝒫(B)` 的单射；`f` 还是满射时，
它是满射，`Y` 是 `f⁻¹[Y]` 的像。 -/
theorem imageMap_props (hext : Extensionality mem) (hpair : Pairing mem)
    (himg : ImageInstance mem) (hpre : PreimageInstance mem)
    {A B PA PB f h : V} (hPA : IsPowerOf mem A PA) (hPB : IsPowerOf mem B PB)
    (hh : ∀ z, mem z h ↔ ∃ X Y, (∀ w, mem w X → mem w A) ∧
      (∀ y, mem y Y ↔ ∃ x, mem x X ∧ Value mem f x y) ∧ IsOrdPair mem X Y z)
    (hf : IsFunctionFromTo mem f A B) (hinj : IsInjective mem f) :
    IsFunctionFromTo mem h PA PB ∧ IsInjective mem h ∧
      (IsSurjectiveOnto mem f B → IsSurjectiveOnto mem h PB) := by
  have hv := value_imageMap_iff hext hpair hh
  refine ⟨⟨⟨fun q hq => ?_, fun X hX => ?_⟩, fun X Y hXY => ?_⟩, fun X X' Y h h' => ?_,
    fun hsurj Y hY => ?_⟩
  · obtain ⟨X, Y, hX, -, hq⟩ := (hh q).1 hq
    exact ⟨X, Y, (hPA X).2 hX, hq⟩
  · -- `f[X]` 存在，由外延公理只有一个。
    obtain ⟨Y, hY⟩ := himg f X
    refine ⟨Y, (hv X Y).2 ⟨(hPA X).1 hX, hY⟩, fun Y' hY' => ?_⟩
    exact hext Y' Y fun y => ((hv X Y').1 hY').2 y |>.trans (hY y).symm
  · obtain ⟨-, hY⟩ := (hv X Y).1 hXY
    refine (hPB Y).2 fun y hy => ?_
    obtain ⟨x, -, hxy⟩ := (hY y).1 hy
    exact hf.2 x y hxy
  · -- `f` 是单射，`f[X] = f[X']` 推出 `X = X'`。
    obtain ⟨hX, hY⟩ := (hv X Y).1 h
    obtain ⟨hX', hY'⟩ := (hv X' Y).1 h'
    have key : ∀ {X X' : V}, (∀ w, mem w X → mem w A) →
        (∀ y, mem y Y ↔ ∃ x, mem x X ∧ Value mem f x y) →
        (∀ y, mem y Y ↔ ∃ x, mem x X' ∧ Value mem f x y) → ∀ x, mem x X → mem x X' := by
      intro X X' hX hY hY' x hx
      obtain ⟨y, hxy, -⟩ := hf.1.2 x (hX x hx)
      obtain ⟨x', hx', hx'y⟩ := (hY' y).1 ((hY y).2 ⟨x, hx, hxy⟩)
      exact hinj x' x y hx'y hxy ▸ hx'
    exact hext X X' fun x => ⟨key hX hY hY' x, key hX' hY' hY x⟩
  · -- `Y ⊆ B` 是 `f⁻¹[Y]` 的像。
    obtain ⟨X, hX⟩ := hpre f A Y
    refine ⟨X, (hv X Y).2 ⟨fun x hx => ((hX x).1 hx).1, fun y => ⟨fun hy => ?_, ?_⟩⟩⟩
    · obtain ⟨x, hxy⟩ := hsurj y ((hPB Y).1 hY y hy)
      exact ⟨x, (hX x).2 ⟨value_mem_dom hext hf.1 hxy, y, hxy, hy⟩, hxy⟩
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨-, y', hxy', hy'⟩ := (hX x).1 hx
      exact value_unique hext hf.1 hxy' hxy ▸ hy'

/-- 引理 34.1 第 2 条：如果 `|A| ≤ |B|`，那么 `|𝒫(A)| ≤ |𝒫(B)|`；如果 `A ≈ B`，那么 `𝒫(A) ≈ 𝒫(B)`。 -/
theorem power_cardLe_and_equinum (hext : Extensionality mem) (hpair : Pairing mem)
    (himg : ImageInstance mem) (hmap : ImageMapInstance mem) (hpre : PreimageInstance mem)
    {A B PA PB : V} (hPA : IsPowerOf mem A PA) (hPB : IsPowerOf mem B PB) :
    (CardLe mem A B → CardLe mem PA PB) ∧ (Equinum mem A B → Equinum mem PA PB) := by
  refine ⟨fun ⟨f, hf, hinj⟩ => ?_, fun ⟨f, hf, hinj, hsurj⟩ => ?_⟩
  · obtain ⟨h, hh⟩ := hmap f A
    obtain ⟨hfun, hi, -⟩ := imageMap_props hext hpair himg hpre hPA hPB hh hf hinj
    exact ⟨h, hfun, hi⟩
  · obtain ⟨h, hh⟩ := hmap f A
    obtain ⟨hfun, hi, hs⟩ := imageMap_props hext hpair himg hpre hPA hPB hh hf hinj
    exact ⟨h, hfun, hi, hs hsurj⟩

/-! ### 第 3 条 -/

/-- 引理 34.1 第 3 条：`h = {(X, {⋃ X}) : X ⊆ C}` 中，`(X, s) ∈ h` 当且仅当 `X ⊆ C` 并且 `s = {⋃ X}`。 -/
lemma value_unionSingletonMap_iff (hext : Extensionality mem) (hpair : Pairing mem) {C h : V}
    (hh : ∀ z, mem z h ↔ ∃ X s, (∀ w, mem w X → mem w C) ∧
      (∃ U, (∀ x, mem x U ↔ ∃ y, mem x y ∧ mem y X) ∧ IsPair mem U U s) ∧ IsOrdPair mem X s z)
    (X s : V) :
    Value mem h X s ↔ (∀ w, mem w X → mem w C) ∧
      ∃ U, (∀ x, mem x U ↔ ∃ y, mem x y ∧ mem y X) ∧ IsPair mem U U s := by
  constructor
  · rintro ⟨q, hq, hqh⟩
    obtain ⟨X', s', hX', hs', hq'⟩ := (hh q).1 hqh
    obtain ⟨rfl, rfl⟩ := (ordPair_eq_iff hext hq hq').1 rfl
    exact ⟨hX', hs'⟩
  · rintro ⟨hX, hs⟩
    obtain ⟨q, hq⟩ := exists_ordPair hpair X s
    exact ⟨q, hq, (hh q).2 ⟨X, s, hX, hs, hq⟩⟩

/-- 引理 34.1 第 3 条：`𝒫(𝒫₁(B)) ≈ 𝒫₁(𝒫(B))`，双射是 `X ↦ {⋃ X}`。 -/
theorem power_singletons_equinum (hext : Extensionality mem) (hpair : Pairing mem)
    (hunion : UnionInstance mem) (hS : SingletonsInstance mem)
    (hmap : UnionSingletonMapInstance mem) {B P1B PB PP1 P1P : V}
    (h1B : IsSingletonsOf mem B P1B) (hPB : IsPowerOf mem B PB) (hPP1 : IsPowerOf mem P1B PP1)
    (hP1P : IsSingletonsOf mem PB P1P) : Equinum mem PP1 P1P := by
  obtain ⟨h, hh⟩ := hmap P1B
  have hv := value_unionSingletonMap_iff hext hpair hh
  refine ⟨h, ⟨⟨fun q hq => ?_, fun X hX => ?_⟩, fun X s hXs => ?_⟩, fun X X' s h h' => ?_,
    fun s hs => ?_⟩
  · obtain ⟨X, s, hX, -, hq⟩ := (hh q).1 hq
    exact ⟨X, s, (hPP1 X).2 hX, hq⟩
  · -- `⋃ X` 和 `{⋃ X}` 存在，由外延公理只有一个。
    obtain ⟨U, hU⟩ := hunion X
    obtain ⟨s, hs⟩ := hpair U U
    refine ⟨s, (hv X s).2 ⟨(hPP1 X).1 hX, U, hU, hs⟩, fun s' hs' => ?_⟩
    obtain ⟨-, U', hU', hs''⟩ := (hv X s').1 hs'
    obtain rfl : U' = U := hext U' U fun x => (hU' x).trans (hU x).symm
    exact isPair_unique hext hs'' hs
  · -- `X` 的元素是 `B` 的单元素子集，`⋃ X ⊆ B`，所以 `{⋃ X} ∈ 𝒫₁(𝒫(B))`。
    obtain ⟨hX, U, hU, hs⟩ := (hv X s).1 hXs
    refine (hP1P s).2 ⟨U, (hPB U).2 fun x hx => ?_, hs⟩
    obtain ⟨y, hxy, hyX⟩ := (hU x).1 hx
    obtain ⟨b, hb, hby⟩ := (h1B y).1 (hX y hyX)
    exact ((hby x).1 hxy).elim (· ▸ hb) (· ▸ hb)
  · -- `{⋃ X} = {⋃ X'}` 推出 `⋃ X = ⋃ X'`；`X = {{b} : b ∈ ⋃ X}`，所以 `X = X'`。
    obtain ⟨hX, U, hU, hs⟩ := (hv X s).1 h
    obtain ⟨hX', U', hU', hs'⟩ := (hv X' s).1 h'
    obtain rfl : U' = U := eq_of_singleton_eq hs' hs
    have key : ∀ {X X' : V}, (∀ w, mem w X → mem w P1B) → (∀ w, mem w X' → mem w P1B) →
        (∀ x, mem x U' ↔ ∃ y, mem x y ∧ mem y X) →
        (∀ x, mem x U' ↔ ∃ y, mem x y ∧ mem y X') → ∀ u, mem u X → mem u X' := by
      intro X X' hX hX' hU hU' u hu
      obtain ⟨b, -, hbu⟩ := (h1B u).1 (hX u hu)
      obtain ⟨y', hby', hy'⟩ := (hU' b).1 ((hU b).2 ⟨u, (hbu b).2 (Or.inl rfl), hu⟩)
      obtain ⟨b', -, hb'y'⟩ := (h1B y').1 (hX' y' hy')
      obtain rfl : b = b' := ((hb'y' b).1 hby').elim id id
      exact isPair_unique hext hb'y' hbu ▸ hy'
    exact hext X X' fun u => ⟨key hX hX' hU hU' u, key hX' hX hU' hU u⟩
  · -- `s = {Y}`，`Y ⊆ B`，`X = 𝒫₁(Y)` 满足 `⋃ X = Y`。
    obtain ⟨Y, hY, hYs⟩ := (hP1P s).1 hs
    obtain ⟨X, hX⟩ := hS Y
    refine ⟨X, (hv X s).2 ⟨fun u hu => ?_, Y, fun x => ⟨fun hx => ?_, ?_⟩, hYs⟩⟩
    · obtain ⟨b, hb, hbu⟩ := (hX u).1 hu
      exact (h1B u).2 ⟨b, (hPB Y).1 hY b hb, hbu⟩
    · obtain ⟨u, hu⟩ := hpair x x
      exact ⟨u, (hu x).2 (Or.inl rfl), (hX u).2 ⟨x, hx, hu⟩⟩
    · rintro ⟨y, hxy, hyX⟩
      obtain ⟨b, hb, hby⟩ := (hX y).1 hyX
      exact ((hby x).1 hxy).elim (· ▸ hb) (· ▸ hb)

/-! ### 最后一段 -/

/-- 引理 34.1 最后一段：`2^κ` 不依赖代表的选取。`T(|B|) = T(|B'|)`，即 `𝒫₁(B) ≈ 𝒫₁(B')`，推出
`𝒫(B) ≈ 𝒫(B')`。 -/
theorem power_equinum_of_singletons_equinum (hext : Extensionality mem) (hpair : Pairing mem)
    (hmap : SingletonMapInstance mem) (hunmap : SingletonUnmapInstance mem)
    (himg : ImageInstance mem) (himap : ImageMapInstance mem) (hpre : PreimageInstance mem)
    {B B' P1B P1B' PB PB' : V} (h1B : IsSingletonsOf mem B P1B) (h1B' : IsSingletonsOf mem B' P1B')
    (hPB : IsPowerOf mem B PB) (hPB' : IsPowerOf mem B' PB')
    (h : Equinum mem P1B P1B') : Equinum mem PB PB' :=
  (power_cardLe_and_equinum hext hpair himg himap hpre hPB hPB').2
    ((singletons_equinum_iff hext hpair hmap hunmap h1B h1B').1.2 h)

/-- 引理 34.1 最后一段：`2^κ` 保持 `≤`。`T(|B|) ≤ T(|C|)`，即 `|𝒫₁(B)| ≤ |𝒫₁(C)|`，推出
`|𝒫(B)| ≤ |𝒫(C)|`。 -/
theorem power_cardLe_of_singletons_cardLe (hext : Extensionality mem) (hpair : Pairing mem)
    (hmap : SingletonMapInstance mem) (hunmap : SingletonUnmapInstance mem)
    (himg : ImageInstance mem) (himap : ImageMapInstance mem) (hpre : PreimageInstance mem)
    {B C P1B P1C PB PC : V} (h1B : IsSingletonsOf mem B P1B) (h1C : IsSingletonsOf mem C P1C)
    (hPB : IsPowerOf mem B PB) (hPC : IsPowerOf mem C PC)
    (h : CardLe mem P1B P1C) : CardLe mem PB PC :=
  (power_cardLe_and_equinum hext hpair himg himap hpre hPB hPC).1
    ((singletons_equinum_iff hext hpair hmap hunmap h1B h1C).2.2 h)

end Structure

/-! ### `NF` 的模型满足这些实例 -/

section model

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* NF]

/-- 引理 34.1 第 1 条：`{({a}, {b}) : (a, b) ∈ f}` 的公式是分层的，取 `τ(a) = τ(b) = 0`，`τ(f) = 3`，
`{a}`、`{b}` 在第 1 层，`z` 在第 3 层；`NF` 的模型满足这个实例。 -/
lemma singletonMapInstance_of_model : SingletonMapInstance (V := V) (· ∈ ·) := by
  intro f
  obtain ⟨y, hy⟩ := comprehension_eval (V := V)
    (“z. ∃ a b, (∃ q, (∃ s t, (∀ w, w ∈ s ↔ w = a ∨ w = a) ∧ (∀ w, w ∈ t ↔ w = a ∨ w = b) ∧ (∀ w, w ∈ q ↔ w = s ∨ w = t)) ∧ q ∈ &0) ∧
      ∃ sa sb, (∀ w, w ∈ sa ↔ w = a ∨ w = a) ∧ (∀ w, w ∈ sb ↔ w = b ∨ w = b) ∧
        (∃ s t, (∀ w, w ∈ s ↔ w = sa ∨ w = sa) ∧ (∀ w, w ∈ t ↔ w = sa ∨ w = sb) ∧ (∀ w, w ∈ z ↔ w = s ∨ w = t))” : SetTheorySemiproposition 1)
    ⟨3, fun _ => 3, by simp⟩ (fun _ => f)
  exact ⟨y, fun x => by simpa [IsPair, IsOrdPair, Value] using hy x⟩

/-- 引理 34.1 第 1 条：反方向的公式也是分层的，`τ(a) = τ(b) = 0`，`τ(g) = 4`，`z` 在第 2 层；
`NF` 的模型满足这个实例。 -/
lemma singletonUnmapInstance_of_model : SingletonUnmapInstance (V := V) (· ∈ ·) := by
  intro g
  obtain ⟨y, hy⟩ := comprehension_eval (V := V)
    (“z. ∃ a b, (∃ sa sb, (∀ w, w ∈ sa ↔ w = a ∨ w = a) ∧ (∀ w, w ∈ sb ↔ w = b ∨ w = b) ∧
        (∃ q, (∃ s t, (∀ w, w ∈ s ↔ w = sa ∨ w = sa) ∧ (∀ w, w ∈ t ↔ w = sa ∨ w = sb) ∧ (∀ w, w ∈ q ↔ w = s ∨ w = t)) ∧ q ∈ &0)) ∧
      (∃ s t, (∀ w, w ∈ s ↔ w = a ∨ w = a) ∧ (∀ w, w ∈ t ↔ w = a ∨ w = b) ∧ (∀ w, w ∈ z ↔ w = s ∨ w = t))” : SetTheorySemiproposition 1)
    ⟨2, fun _ => 4, by simp⟩ (fun _ => g)
  exact ⟨y, fun x => by simpa [IsPair, IsOrdPair, Value] using hy x⟩

/-- 引理 34.1 第 2 条：`f[X]` 的公式是分层的，`τ(x) = τ(y) = 0`，`τ(X) = 1`，`τ(f) = 3`；`NF` 的模型满足
这个实例。 -/
lemma imageInstance_of_model : ImageInstance (V := V) (· ∈ ·) := by
  intro f X
  obtain ⟨Y, hY⟩ := comprehension_eval (V := V)
    (“y. ∃ x, x ∈ &1 ∧ ∃ q, (∃ s t, (∀ w, w ∈ s ↔ w = x ∨ w = x) ∧ (∀ w, w ∈ t ↔ w = x ∨ w = y) ∧ (∀ w, w ∈ q ↔ w = s ∨ w = t)) ∧ q ∈ &0” : SetTheorySemiproposition 1)
    ⟨0, fun i => if i = 0 then 3 else 1, by simp⟩ (fun i => if i = 0 then f else X)
  exact ⟨Y, fun x => by simpa [IsPair, IsOrdPair, Value] using hY x⟩

/-- 引理 34.1 第 2 条：`{(X, f[X]) : X ⊆ A}` 的公式是分层的，`X`、`f[X]`、`A` 同在第 1 层，有序对在
第 3 层；`NF` 的模型满足这个实例。 -/
lemma imageMapInstance_of_model : ImageMapInstance (V := V) (· ∈ ·) := by
  intro f A
  obtain ⟨h, hh⟩ := comprehension_eval (V := V)
    (“z. ∃ X Y, (∀ w, w ∈ X → w ∈ &1) ∧
      (∀ y, y ∈ Y ↔ ∃ x, x ∈ X ∧ ∃ q, (∃ s t, (∀ w, w ∈ s ↔ w = x ∨ w = x) ∧ (∀ w, w ∈ t ↔ w = x ∨ w = y) ∧ (∀ w, w ∈ q ↔ w = s ∨ w = t)) ∧ q ∈ &0) ∧
      (∃ s t, (∀ w, w ∈ s ↔ w = X ∨ w = X) ∧ (∀ w, w ∈ t ↔ w = X ∨ w = Y) ∧ (∀ w, w ∈ z ↔ w = s ∨ w = t))” : SetTheorySemiproposition 1)
    ⟨3, fun i => if i = 0 then 3 else 1, by simp⟩ (fun i => if i = 0 then f else A)
  exact ⟨h, fun x => by simpa [IsPair, IsOrdPair, Value] using hh x⟩

/-- 引理 34.1 第 2 条：`f⁻¹[Y]` 的公式是分层的；`NF` 的模型满足这个实例。 -/
lemma preimageInstance_of_model : PreimageInstance (V := V) (· ∈ ·) := by
  intro f A Y
  obtain ⟨X, hX⟩ := comprehension_eval (V := V)
    (“x. x ∈ &1 ∧ ∃ y, (∃ q, (∃ s t, (∀ w, w ∈ s ↔ w = x ∨ w = x) ∧ (∀ w, w ∈ t ↔ w = x ∨ w = y) ∧ (∀ w, w ∈ q ↔ w = s ∨ w = t)) ∧ q ∈ &0) ∧ y ∈ &2” : SetTheorySemiproposition 1)
    ⟨0, fun i => if i = 0 then 3 else 1, by simp⟩
    (fun i => if i = 0 then f else if i = 1 then A else Y)
  exact ⟨X, fun x => by simpa [IsPair, IsOrdPair, Value] using hX x⟩

/-- 引理 34.1 第 3 条：`⋃ X` 的公式是分层的（例 34.2 第 3 条）；`NF` 的模型满足这个实例。 -/
lemma unionInstance_of_model : UnionInstance (V := V) (· ∈ ·) := by
  intro X
  obtain ⟨U, hU⟩ := comprehension_eval (V := V)
    (“x. ∃ y, x ∈ y ∧ y ∈ &0” : SetTheorySemiproposition 1) ⟨0, fun _ => 2, by simp⟩ (fun _ => X)
  exact ⟨U, fun x => by simpa using hU x⟩

/-- 引理 34.1 第 3 条：`{(X, {⋃ X}) : X ⊆ C}` 的公式是分层的：`C` 的元素的元素在第 0 层时，`X` 在第 2 层，
`⋃ X` 在第 1 层，`{⋃ X}` 在第 2 层，与 `X` 同层；`NF` 的模型满足这个实例。 -/
lemma unionSingletonMapInstance_of_model : UnionSingletonMapInstance (V := V) (· ∈ ·) := by
  intro C
  obtain ⟨h, hh⟩ := comprehension_eval (V := V)
    (“z. ∃ X r, (∀ w, w ∈ X → w ∈ &0) ∧
      (∃ U, (∀ x, x ∈ U ↔ ∃ y, x ∈ y ∧ y ∈ X) ∧ (∀ w, w ∈ r ↔ w = U ∨ w = U)) ∧
      (∃ s t, (∀ w, w ∈ s ↔ w = X ∨ w = X) ∧ (∀ w, w ∈ t ↔ w = X ∨ w = r) ∧ (∀ w, w ∈ z ↔ w = s ∨ w = t))” : SetTheorySemiproposition 1)
    ⟨4, fun _ => 2, by simp⟩ (fun _ => C)
  exact ⟨h, fun x => by simpa [IsPair, IsOrdPair] using hh x⟩

end model

/-! ### `NF` 证明的句子 -/

/-- 引理 34.1 第 1 条：`NF` 证明对任意 `A`、`B`，`𝒫₁(A)`、`𝒫₁(B)` 存在，`A ≈ B` 当且仅当 `𝒫₁(A) ≈ 𝒫₁(B)`，
`|A| ≤ |B|` 当且仅当 `|𝒫₁(A)| ≤ |𝒫₁(B)|`。 -/
theorem nf_proves_singletons_equinum_iff :
    NF ⊢ (“∀ A B, ∃ P1A P1B, !isSingletonsOfF A P1A ∧ !isSingletonsOfF B P1B ∧
      (!equinumF A B ↔ !equinumF P1A P1B) ∧ (!cardLeF A B ↔ !cardLeF P1A P1B)” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp only [models_iff]
  have h : ∀ A B : V, ∃ P1A P1B, IsSingletonsOf (· ∈ ·) A P1A ∧ IsSingletonsOf (· ∈ ·) B P1B ∧
      (Equinum (· ∈ ·) A B ↔ Equinum (· ∈ ·) P1A P1B) ∧
      (CardLe (· ∈ ·) A B ↔ CardLe (· ∈ ·) P1A P1B) := by
    intro A B
    obtain ⟨P1A, h1A⟩ := singletonsInstance_of_model (V := V) A
    obtain ⟨P1B, h1B⟩ := singletonsInstance_of_model (V := V) B
    exact ⟨P1A, P1B, h1A, h1B, singletons_equinum_iff extensionality_of_model pairing_of_model
      singletonMapInstance_of_model singletonUnmapInstance_of_model h1A h1B⟩
  simpa using h

/-- 引理 34.1 第 2 条：`NF` 证明对任意 `A`、`B`，`𝒫(A)`、`𝒫(B)` 存在，`|A| ≤ |B|` 推出
`|𝒫(A)| ≤ |𝒫(B)|`，`A ≈ B` 推出 `𝒫(A) ≈ 𝒫(B)`。 -/
theorem nf_proves_power_mono :
    NF ⊢ (“∀ A B, ∃ PA PB, !isPowerOfF A PA ∧ !isPowerOfF B PB ∧
      (!cardLeF A B → !cardLeF PA PB) ∧ (!equinumF A B → !equinumF PA PB)” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp only [models_iff]
  have h : ∀ A B : V, ∃ PA PB, IsPowerOf (· ∈ ·) A PA ∧ IsPowerOf (· ∈ ·) B PB ∧
      (CardLe (· ∈ ·) A B → CardLe (· ∈ ·) PA PB) ∧
      (Equinum (· ∈ ·) A B → Equinum (· ∈ ·) PA PB) := by
    intro A B
    obtain ⟨PA, hPA⟩ := powerInstance_of_model (V := V) A
    obtain ⟨PB, hPB⟩ := powerInstance_of_model (V := V) B
    exact ⟨PA, PB, hPA, hPB, power_cardLe_and_equinum extensionality_of_model pairing_of_model
      imageInstance_of_model imageMapInstance_of_model preimageInstance_of_model hPA hPB⟩
  simpa using h

/-- 引理 34.1 第 3 条：`NF` 证明对每个 `B`，`𝒫₁(B)`、`𝒫(B)`、`𝒫(𝒫₁(B))`、`𝒫₁(𝒫(B))` 存在，并且
`𝒫(𝒫₁(B)) ≈ 𝒫₁(𝒫(B))`。 -/
theorem nf_proves_power_singletons_equinum :
    NF ⊢ (“∀ B, ∃ P1B PB PP1 P1P, !isSingletonsOfF B P1B ∧ !isPowerOfF B PB ∧
      !isPowerOfF P1B PP1 ∧ !isSingletonsOfF PB P1P ∧ !equinumF PP1 P1P” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp only [models_iff]
  have h : ∀ B : V, ∃ P1B PB PP1 P1P, IsSingletonsOf (· ∈ ·) B P1B ∧ IsPowerOf (· ∈ ·) B PB ∧
      IsPowerOf (· ∈ ·) P1B PP1 ∧ IsSingletonsOf (· ∈ ·) PB P1P ∧
      Equinum (· ∈ ·) PP1 P1P := by
    intro B
    obtain ⟨P1B, h1B⟩ := singletonsInstance_of_model (V := V) B
    obtain ⟨PB, hPB⟩ := powerInstance_of_model (V := V) B
    obtain ⟨PP1, hPP1⟩ := powerInstance_of_model (V := V) P1B
    obtain ⟨P1P, hP1P⟩ := singletonsInstance_of_model (V := V) PB
    exact ⟨P1B, PB, PP1, P1P, h1B, hPB, hPP1, hP1P, power_singletons_equinum
      extensionality_of_model pairing_of_model unionInstance_of_model singletonsInstance_of_model
      unionSingletonMapInstance_of_model h1B hPB hPP1 hP1P⟩
  simpa using h

/-- 引理 34.1 最后一段：`NF` 证明对任意 `B`、`C`，`𝒫₁(B) ≈ 𝒫₁(C)` 推出 `𝒫(B) ≈ 𝒫(C)`（`2^κ` 不依赖代表），
`|𝒫₁(B)| ≤ |𝒫₁(C)|` 推出 `|𝒫(B)| ≤ |𝒫(C)|`（`2^κ` 保持 `≤`）。 -/
theorem nf_proves_power_of_singletons :
    NF ⊢ (“∀ B C, ∃ P1B P1C PB PC, !isSingletonsOfF B P1B ∧ !isSingletonsOfF C P1C ∧
      !isPowerOfF B PB ∧ !isPowerOfF C PC ∧
      (!equinumF P1B P1C → !equinumF PB PC) ∧ (!cardLeF P1B P1C → !cardLeF PB PC)” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp only [models_iff]
  have h : ∀ B C : V, ∃ P1B P1C PB PC, IsSingletonsOf (· ∈ ·) B P1B ∧
      IsSingletonsOf (· ∈ ·) C P1C ∧ IsPowerOf (· ∈ ·) B PB ∧ IsPowerOf (· ∈ ·) C PC ∧
      (Equinum (· ∈ ·) P1B P1C → Equinum (· ∈ ·) PB PC) ∧
      (CardLe (· ∈ ·) P1B P1C → CardLe (· ∈ ·) PB PC) := by
    intro B C
    obtain ⟨P1B, h1B⟩ := singletonsInstance_of_model (V := V) B
    obtain ⟨P1C, h1C⟩ := singletonsInstance_of_model (V := V) C
    obtain ⟨PB, hPB⟩ := powerInstance_of_model (V := V) B
    obtain ⟨PC, hPC⟩ := powerInstance_of_model (V := V) C
    exact ⟨P1B, P1C, PB, PC, h1B, h1C, hPB, hPC,
      power_equinum_of_singletons_equinum extensionality_of_model pairing_of_model
        singletonMapInstance_of_model singletonUnmapInstance_of_model imageInstance_of_model
        imageMapInstance_of_model preimageInstance_of_model h1B h1C hPB hPC,
      power_cardLe_of_singletons_cardLe extensionality_of_model pairing_of_model
        singletonMapInstance_of_model singletonUnmapInstance_of_model imageInstance_of_model
        imageMapInstance_of_model preimageInstance_of_model h1B h1C hPB hPC⟩
  simpa using h

end AC.Ch34
