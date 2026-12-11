import AC.Ch33.Basic

/-!
# 乘积框架的构造（定义 33.5）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

Mathlib 没有框架的余积。这里给出乘积框架 `⨁ᵢ Lᵢ` 的一个具体构造，并证明它具有定义 33.5 的
性质（`prodFrame_isFrameCoproduct`），所以第 33 章关于乘积 locale 的陈述不是空的。

正文先作生成元上的自由框架，再对关系生成的同余关系取商，用每个等价类的最大元作代表。
这里的构造与此对应：

* `BasicTuple L`：只在有限多个坐标上不是 `1` 的族 `x`，代表生成元的有限交
  `ι_{i₁}(x_{i₁}) ∧ ⋯ ∧ ι_{iₙ}(x_{iₙ})`。
* 乘积框架 `ProdFrame L` 的元素是这种族组成的集合 `U`，它向下封闭，并且对每个坐标的上确界
  封闭（`IsCIdeal`）：`ι_i` 保持任意上确界的关系要求的正是这一点。这样的 `U` 是它所在的等价类
  中最大的一个。
* `prodInj L i` 是 `u ↦ ι_i(u)`，`lift g` 是性质中的框架同态 `U ↦ ⋁_{x ∈ U} ⋀ᵢ g i (x i)`。
-/

noncomputable section

namespace AC.Ch33

universe u v z

open Order
open scoped Classical

section Construction

variable {ι : Type u} (L : ι → Type v) [∀ i, Frame (L i)]

/-- 定义 33.5 的构造：只在有限多个坐标上不是 `1` 的族 `x`，代表正文的基本开集
`ι_{i₁}(x_{i₁}) ∧ ⋯ ∧ ι_{iₙ}(x_{iₙ})`。 -/
abbrev BasicTuple : Type (max u v) := {x : ∀ i, L i // {i | x i ≠ ⊤}.Finite}

variable {L}

namespace BasicTuple

/-- 定义 33.5 的构造：把族 `x` 的第 `i` 个坐标换成 `a`。 -/
def update (x : BasicTuple L) (i : ι) (a : L i) : BasicTuple L :=
  ⟨Function.update x.1 i a, (x.2.insert i).subset fun j hj => by
    by_cases hji : j = i
    · exact Or.inl hji
    · right
      simpa [Function.update_of_ne hji] using hj⟩

/-- 定义 33.5 的构造：换掉一个坐标后的族就是 `Function.update`。 -/
@[simp] theorem update_val (x : BasicTuple L) (i : ι) (a : L i) :
    (x.update i a).1 = Function.update x.1 i a := rfl

/-- 定义 33.5 的构造：`x` 的第 `i` 个坐标换回 `x i`，得到 `x` 本身。 -/
theorem update_self (x : BasicTuple L) (i : ι) : x.update i (x.1 i) = x :=
  Subtype.ext (Function.update_eq_self i x.1)

/-- 定义 33.5 的构造：处处为 `1` 的族。 -/
def top : BasicTuple L := ⟨fun _ => ⊤, by simp⟩

/-- 定义 33.5 的构造：两个族逐个坐标的交。 -/
def inf (x y : BasicTuple L) : BasicTuple L :=
  ⟨x.1 ⊓ y.1, (x.2.union y.2).subset fun j hj => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hj (by simp [h.1, h.2])⟩

/-- 定义 33.5 的构造：两个族的交不大于第一个族。 -/
theorem inf_le_left' (x y : BasicTuple L) : x.inf y ≤ x := fun _ => inf_le_left

/-- 定义 33.5 的构造：两个族的交不大于第二个族。 -/
theorem inf_le_right' (x y : BasicTuple L) : x.inf y ≤ y := fun _ => inf_le_right

end BasicTuple

/-- 定义 33.5 的构造：至少有一个坐标是 `0` 的族。 -/
def HasBot (x : BasicTuple L) : Prop := ∃ j, x.1 j = ⊥

variable (L) in
/-- 定义 33.5 的构造：乘积框架的元素是基本开集组成的集合 `U`，它向下封闭，并且对每个坐标的
上确界封闭：把 `x` 的第 `i` 个坐标换成 `S` 的每个元素都属于 `U` 时，换成 `⋁S` 也属于 `U`。 -/
structure IsCIdeal (U : Set (BasicTuple L)) : Prop where
  lower : ∀ ⦃x y : BasicTuple L⦄, x ≤ y → y ∈ U → x ∈ U
  cover : ∀ (x : BasicTuple L) (i : ι) (S : Set (L i)),
    (∀ a ∈ S, x.update i a ∈ U) → x.update i (sSup S) ∈ U

/-- 定义 33.5 的构造：有一个坐标是 `0` 的族属于每个 `U`（取 `S = ∅`）。 -/
theorem IsCIdeal.mem_of_hasBot {U : Set (BasicTuple L)} (hU : IsCIdeal L U) {x : BasicTuple L}
    (hx : HasBot x) : x ∈ U := by
  obtain ⟨j, hj⟩ := hx
  have h := hU.cover x j ∅ (by simp)
  rwa [sSup_empty, ← hj, BasicTuple.update_self] at h

variable (L) in
/-- 定义 33.5：乘积框架 `⨁ᵢ Lᵢ`。 -/
def ProdFrame : Type (max u v) := {U : Set (BasicTuple L) // IsCIdeal L U}

namespace ProdFrame

/-- 定义 33.5 的构造：乘积框架的元素按包含关系排列。 -/
instance : PartialOrder (ProdFrame L) :=
  inferInstanceAs (PartialOrder {U : Set (BasicTuple L) // IsCIdeal L U})

/-- 定义 33.5 的构造：一族元素的交集仍向下封闭、对每个坐标的上确界封闭，是它们的下确界。 -/
instance : InfSet (ProdFrame L) :=
  ⟨fun S => ⟨{x | ∀ U ∈ S, x ∈ U.1},
    ⟨fun _ _ hxy hy V hV => V.2.lower hxy (hy V hV),
      fun x i T hT U hU => U.2.cover x i T fun a ha => hT a ha U hU⟩⟩⟩

/-- 定义 33.5 的构造：一族元素的下确界是交集，由此得到完备格的结构。 -/
instance : CompleteLattice (ProdFrame L) :=
  completeLatticeOfInf _ fun _ => ⟨fun U hU _ hx => hx U hU, fun _ hV _ hx _ hU => hV hU hx⟩

/-- 定义 33.5 的构造：乘积框架的两个元素有相同的成员时相等。 -/
theorem ext' {U V : ProdFrame L} (h : ∀ x, x ∈ U.1 ↔ x ∈ V.1) : U = V := Subtype.ext (Set.ext h)

/-- 定义 33.5 的构造：两个元素的下确界是它们的交集。 -/
theorem mem_inf {U V : ProdFrame L} {x : BasicTuple L} : x ∈ (U ⊓ V).1 ↔ x ∈ U.1 ∧ x ∈ V.1 := by
  constructor
  · intro hx
    exact ⟨(inf_le_left : U ⊓ V ≤ U) hx, (inf_le_right : U ⊓ V ≤ V) hx⟩
  · rintro ⟨hU, hV⟩
    let W : ProdFrame L := ⟨U.1 ∩ V.1, ⟨fun _ _ hxy hy => ⟨U.2.lower hxy hy.1, V.2.lower hxy hy.2⟩,
      fun x i T hT => ⟨U.2.cover x i T fun a ha => (hT a ha).1,
        V.2.cover x i T fun a ha => (hT a ha).2⟩⟩⟩
    exact (le_inf (show W ≤ U from fun _ h => h.1) (show W ≤ V from fun _ h => h.2) : W ≤ U ⊓ V)
      ⟨hU, hV⟩

/-- 定义 33.5 的构造：最大元含有每个族。 -/
theorem mem_top {x : BasicTuple L} : x ∈ (⊤ : ProdFrame L).1 := by
  let W : ProdFrame L := ⟨Set.univ, ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩⟩
  exact (le_top : W ≤ ⊤) trivial

/-- 定义 33.5 的构造：`x` 属于 `⋁S`，当且仅当 `x` 属于 `S` 的每个上界。 -/
theorem mem_sSup {S : Set (ProdFrame L)} {x : BasicTuple L} :
    x ∈ (sSup S).1 ↔ ∀ V : ProdFrame L, (∀ U ∈ S, U ≤ V) → x ∈ V.1 :=
  ⟨fun hx V hV => (sSup_le hV : sSup S ≤ V) hx, fun h => h _ fun _ hU => le_sSup hU⟩

/-- 定义 33.5 的构造：有限多个元素的下确界是它们的交集。 -/
theorem mem_finset_inf {κ : Type*} (F : Finset κ) (f : κ → ProdFrame L) {x : BasicTuple L} :
    x ∈ (F.inf f).1 ↔ ∀ k ∈ F, x ∈ (f k).1 := by
  induction F using Finset.induction_on with
  | empty => simpa using mem_top
  | insert a F _ ih => simp [Finset.inf_insert, mem_inf, ih]

/-- 定义 33.5 的构造：框架的分配律。设 `T = ⋁{a ∧ b : b ∈ s}`，"`z ≤ y`、`z ∈ a` 推出 `z ∈ T`"的
`y` 组成乘积框架的一个元素，它包含 `s` 的每个成员，所以包含 `⋁s`。 -/
theorem inf_sSup_le (a : ProdFrame L) (s : Set (ProdFrame L)) : a ⊓ sSup s ≤ ⨆ b ∈ s, a ⊓ b := by
  set T : ProdFrame L := ⨆ b ∈ s, a ⊓ b
  have hT : ∀ b ∈ s, a ⊓ b ≤ T := fun b hb => le_iSup₂ (f := fun b _ => a ⊓ b) b hb
  have hW : IsCIdeal L {y | ∀ z, z ≤ y → z ∈ a.1 → z ∈ T.1} := by
    refine ⟨fun x y hxy hy z hzx hza => hy z (hzx.trans hxy) hza, fun x i S hS z hz hza => ?_⟩
    have hzi : z.1 i ≤ sSup S := by simpa using hz i
    -- 对 `t ∈ S`，`z` 的第 `i` 个坐标换成 `z i ∧ t`，它属于 `T`。
    have hmem : ∀ t ∈ S, z.update i (z.1 i ⊓ t) ∈ T.1 := by
      intro t ht
      refine hS t ht _ (fun j => ?_) (a.2.lower (fun j => ?_) hza)
      · by_cases hj : j = i
        · subst hj
          simp
        · have := hz j
          simp only [BasicTuple.update_val, Function.update_of_ne hj] at this ⊢
          exact this
      · by_cases hj : j = i
        · subst hj
          simp
        · simp [Function.update_of_ne hj]
    have h := T.2.cover z i ((z.1 i ⊓ ·) '' S) (by rintro _ ⟨t, ht, rfl⟩; exact hmem t ht)
    rwa [sSup_image, ← inf_sSup_eq, inf_eq_left.2 hzi, BasicTuple.update_self] at h
  have hle : sSup s ≤ (⟨_, hW⟩ : ProdFrame L) := sSup_le fun b hb y hy z hzy hza =>
    hT b hb (mem_inf.2 ⟨hza, b.2.lower hzy hy⟩)
  rintro x hx
  exact hle (mem_inf.1 hx).2 x le_rfl (mem_inf.1 hx).1

/-- 定义 33.5 的构造：乘积框架是框架。 -/
instance : Order.Frame (ProdFrame L) := .ofMinimalAxioms ⟨inf_sSup_le⟩

end ProdFrame

open ProdFrame

variable (L) in
/-- 定义 33.5 的构造：`ι_i(a)` 的元素是第 `i` 个坐标不大于 `a`、或者有一个坐标是 `0` 的族。 -/
def injSet (i : ι) (a : L i) : Set (BasicTuple L) := {x | x.1 i ≤ a ∨ HasBot x}

/-- 定义 33.5 的构造的一步：若 `x` 的第 `k` 个坐标换成 `t` 后有一个坐标是 `0`，而 `x` 在 `k` 以外
没有坐标是 `0`，则 `t = 0`。 -/
theorem eq_bot_of_hasBot_update {x : BasicTuple L} {k : ι} {t : L k}
    (hb : ∀ j, j ≠ k → x.1 j ≠ ⊥) (h : HasBot (x.update k t)) : t = ⊥ := by
  obtain ⟨j, hj⟩ := h
  by_cases hjk : j = k
  · subst hjk
    simpa using hj
  · exact absurd (by simpa [Function.update_of_ne hjk] using hj) (hb j hjk)

/-- 定义 33.5 的构造：`ι_i(a)` 向下封闭，并且对每个坐标的上确界封闭。 -/
theorem isCIdeal_injSet (i : ι) (a : L i) : IsCIdeal L (injSet L i a) := by
  constructor
  · rintro x y hxy (hy | ⟨j, hj⟩)
    · exact Or.inl ((hxy i).trans hy)
    · exact Or.inr ⟨j, le_bot_iff.1 (hj ▸ hxy j)⟩
  · intro x k S hS
    by_cases hb : ∃ j, j ≠ k ∧ x.1 j = ⊥
    · obtain ⟨j, hjk, hj⟩ := hb
      exact Or.inr ⟨j, by simp [Function.update_of_ne hjk, hj]⟩
    · push Not at hb
      have hS' : ∀ t ∈ S, Function.update x.1 k t i ≤ a ∨ t = ⊥ := fun t ht =>
        (hS t ht).imp id (eq_bot_of_hasBot_update hb)
      by_cases hki : k = i
      · subst hki
        left
        simp only [BasicTuple.update_val, Function.update_self]
        exact sSup_le fun t ht => (hS' t ht).elim (by simpa using ·) (fun h => h ▸ bot_le)
      · by_cases hxa : x.1 i ≤ a
        · left
          simpa [Function.update_of_ne (Ne.symm hki)] using hxa
        · right
          refine ⟨k, ?_⟩
          simp only [BasicTuple.update_val, Function.update_self]
          refine sSup_eq_bot.2 fun t ht => (hS' t ht).resolve_left ?_
          simpa [Function.update_of_ne (Ne.symm hki)] using hxa

variable (L) in
/-- 定义 33.5 的构造：`ι_i(a)` 作为乘积框架的元素。 -/
def injElem (i : ι) (a : L i) : ProdFrame L := ⟨injSet L i a, isCIdeal_injSet i a⟩

/-- 定义 33.5 的构造：`x ∈ ι_i(a)`，当且仅当 `x i ≤ a` 或者 `x` 有一个坐标是 `0`。 -/
theorem mem_injElem {i : ι} {a : L i} {x : BasicTuple L} :
    x ∈ (injElem L i a).1 ↔ x.1 i ≤ a ∨ HasBot x := Iff.rfl

variable (L) in
/-- 定义 33.5：`u ↦ ι_i(u)`，从 `L i` 到乘积框架的框架同态。 -/
def prodInj (i : ι) : FrameHom (L i) (ProdFrame L) where
  toFun := injElem L i
  map_inf' a b := ext' fun x => by
    rw [mem_inf, mem_injElem, mem_injElem, mem_injElem, le_inf_iff]
    tauto
  map_top' := ext' fun _ => ⟨fun _ => mem_top, fun _ => Or.inl le_top⟩
  map_sSup' S := by
    apply le_antisymm
    · rintro x (hx | hb) <;> rw [mem_sSup] <;> intro V hV
      · have hmem : ∀ s ∈ S, x.update i (x.1 i ⊓ s) ∈ V.1 := fun s hs =>
          hV _ ⟨s, hs, rfl⟩ (Or.inl (by simp))
        have h := V.2.cover x i ((x.1 i ⊓ ·) '' S) (by rintro _ ⟨s, hs, rfl⟩; exact hmem s hs)
        rwa [sSup_image, ← inf_sSup_eq, inf_eq_left.2 hx, BasicTuple.update_self] at h
      · exact V.2.mem_of_hasBot hb
    · refine sSup_le ?_
      rintro _ ⟨s, hs, rfl⟩ x (hx | hb)
      · exact Or.inl (hx.trans (le_sSup hs))
      · exact Or.inr hb

/-- 定义 33.5 的构造：至少有一个坐标是 `0` 的族组成乘积框架的一个元素。 -/
theorem isCIdeal_hasBot : IsCIdeal L {x | HasBot x} := by
  constructor
  · rintro x y hxy ⟨j, hj⟩
    exact ⟨j, le_bot_iff.1 (hj ▸ hxy j)⟩
  · intro x k S hS
    by_cases hb : ∃ j, j ≠ k ∧ x.1 j = ⊥
    · obtain ⟨j, hjk, hj⟩ := hb
      exact ⟨j, by simp [Function.update_of_ne hjk, hj]⟩
    · push Not at hb
      refine ⟨k, ?_⟩
      simp only [BasicTuple.update_val, Function.update_self]
      exact sSup_eq_bot.2 fun t ht => eq_bot_of_hasBot_update hb (hS t ht)

/-- 定理 33.2 的证明：若每个 `L i` 中 `0 ≠ 1`，则乘积框架中 `0 ≠ 1`。乘积框架的最小元包含于
"有一个坐标是 `0`"的族组成的元素，而处处为 `1` 的族属于最大元，不在其中。 -/
theorem prodFrame_bot_ne_top (h : ∀ i, (⊥ : L i) ≠ ⊤) : (⊥ : ProdFrame L) ≠ ⊤ := by
  intro hbt
  have hle : (⊥ : ProdFrame L) ≤ ⟨_, isCIdeal_hasBot⟩ := bot_le
  have htop : BasicTuple.top ∈ (⊤ : ProdFrame L).1 := mem_top
  rw [← hbt] at htop
  obtain ⟨j, hj⟩ := hle htop
  exact h j hj.symm

end Construction

section Lift

open ProdFrame

variable {ι : Type u} {L : ι → Type v} [∀ i, Frame (L i)] {M : Type z} [Frame M]
  (g : ∀ i, FrameHom (L i) M)

/-- 定义 33.5 的构造：基本开集 `x` 在 `M` 中的值 `⋀ᵢ g i (x i)`，只有有限多项不是 `1`。 -/
def basicVal (x : BasicTuple L) : M := ⨅ i, g i (x.1 i)

/-- 定义 33.5 的构造：基本开集的值随族增大而增大。 -/
theorem basicVal_mono {x y : BasicTuple L} (h : x ≤ y) : basicVal g x ≤ basicVal g y :=
  iInf_mono fun i => OrderHomClass.mono (g i) (h i)

/-- 定义 33.5 的构造：两个族的交的值是两个值的交，因为每个 `g i` 保持 `∧`。 -/
theorem basicVal_inf (x y : BasicTuple L) : basicVal g (x.inf y) = basicVal g x ⊓ basicVal g y := by
  simp only [basicVal, BasicTuple.inf, Pi.inf_apply, map_inf, iInf_inf_eq]

/-- 定义 33.5 的构造：把第 `i` 个坐标换成 `a`，值是第 `i` 个坐标为 `1` 时的值与 `g i a` 的交。 -/
theorem basicVal_update (x : BasicTuple L) (i : ι) (a : L i) :
    basicVal g (x.update i a) = basicVal g (x.update i ⊤) ⊓ g i a := by
  apply le_antisymm
  · refine le_inf (iInf_mono fun j => ?_) (iInf_le_of_le i (by simp))
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
  · refine le_iInf fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp
    · exact inf_le_left.trans (iInf_le_of_le j (by simp [Function.update_of_ne hj]))

/-- 定义 33.5 的构造：乘积框架的性质中的框架同态 `U ↦ ⋁_{x ∈ U} ⋀ᵢ g i (x i)`。 -/
def lift : FrameHom (ProdFrame L) M where
  toFun U := ⨆ x ∈ U.1, basicVal g x
  map_inf' U V := by
    apply le_antisymm
    · exact le_inf (iSup₂_mono' fun x hx => ⟨x, (mem_inf.1 hx).1, le_rfl⟩)
        (iSup₂_mono' fun x hx => ⟨x, (mem_inf.1 hx).2, le_rfl⟩)
    · rw [iSup₂_inf_eq]
      refine iSup₂_le fun x hx => ?_
      rw [inf_iSup₂_eq]
      refine iSup₂_le fun y hy => ?_
      rw [← basicVal_inf]
      exact le_iSup₂_of_le (x.inf y)
        (mem_inf.2 ⟨U.2.lower (x.inf_le_left' y) hx, V.2.lower (x.inf_le_right' y) hy⟩) le_rfl
  map_top' := top_le_iff.1 (le_iSup₂_of_le BasicTuple.top mem_top (by simp [basicVal, BasicTuple.top]))
  map_sSup' S := by
    apply le_antisymm
    · set m := sSup ((fun U : ProdFrame L => ⨆ x ∈ U.1, basicVal g x) '' S)
      -- `{x : ⋀ᵢ g i (x i) ≤ m}` 是乘积框架的元素，包含 `S` 的每个成员。
      have hW : IsCIdeal L {x | basicVal g x ≤ m} := by
        refine ⟨fun x y hxy hy => (basicVal_mono g hxy).trans hy, fun x i T hT => ?_⟩
        show basicVal g (x.update i (sSup T)) ≤ m
        rw [basicVal_update, map_sSup, sSup_image, inf_iSup₂_eq]
        exact iSup₂_le fun t ht => by rw [← basicVal_update]; exact hT t ht
      have hle : sSup S ≤ (⟨_, hW⟩ : ProdFrame L) := sSup_le fun U hU y hy =>
        le_sSup_of_le ⟨U, hU, rfl⟩ (le_iSup₂_of_le (f := fun x (_ : x ∈ U.1) => basicVal g x) y hy le_rfl)
      exact iSup₂_le fun x hx => hle hx
    · refine sSup_le ?_
      rintro _ ⟨U, hU, rfl⟩
      exact iSup₂_mono' fun x hx => ⟨x, (le_sSup hU : U ≤ sSup S) hx, le_rfl⟩

/-- 定义 33.5 的构造：`lift g ∘ ι_i = g i`。 -/
theorem lift_comp_prodInj (i : ι) : (lift g).comp (prodInj L i) = g i := by
  ext a
  show (⨆ x ∈ injSet L i a, basicVal g x) = g i a
  apply le_antisymm
  · refine iSup₂_le fun x hx => ?_
    rcases hx with hx | ⟨j, hj⟩
    · exact (iInf_le _ i).trans (OrderHomClass.mono (g i) hx)
    · exact (iInf_le _ j).trans (by rw [hj, map_bot]; exact bot_le)
  · refine le_iSup₂_of_le (BasicTuple.top.update i a) (Or.inl (by simp)) ?_
    rw [basicVal_update]
    simp [basicVal, BasicTuple.top]

/-- 定义 33.5 的构造：基本开集 `x` 对应乘积框架的元素 `{y : y ≤ x，或 y 有一个坐标是 0}`，
它是有限多个 `ι_i(x i)` 的交，每个满足 `k ∘ ι_i = g i` 的框架同态 `k` 把它送到 `⋀ᵢ g i (x i)`。 -/
theorem exists_basic (x : BasicTuple L) : ∃ B : ProdFrame L,
    (∀ y, y ∈ B.1 ↔ y ≤ x ∨ HasBot y) ∧
      ∀ k : FrameHom (ProdFrame L) M, (∀ i, k.comp (prodInj L i) = g i) → k B = basicVal g x := by
  obtain ⟨F, hF⟩ := x.2.exists_finset
  refine ⟨F.inf fun i => prodInj L i (x.1 i), fun y => ?_, fun k hk => ?_⟩
  · rw [mem_finset_inf]
    constructor
    · intro h
      by_cases hb : HasBot y
      · exact Or.inr hb
      · refine Or.inl fun i => ?_
        by_cases hi : i ∈ F
        · exact (h i hi).resolve_right hb
        · have : x.1 i = ⊤ := by simpa [hF] using hi
          rw [this]
          exact le_top
    · rintro (h | h) i _
      exacts [Or.inl (h i), Or.inr h]
  · rw [map_finset_inf]
    have hk' : ∀ i, k (prodInj L i (x.1 i)) = g i (x.1 i) := fun i => DFunLike.congr_fun (hk i) _
    simp only [Function.comp_def, hk', Finset.inf_eq_iInf, basicVal]
    apply le_antisymm
    · refine le_iInf fun i => ?_
      by_cases hi : i ∈ F
      · exact iInf₂_le i hi
      · have : x.1 i = ⊤ := by simpa [hF] using hi
        rw [this, map_top]
        exact le_top
    · exact le_iInf₂ fun i _ => iInf_le _ i

end Lift

open ProdFrame in
/-- 定义 33.5：`ProdFrame L` 连同 `prodInj L` 具有乘积框架的性质：对每个框架 `M` 和每一族框架同态
`g i`，恰有一个框架同态 `h` 使 `h ∘ ι_i = g i`，即 `lift g`。 -/
theorem prodFrame_isFrameCoproduct {ι : Type u} (L : ι → Type v) [∀ i, Frame (L i)] :
    IsFrameCoproduct.{z} L (ProdFrame L) (prodInj L) := by
  intro M _ g
  refine ⟨lift g, lift_comp_prodInj g, fun k hk => ?_⟩
  -- `U` 是它的元素对应的基本开集的上确界。
  ext U
  let Bs : Set (ProdFrame L) :=
    {B | ∃ x ∈ U.1, ∀ y, y ∈ B.1 ↔ y ≤ x ∨ HasBot y}
  have hU : U = sSup Bs := by
    apply le_antisymm
    · intro x hx
      obtain ⟨B, hB, -⟩ := exists_basic g x
      exact (le_sSup ⟨x, hx, hB⟩ : B ≤ sSup Bs) ((hB x).2 (Or.inl le_rfl))
    · refine sSup_le ?_
      rintro B ⟨x, hx, hB⟩ y hy
      rcases (hB y).1 hy with h | h
      exacts [U.2.lower h hx, U.2.mem_of_hasBot h]
  have hval : ∀ (k : FrameHom (ProdFrame L) M), (∀ i, k.comp (prodInj L i) = g i) →
      ∀ B ∈ Bs, ∃ x ∈ U.1, k B = basicVal g x := by
    rintro k hk B ⟨x, hx, hB⟩
    obtain ⟨B', hB', hkB'⟩ := exists_basic g x
    have : B = B' := ext' fun y => (hB y).trans (hB' y).symm
    exact ⟨x, hx, this ▸ hkB' k hk⟩
  apply le_antisymm
  · rw [hU, map_sSup]
    refine sSup_le ?_
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨x, hx, hkx⟩ := hval k hk B hB
    rw [hkx]
    refine le_iSup₂_of_le (f := fun x (_ : x ∈ (sSup Bs).1) => basicVal g x) x ?_ le_rfl
    rwa [← hU]
  · refine iSup₂_le fun x hx => ?_
    obtain ⟨B, hB, hkB⟩ := exists_basic g x
    rw [← hkB k hk]
    refine OrderHomClass.mono k ?_
    rw [hU]
    exact le_sSup ⟨x, hx, hB⟩

end AC.Ch33
