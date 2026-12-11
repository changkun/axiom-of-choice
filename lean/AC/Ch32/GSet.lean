import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import AC.Ch32.Topos

/-!
# G-集合范畴（命题 32.2，定理 32.5）

`G`-集合范畴是 Mathlib 的 `Action (Type u) G`：对象 `X` 是一个类型 `X.V` 和 `G` 在它上面的作用，
`X.ρ g x` 是正文的 `gx`；态射 `f : X ⟶ Y` 是保持作用的函数 `f.hom`。`G` 以左乘作用于自身是
`regularGSet G`，与 Mathlib 的 `Action.leftRegular G` 相同。

* 命题 32.2 第 1 条：照正文证明，满态射用到 `{0,1}` 上的平凡作用，单态射用到 `G` 本身。
* 命题 32.2 第 2 条：`G`-集合范畴是 topos（终对象和纤维积来自 Mathlib，指数对象和子对象分类子
  具体写出），并且每个子对象都有补。
* 命题 32.2 第 3 条：照正文证明。
* 定理 32.5：照正文证明，指数对象 `Y^A` 是从 `A` 到 `Y` 的全体函数，作用是
  `(gφ)(a) = gφ(g⁻¹a)`；反方向照正文用平凡作用。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch32

open CategoryTheory Limits

universe u

section GSet

variable {G : Type u} [Group G]

/-- 例 32.1 第 4 条（`G`-集合）：由满足 `act 1 v = v`、`act (g * h) v = act g (act h v)` 的作用得到的 `G`-集合。 -/
abbrev gset (V : Type u) (act : G → V → V) (one : ∀ v, act 1 v = v)
    (mul : ∀ g h v, act (g * h) v = act g (act h v)) : Action (Type u) G where
  V := V
  ρ := (TypeCat.endEquiv V).toMonoidHom.comp
    { toFun := fun g => (act g : Function.End V), map_one' := funext one,
      map_mul' := fun g h => funext (mul g h) }

/-- 例 32.1 第 4 条：`G`-集合之间保持作用的函数 `f` 给出的态射。 -/
def gsetHom {X Y : Action (Type u) G} (f : X.V → Y.V)
    (hf : ∀ (g : G) x, f (X.ρ g x) = Y.ρ g (f x)) : X ⟶ Y where
  hom := TypeCat.ofHom f
  comm g := by ext x; exact hf g x

/-- 例 32.1 第 4 条：`gsetHom f hf` 在元素上的值就是 `f`。 -/
theorem gsetHom_apply {X Y : Action (Type u) G} (f : X.V → Y.V) (hf) (x : X.V) :
    (gsetHom f hf).hom x = f x :=
  rfl

/-- 例 32.1 第 4 条：态射保持作用，`f (g x) = g f(x)`。 -/
theorem hom_comm {X Y : Action (Type u) G} (f : X ⟶ Y) (g : G) (x : X.V) :
    f.hom (X.ρ g x) = Y.ρ g (f.hom x) := by
  simpa using ConcreteCategory.congr_hom (f.comm g) x

/-- 例 32.1 第 4 条：两个态射在每个元素上的值相同，就相等。 -/
theorem hom_ext' {X Y : Action (Type u) G} {f f' : X ⟶ Y} (h : ∀ x, f.hom x = f'.hom x) :
    f = f' :=
  Action.hom_ext _ _ (TypeCat.Hom.ext (TypeCat.Fun.ext (funext h)))

/-- 例 32.1 第 4 条：单位元的作用是恒等，`ex = x`。 -/
theorem ρ_one_apply (X : Action (Type u) G) (x : X.V) : X.ρ 1 x = x := by
  simp

/-- 命题 32.2、定理 32.5 反方向：平凡作用的 `G`-集合。 -/
abbrev trivialGSet (V : Type u) : Action (Type u) G :=
  gset V (fun _ v => v) (fun _ => rfl) (fun _ _ _ => rfl)

/-- 命题 32.2 第 3 条：单元素集 `1`，`G` 平凡地作用。 -/
abbrev oneGSet : Action (Type u) G := trivialGSet PUnit

/-- 命题 32.2 第 1 条和第 2 条：`{0,1}`，`G` 平凡地作用。 -/
abbrev twoGSet : Action (Type u) G := trivialGSet (ULift.{u} Bool)

/-- 命题 32.2 第 3 条：到单元素集的态射。 -/
def toOne (X : Action (Type u) G) : X ⟶ oneGSet :=
  gsetHom (fun _ => PUnit.unit) (fun _ _ => rfl)

/-- 命题 32.2 第 2 条：单元素集是 `G`-集合范畴的终对象。 -/
def isTerminalOne : IsTerminal (oneGSet : Action (Type u) G) :=
  IsTerminal.ofUniqueHom toOne (fun _ _ => hom_ext' fun _ => rfl)

variable (G) in
/-- 命题 32.2：`G` 以左乘作用于自身得到的 `G`-集合（与 Mathlib 的 `Action.leftRegular G` 相同）。 -/
abbrev regularGSet : Action (Type u) G :=
  gset G (fun g h => g * h) one_mul mul_assoc

/-- 命题 32.2 第 1 条：元素 `x` 的轨道映射 `G ⟶ X`，`g ↦ gx`。 -/
def orbitMap (X : Action (Type u) G) (x : X.V) : regularGSet G ⟶ X :=
  gsetHom (fun g => X.ρ g x) (fun (g h : G) => by
    change X.ρ (g * h) x = X.ρ g (X.ρ h x)
    simp [map_mul])

/-- 命题 32.2 第 1 条：轨道映射在单位元处的值是 `x`。 -/
theorem orbitMap_one (X : Action (Type u) G) (x : X.V) : (orbitMap X x).hom (1 : G) = x :=
  ρ_one_apply X x

/-- 命题 32.2 第 1 条：态射的像在作用下封闭，`gx` 在像中当且仅当 `x` 在像中。 -/
theorem smul_mem_range_iff {X Y : Action (Type u) G} (q : Y ⟶ X) (g : G) (x : X.V) :
    X.ρ g x ∈ Set.range q.hom ↔ x ∈ Set.range q.hom := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Y.ρ g⁻¹ y, ?_⟩
    rw [hom_comm, hy, Action.ρ_inv_self_apply]
  · rintro ⟨y, rfl⟩
    exact ⟨Y.ρ g y, hom_comm q g y⟩

open Classical in
/-- 命题 32.2 第 1 条：`X` 的子集 `P` 的特征函数，作为到 `{0,1}` 的态射；`P` 在作用下封闭时它保持作用。 -/
noncomputable def charHom (X : Action (Type u) G) (P : Set X.V)
    (hP : ∀ g x, X.ρ g x ∈ P ↔ x ∈ P) : X ⟶ twoGSet :=
  gsetHom (fun x => ⟨decide (x ∈ P)⟩) (fun g x => by
    change (⟨decide (X.ρ g x ∈ P)⟩ : ULift Bool) = ⟨decide (x ∈ P)⟩
    rw [hP])

open Classical in
/-- 命题 32.2 第 1 条：`charHom` 在 `x` 处的值是 `x ∈ P` 的真值。 -/
theorem charHom_apply (X : Action (Type u) G) (P : Set X.V) (hP) (x : X.V) :
    (charHom X P hP).hom x = ⟨decide (x ∈ P)⟩ :=
  rfl

/-- 命题 32.2 第 1 条（满态射）：在 `G`-集合范畴中，态射是满态射当且仅当它是满射。
满射是满态射，证明与命题 32.1 相同；反过来，像 `q[Y]` 在作用下封闭，它的特征函数 `u` 和常值 `1`
的函数 `v` 都保持作用，`u ∘ q = v ∘ q`。 -/
theorem gset_epi_iff_surjective {X Y : Action (Type u) G} (q : Y ⟶ X) :
    Epi q ↔ Function.Surjective q.hom := by
  constructor
  · intro hq x
    classical
    let P := Set.range q.hom
    have huv : q ≫ charHom X P (smul_mem_range_iff q) =
        q ≫ gsetHom (Y := twoGSet) (fun _ => ⟨true⟩) (fun _ _ => rfl) := hom_ext' fun y => by
      change (⟨decide (q.hom y ∈ P)⟩ : ULift Bool) = ⟨true⟩
      simp [P]
    have h := congrArg (fun f => f.hom x) ((cancel_epi q).1 huv)
    change (⟨decide (x ∈ P)⟩ : ULift Bool) = ⟨true⟩ at h
    simpa [P] using h
  · intro hs
    refine ⟨fun {Z} a b h => hom_ext' fun x => ?_⟩
    obtain ⟨y, rfl⟩ := hs x
    exact congrArg (fun f => f.hom y) h

/-- 命题 32.2 第 1 条（单态射）：在 `G`-集合范畴中，态射是单态射当且仅当它是单射。
反过来的方向用 `G` 本身：`m(a) = m(a')` 时，`g ↦ ga` 与 `g ↦ ga'` 与 `m` 的复合相同。 -/
theorem gset_mono_iff_injective {A X : Action (Type u) G} (m : A ⟶ X) :
    Mono m ↔ Function.Injective m.hom := by
  constructor
  · intro hm a a' h
    have hc : orbitMap A a ≫ m = orbitMap A a' ≫ m := hom_ext' fun (g : G) => by
      change m.hom (A.ρ g a) = m.hom (A.ρ g a')
      rw [hom_comm, hom_comm, h]
    have h' := congrArg (fun f => f.hom (1 : G)) ((cancel_mono m).1 hc)
    change A.ρ 1 a = A.ρ 1 a' at h'
    simpa using h'
  · intro hinj
    exact ⟨fun {Z} a b h => hom_ext' fun z => hinj (congrArg (fun f => f.hom z) h)⟩

/-- 命题 32.2 第 3 条：设 `G` 至少有两个元素，则从 `G` 到单元素集 `1` 的态射是满态射，没有右逆。
右逆 `s` 给出 `c = s(0)`，`1` 中的作用平凡，所以对每个 `g` 有 `c = gc`，于是 `g = e`。 -/
theorem gset_toOne_epi_not_split [Nontrivial G] :
    Epi (toOne (regularGSet G)) ∧
      ¬ ∃ s : oneGSet ⟶ regularGSet G, s ≫ toOne (regularGSet G) = 𝟙 oneGSet := by
  refine ⟨(gset_epi_iff_surjective _).2 fun _ => ⟨(1 : G), rfl⟩, ?_⟩
  rintro ⟨s, -⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  -- `c = s(g0) = g s(0) = g c`。
  let c : G := s.hom PUnit.unit
  have h : c = g * c := hom_comm s g PUnit.unit
  exact hg (by simpa using h.symm)

/-- 命题 32.2 第 3 条之后：设 `G` 至少有两个元素，则 `G`-集合范畴不满足外部选择公理。 -/
theorem gset_not_externalChoice [Nontrivial G] : ¬ ExternalChoice (Action (Type u) G) :=
  fun h => gset_toOne_epi_not_split.2 (h _ gset_toOne_epi_not_split.1)

/-! ### 子对象与补（命题 32.2 第 2 条） -/

/-- 命题 32.2 第 2 条：`X` 的在作用下封闭的子集 `P` 组成的 `G`-集合。 -/
abbrev subGSet (X : Action (Type u) G) (P : Set X.V) (hP : ∀ g x, X.ρ g x ∈ P ↔ x ∈ P) :
    Action (Type u) G :=
  gset P (fun g x => ⟨X.ρ g x, (hP g x).2 x.2⟩) (fun x => Subtype.ext (ρ_one_apply X x))
    (fun g h x => Subtype.ext (by simp [map_mul]))

/-- 命题 32.2 第 2 条：封闭子集的包含映射。 -/
def subGSetIncl (X : Action (Type u) G) (P : Set X.V) (hP : ∀ g x, X.ρ g x ∈ P ↔ x ∈ P) :
    subGSet X P hP ⟶ X :=
  gsetHom (fun x => x.1) (fun _ _ => rfl)

/-- 命题 32.2 第 2 条：包含映射的像是 `P`。 -/
theorem range_subGSetIncl (X : Action (Type u) G) (P : Set X.V) (hP) :
    Set.range (subGSetIncl X P hP).hom = P := by
  ext x
  exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- 命题 32.2 第 2 条：包含映射是单态射。 -/
instance (X : Action (Type u) G) (P : Set X.V) (hP) : Mono (subGSetIncl X P hP) :=
  (gset_mono_iff_injective _).2 Subtype.val_injective

/-- 命题 32.2 第 2 条：由第 1 条，子对象之间的包含就是像的包含。 -/
theorem subobject_le_iff {X : Action (Type u) G} (S T : Subobject X) :
    S ≤ T ↔ Set.range S.arrow.hom ⊆ Set.range T.arrow.hom := by
  constructor
  · intro h
    rintro _ ⟨s, rfl⟩
    exact ⟨(Subobject.ofLE S T h).hom s, congrArg (fun f => f.hom s) (Subobject.ofLE_arrow h)⟩
  · intro h
    have hinj := (gset_mono_iff_injective T.arrow).1 inferInstance
    choose k hk using fun s => h ⟨s, rfl⟩
    refine Subobject.le_of_comm (gsetHom k (fun g s => hinj ?_)) (hom_ext' fun s => hk s)
    rw [hk, hom_comm S.arrow, hom_comm T.arrow, hk]

/-- 命题 32.2 第 2 条：像是全体时，子对象是 `⊤`。 -/
theorem subobject_eq_top_of_surjective {X : Action (Type u) G} (S : Subobject X)
    (h : Function.Surjective S.arrow.hom) : S = ⊤ :=
  top_le_iff.1 ((subobject_le_iff _ _).2 fun x _ => h x)

/-- 命题 32.2 第 2 条：单态射 `f` 代表的子对象的像就是 `f` 的像。 -/
theorem range_mk_arrow {A X : Action (Type u) G} (f : A ⟶ X) [Mono f] :
    Set.range (Subobject.mk f).arrow.hom = Set.range f.hom := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, rfl⟩
    exact ⟨(Subobject.underlyingIso f).hom.hom a,
      congrArg (fun h => h.hom a) (Subobject.underlyingIso_hom_comp_eq_mk f)⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨(Subobject.underlyingIso f).inv.hom a,
      congrArg (fun h => h.hom a) (Subobject.underlyingIso_arrow f)⟩

/-- 命题 32.2 第 2 条（布尔性）：每个子对象都有补。子对象 `A` 的补是 `A` 的像的补集，
它在作用下封闭；交是最小的子对象，并是 `X` 本身。 -/
theorem gset_isBoolean : IsBoolean (Action (Type u) G) := by
  intro X A
  let P : Set X.V := (Set.range A.arrow.hom)ᶜ
  have hP : ∀ g x, X.ρ g x ∈ P ↔ x ∈ P := fun g x => not_congr (smul_mem_range_iff A.arrow g x)
  have hB : Set.range (Subobject.mk (subGSetIncl X P hP)).arrow.hom = P := by
    rw [range_mk_arrow, range_subGSetIncl]
  refine ⟨Subobject.mk (subGSetIncl X P hP), ?_, ?_⟩
  · -- `D` 包含于 `A` 和它的补，它的像是空的，所以它包含于每个子对象。
    intro D hDA hDB E
    rw [subobject_le_iff] at hDA hDB ⊢
    rintro _ ⟨d, rfl⟩
    have h2 := hDB ⟨d, rfl⟩
    rw [hB] at h2
    exact absurd (hDA ⟨d, rfl⟩) h2
  · -- `D` 包含 `A` 和它的补，它的像是全体，所以它是 `X` 本身。
    intro D hAD hBD
    apply subobject_eq_top_of_surjective
    intro x
    by_cases hx : x ∈ Set.range A.arrow.hom
    · exact (subobject_le_iff _ _).1 hAD hx
    · exact (subobject_le_iff _ _).1 hBD (by rw [hB]; exact hx)

/-! ### 子对象分类子（命题 32.2 第 2 条） -/

/-- 命题 32.2 第 2 条（子对象分类子）：`⊤ : 1 ⟶ {0,1}`，取值 `1`。 -/
def truthHom : (oneGSet : Action (Type u) G) ⟶ twoGSet :=
  gsetHom (fun _ => ⟨true⟩) (fun _ _ => rfl)

/-- 命题 32.2 第 2 条（子对象分类子）：单态射 `m` 的特征态射，即 `m` 的像的特征函数。 -/
noncomputable def chiHom {U X : Action (Type u) G} (m : U ⟶ X) : X ⟶ twoGSet :=
  charHom X (Set.range m.hom) (smul_mem_range_iff m)

open Classical in
/-- 命题 32.2 第 2 条（子对象分类子）：`chiHom m` 在 `x` 处的值是 `x` 是否在 `m` 的像中。 -/
theorem chiHom_apply {U X : Action (Type u) G} (m : U ⟶ X) (x : X.V) :
    (chiHom m).hom x = ⟨decide (x ∈ Set.range m.hom)⟩ :=
  rfl

/-- 命题 32.2 第 2 条（子对象分类子）：`m` 是 `truthHom` 沿 `chiHom m` 拉回得到的态射。 -/
theorem chiHom_isPullback {U X : Action (Type u) G} (m : U ⟶ X) [Mono m] :
    IsPullback m (isTerminalOne.from U) (chiHom m) truthHom := by
  classical
  have hinj := (gset_mono_iff_injective m).1 inferInstance
  have w : m ≫ chiHom m = isTerminalOne.from U ≫ truthHom := hom_ext' fun u => by
    change (⟨decide (m.hom u ∈ Set.range m.hom)⟩ : ULift Bool) = ⟨true⟩
    simp
  have hmem : ∀ s : PullbackCone (chiHom m) truthHom, ∀ x, s.fst.hom x ∈ Set.range m.hom :=
    fun s x => by
      have h := congrArg (fun f => f.hom x) s.condition
      change (⟨decide (s.fst.hom x ∈ Set.range m.hom)⟩ : ULift Bool) = ⟨true⟩ at h
      simpa using h
  let lift : ∀ s : PullbackCone (chiHom m) truthHom, s.pt ⟶ U := fun s =>
    gsetHom (fun x => (hmem s x).choose) (fun g x => hinj (by
      rw [(hmem s (s.pt.ρ g x)).choose_spec, hom_comm s.fst, hom_comm m, (hmem s x).choose_spec]))
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w lift
    (fun s => hom_ext' fun x => (hmem s x).choose_spec)
    (fun s => isTerminalOne.hom_ext _ _)
    (fun s l hl _ => hom_ext' fun x => hinj ?_))
  change m.hom (l.hom x) = m.hom (hmem s x).choose
  rw [(hmem s x).choose_spec]
  exact congrArg (fun f => f.hom x) hl

/-- 命题 32.2 第 2 条（子对象分类子）：使 `m` 成为 `truthHom` 的拉回的态射只有 `chiHom m`。若 `χ'(x) = 1`，
轨道映射 `g ↦ gx` 经过纤维积提升到 `U`，所以 `x` 在 `m` 的像中。 -/
theorem chiHom_unique {U X : Action (Type u) G} (m : U ⟶ X) [Mono m] (χ' : X ⟶ twoGSet)
    (hχ' : IsPullback m (isTerminalOne.from U) χ' truthHom) : χ' = chiHom m := by
  classical
  refine hom_ext' fun x => ?_
  rw [chiHom_apply]
  by_cases hx : x ∈ Set.range m.hom
  · obtain ⟨u, rfl⟩ := hx
    have h := congrArg (fun f => f.hom u) hχ'.w
    change χ'.hom (m.hom u) = ⟨true⟩ at h
    simpa using h
  · rcases hb : χ'.hom x with ⟨b⟩
    cases b
    · simp [hx]
    · exfalso
      -- `χ'` 在 `x` 的轨道上取值 `1`。
      have hw : orbitMap X x ≫ χ' = toOne (regularGSet G) ≫ truthHom := hom_ext' fun (g : G) => by
        change χ'.hom (X.ρ g x) = ⟨true⟩
        rw [hom_comm, hb]
        rfl
      have hl := hχ'.lift_fst (orbitMap X x) (toOne (regularGSet G)) hw
      have h1 := congrArg (fun f => f.hom (1 : G)) hl
      change m.hom _ = X.ρ 1 x at h1
      rw [ρ_one_apply] at h1
      exact hx ⟨_, h1⟩

/-- 命题 32.2 第 2 条：`G`-集合范畴的子对象分类子 `1 ⟶ {0,1}`，`G` 在 `{0,1}` 上平凡地作用。 -/
noncomputable def gsetClassifier : Subobject.Classifier (Action (Type u) G) :=
  Subobject.Classifier.mkOfTerminalΩ₀ oneGSet isTerminalOne twoGSet truthHom
    (fun m _ => chiHom m) (fun m _ => chiHom_isPullback m) (fun m _ χ' hχ' => chiHom_unique m χ' hχ')

/-! ### 积与指数对象（命题 32.2 第 2 条，定理 32.5） -/

/-- 命题 32.2 第 2 条：积 `Z × A`，`G` 在两个分量上同时作用。 -/
abbrev prodGSet (Z A : Action (Type u) G) : Action (Type u) G :=
  gset (Z.V × A.V) (fun g p => (Z.ρ g p.1, A.ρ g p.2)) (fun p => by simp)
    (fun g h p => by simp [map_mul])

/-- 命题 32.2 第 2 条：积的第一个投影。 -/
def prodFst (Z A : Action (Type u) G) : prodGSet Z A ⟶ Z :=
  gsetHom Prod.fst (fun _ _ => rfl)

/-- 命题 32.2 第 2 条：积的第二个投影。 -/
def prodSnd (Z A : Action (Type u) G) : prodGSet Z A ⟶ A :=
  gsetHom Prod.snd (fun _ _ => rfl)

/-- 命题 32.2 第 2 条：`prodGSet Z A` 和两个投影是 `G`-集合范畴中 `Z` 与 `A` 的积。 -/
def prodFanIsLimit (Z A : Action (Type u) G) : IsLimit (BinaryFan.mk (prodFst Z A) (prodSnd Z A)) :=
  BinaryFan.IsLimit.mk _
    (fun f g => gsetHom (fun w => (f.hom w, g.hom w))
      (fun g' w => Prod.ext (hom_comm f g' w) (hom_comm g g' w)))
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ hf hg => hom_ext' fun w =>
      Prod.ext (congrArg (fun k => k.hom w) hf) (congrArg (fun k => k.hom w) hg))

/-- 命题 32.2 第 2 条：Mathlib 的积 `Z ⨯ A` 与具体的积 `prodGSet Z A` 同构。 -/
noncomputable def prodIso (Z A : Action (Type u) G) : Z ⨯ A ≅ prodGSet Z A :=
  limit.isoLimitCone ⟨_, prodFanIsLimit Z A⟩

/-- 命题 32.2 第 2 条：`prodIso` 与第一个投影相容。 -/
theorem prodIso_hom_fst (Z A : Action (Type u) G) :
    (prodIso Z A).hom ≫ prodFst Z A = prod.fst :=
  limit.isoLimitCone_hom_π _ (Discrete.mk WalkingPair.left)

/-- 命题 32.2 第 2 条：`prodIso` 与第二个投影相容。 -/
theorem prodIso_hom_snd (Z A : Action (Type u) G) :
    (prodIso Z A).hom ≫ prodSnd Z A = prod.snd :=
  limit.isoLimitCone_hom_π _ (Discrete.mk WalkingPair.right)

/-- 命题 32.2 第 2 条：具体的积上的 `k × id`。 -/
def prodMapGSet {Z E : Action (Type u) G} (A : Action (Type u) G) (k : Z ⟶ E) :
    prodGSet Z A ⟶ prodGSet E A :=
  gsetHom (fun p => (k.hom p.1, p.2)) (fun g p => Prod.ext (hom_comm k g p.1) rfl)

/-- 命题 32.2 第 2 条：Mathlib 的 `prod.map k (𝟙 A)` 在 `prodIso` 下就是具体的 `k × id`。 -/
theorem prod_map_prodIso {Z E : Action (Type u) G} (A : Action (Type u) G) (k : Z ⟶ E) :
    prod.map k (𝟙 A) ≫ (prodIso E A).hom = (prodIso Z A).hom ≫ prodMapGSet A k := by
  apply BinaryFan.IsLimit.hom_ext (prodFanIsLimit E A)
  · change (prod.map k (𝟙 A) ≫ (prodIso E A).hom) ≫ prodFst E A =
      ((prodIso Z A).hom ≫ prodMapGSet A k) ≫ prodFst E A
    rw [Category.assoc, prodIso_hom_fst, prod.map_fst, Category.assoc]
    have : prodMapGSet A k ≫ prodFst E A = prodFst Z A ≫ k := rfl
    rw [this, ← Category.assoc, prodIso_hom_fst]
  · change (prod.map k (𝟙 A) ≫ (prodIso E A).hom) ≫ prodSnd E A =
      ((prodIso Z A).hom ≫ prodMapGSet A k) ≫ prodSnd E A
    rw [Category.assoc, prodIso_hom_snd, prod.map_snd, Category.comp_id, Category.assoc]
    have : prodMapGSet A k ≫ prodSnd E A = prodSnd Z A := rfl
    rw [this, prodIso_hom_snd]

/-- 命题 32.2 第 2 条：指数对象 `Y^A` 是从 `A` 到 `Y` 的全体函数，作用是 `(gφ)(a) = gφ(g⁻¹a)`。 -/
abbrev expGSet (A Y : Action (Type u) G) : Action (Type u) G :=
  gset (A.V → Y.V) (fun g φ a => Y.ρ g (φ (A.ρ g⁻¹ a)))
    (fun φ => funext fun a => by simp)
    (fun g h φ => funext fun a => by simp [map_mul, mul_inv_rev])

/-- 命题 32.2 第 2 条：求值 `ev(φ, a) = φ(a)`，作为具体的积上的态射。 -/
def evGSet (A Y : Action (Type u) G) : prodGSet (expGSet A Y) A ⟶ Y :=
  gsetHom (fun p => p.1 p.2) (fun g p => by
    change Y.ρ g (p.1 (A.ρ g⁻¹ (A.ρ g p.2))) = Y.ρ g (p.1 p.2)
    rw [Action.ρ_inv_self_apply])

/-- 命题 32.2 第 2 条：求值 `ev : Y^A ⨯ A ⟶ Y`，`⨯` 是 Mathlib 的积。 -/
noncomputable def evExp (A Y : Action (Type u) G) : expGSet A Y ⨯ A ⟶ Y :=
  (prodIso _ A).hom ≫ evGSet A Y

/-- 命题 32.2 第 2 条与定理 32.5：`Y^A` 与 `ev` 是 `Y` 与 `A` 的指数对象（定义 32.8）。
`f : Z ⨯ A ⟶ Y` 对应的 `f̂` 是 `f̂(z)(a) = f(z, a)`，它保持作用：
`f̂(gz)(a) = f(gz, a) = g f(z, g⁻¹a) = (g f̂(z))(a)`。 -/
theorem isExponential_evExp (A Y : Action (Type u) G) : IsExponential (evExp A Y) := by
  intro Z f
  let f' := (prodIso Z A).inv ≫ f
  have key : ∀ k : Z ⟶ expGSet A Y,
      prod.map k (𝟙 A) ≫ evExp A Y = f ↔ prodMapGSet A k ≫ evGSet A Y = f' := by
    intro k
    rw [evExp, ← Category.assoc, prod_map_prodIso, Category.assoc]
    exact (Iso.eq_inv_comp _).symm
  let fhat : Z ⟶ expGSet A Y := gsetHom (fun z a => f'.hom (z, a)) (fun g z => funext fun a => by
    change f'.hom (Z.ρ g z, a) = Y.ρ g (f'.hom (z, A.ρ g⁻¹ a))
    rw [← hom_comm f']
    change f'.hom (Z.ρ g z, a) = f'.hom (Z.ρ g z, A.ρ g (A.ρ g⁻¹ a))
    rw [Action.ρ_self_inv_apply])
  refine ⟨fhat, (key fhat).2 (hom_ext' fun p => rfl), fun k hk => ?_⟩
  refine hom_ext' fun z => funext fun a => ?_
  exact congrArg (fun h => h.hom (z, a)) ((key k).1 hk)

/-- 定理 32.5：具体的 `q^A : Y^A ⟶ X^A`，`φ ↦ q ∘ φ`。 -/
def expMap (A : Action (Type u) G) {X Y : Action (Type u) G} (q : Y ⟶ X) :
    expGSet A Y ⟶ expGSet A X :=
  gsetHom (fun φ => q.hom ∘ φ) (fun g _ => funext fun _ => hom_comm q g _)

/-- 定理 32.5：`expMap A q` 就是与 `q ∘ ev` 对应的态射 `q^A`。 -/
theorem expMap_comm (A : Action (Type u) G) {X Y : Action (Type u) G} (q : Y ⟶ X) :
    prod.map (expMap A q) (𝟙 A) ≫ evExp A X = evExp A Y ≫ q := by
  rw [evExp, evExp, ← Category.assoc, prod_map_prodIso, Category.assoc, Category.assoc]
  rfl

/-- 命题 32.2 第 2 条：`G`-集合范畴是 topos（有终对象，有纤维积，有指数对象 `expGSet`，
有子对象分类子 `gsetClassifier`），并且是布尔 topos。 -/
theorem gset_isBooleanTopos : IsTopos (Action (Type u) G) ∧ IsBoolean (Action (Type u) G) :=
  ⟨⟨inferInstance, inferInstance, fun Y A => ⟨expGSet A Y, evExp A Y, isExponential_evExp A Y⟩,
    ⟨⟨gsetClassifier⟩⟩⟩, gset_isBoolean⟩

/-- 定理 32.5：设选择公理成立，则 `G`-集合范畴满足内部选择公理。由命题 32.2 第 1 条，`q` 是满射；
由定理 6.3，有函数 `σ` 使 `q ∘ σ = id`，它不必保持作用。`Y^A` 的元素是任意的函数，
`q^A(σ ∘ φ) = φ`，所以 `q^A` 是满射，由命题 32.2 第 1 条是满态射。任意取法的指数对象与
`expGSet` 之间由 `epi_of_isExponential` 过渡。 -/
theorem gset_internalChoice_of_ac (hAC : AxiomOfChoice.{u}) :
    InternalChoice (Action (Type u) G) := by
  intro X Y q hq A EY EX evY evX hY hX qA hqA
  obtain ⟨σ, hσ⟩ := exists_rightInverse_of_ac hAC q.hom ((gset_epi_iff_surjective q).1 hq)
  have hsurj : Function.Surjective (expMap A q).hom :=
    fun φ => ⟨σ ∘ φ, funext fun a => hσ (φ a)⟩
  have := (gset_epi_iff_surjective _).2 hsurj
  exact epi_of_isExponential q hY hX (isExponential_evExp A X) hqA (expMap_comm A q)

/-- 定理 32.5 反方向：设 `G`-集合范畴满足内部选择公理，则选择公理成立。满射 `g : Y → X` 在平凡作用下
是满态射；取 `A = X`，`g^X` 是满态射，因而是满射，`id_X` 的原像 `φ` 满足 `g ∘ φ = id_X`。 -/
theorem ac_of_gset_internalChoice (h : InternalChoice (Action (Type u) G)) :
    AxiomOfChoice.{u} := by
  refine ac_of_exists_rightInverse (fun {X Y} g hg => ?_)
  let gT : (trivialGSet Y : Action (Type u) G) ⟶ trivialGSet X := gsetHom g (fun _ _ => rfl)
  have hepi : Epi gT := (gset_epi_iff_surjective gT).2 hg
  have hA := h gT hepi (trivialGSet X) _ _ (evExp _ _) (evExp _ _) (isExponential_evExp _ _)
    (isExponential_evExp _ _) (expMap _ gT) (expMap_comm _ gT)
  obtain ⟨φ, hφ⟩ := (gset_epi_iff_surjective _).1 hA (id : X → X)
  exact ⟨φ, fun x => congrFun hφ x⟩

end GSet

end AC.Ch32
