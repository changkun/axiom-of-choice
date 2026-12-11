import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Quot
import AC.Ch30

/-!
# 第 31 章 类型论

本章讲的形式系统与 Lean 是同一类：Lean 的逻辑也是一种类型论。本文件把正文中关于
Martin-Löf 类型论和同伦类型论的论证在 Lean 的类型论中重做一遍。

本文件在库 `AC` 中。正文各定理的证明只用 Lean 核心：不用 `Classical.choice`、`Classical.em`、
`by_cases`、`by_contra`、`simp` 这类会带进经典公理的写法；从 Mathlib 只取 `Equiv` 和
`Function.Bijective` 的定义，从第 30 章只取习题 30.8 的 `AC.Ch30.Exercises.em_of_eq_or_ne`。
每个定理和每个给出数据的定义后面用 `#guard_msgs in #print axioms` 固定它的公理报告，所以这里
的报告与库 `ACStrict` 中的一样有意义。`Classical.choice` 只出现在四处：说明假设在 Lean 中
成立的 `representatives_of_classical`（经 Mathlib 的 `Quotient.out`）、由它得到的
`extensionalChoice_of_classical` 和 `squashChoiceOfChoice`，以及习题的解答。

Lean 与正文的系统有三点不同，影响这里的写法。
* `Prop` 中同一个命题的任意两个证明按定义相等，所以每个命题都是纯命题，每个类型都是
  h-集合（定义 31.3，见 `isMereProp_of_prop` 和 `isHSet`）。等价关系 `Setoid` 和类型族 `Q`
  取值在 `Prop` 中，正文中它们是类型族；取值为类型的写法是 `TypeSetoid`。
* `∃` 和 `Nonempty` 在 `Prop` 中，只能消去到 `Prop` 中，起截断后的存在的作用；带见证的存在
  是 `PSigma`、`Sigma` 或 `Subtype`。最接近定义 31.4 的是核心的商 `Squash`
  （见 `squash_isTruncation`），它能消去到任何至多有一个元素的类型。
* Lean 有命题外延性 `propext` 和商的公理 `Quot.sound` 两条公理，函数外延性由后者推出；
  选择公理 `Classical.choice` 是第三条。

* 定理 31.1：`ac` 和 `typeTheoreticChoice`，不依赖任何公理。
* 定理 31.2：`prodToSigma_bijective` 和等价 `prodSigmaEquiv`，不依赖任何公理。
* 定义 31.2、定理 31.3、定理 31.4、推论 31.1：以 `Setoid` 写出，不依赖任何公理；
  保留见证、对每个类型的写法 `sumNotOfRepresentative` 和 `sumNotOfExtensionalChoiceData`，
  同样不依赖任何公理；两个原理在 Lean 中成立（`representatives_of_classical`、
  `extensionalChoice_of_classical`）。
* 定义 31.3 至 31.5、定理 31.5：截断后的选择公理推出排中律，用 `propext` 和 `Quot.sound`；
  截断写成 `Squash` 时得到判定的数据 `decidableOfSquashChoice`，报告相同；沿习题 30.8 的
  路线，`em_of_truncatedChoice_viaEq` 只用 `propext`。
* `Exercises`：习题 31.8 的解答。
-/

namespace AC.Ch31

universe u v w

/-! ## 定理 31.1 类型论选择公理 -/

/-- 定理 31.1：类型论选择公理的项 `ac`。依赖和写成 `PSigma`，即 `(y : B x) ×' R x y`，
它保留见证；函数是第一投影，它满足的条件是第二投影。 -/
def ac {A : Sort u} {B : A → Sort v} {R : (x : A) → B x → Sort w} :
    ((x : A) → (y : B x) ×' R x y) → (f : (x : A) → B x) ×' ((x : A) → R x (f x)) :=
  fun g => ⟨fun x => (g x).1, fun x => (g x).2⟩

/-- info: 'AC.Ch31.ac' does not depend on any axioms -/
#guard_msgs in #print axioms ac

/-- 定理 31.1：类型论选择公理的类型有项 `F`，并且 `F g` 的函数在 `x` 处的值是 `(g x).1`，
即由第一投影得到。`theorem` 的结论必须是命题，所以写成存在命题；证明取 `F` 为 `ac`。 -/
theorem typeTheoreticChoice {A : Sort u} {B : A → Sort v} {R : (x : A) → B x → Sort w} :
    ∃ F : ((x : A) → (y : B x) ×' R x y) → (f : (x : A) → B x) ×' ((x : A) → R x (f x)),
      ∀ g x, (F g).1 x = (g x).1 :=
  ⟨ac, fun _ _ => rfl⟩

/-- info: 'AC.Ch31.typeTheoreticChoice' does not depend on any axioms -/
#guard_msgs in #print axioms typeTheoreticChoice

/-! ## 定理 31.2 乘积与不交并交换次序 -/

/-- 定理 31.2 的映射 Φ：`D i` 写成 `(j : J) × M i j`，`E` 写成
`(f : I → J) × ((i : I) → M i (f i))`，`g` 拆成 `g₁ = fun i => (g i).1` 和 `g₂ = fun i => (g i).2`。 -/
def prodToSigma {I : Type u} {J : Type v} (M : I → J → Type w)
    (g : (i : I) → (j : J) × M i j) : (f : I → J) × ((i : I) → M i (f i)) :=
  ⟨fun i => (g i).1, fun i => (g i).2⟩

/-- 定理 31.2 证明中的映射 Ψ：`(f, h)` 送到函数 `i ↦ (f i, h i)`。 -/
def sigmaToProd {I : Type u} {J : Type v} (M : I → J → Type w)
    (p : (f : I → J) × ((i : I) → M i (f i))) : (i : I) → (j : J) × M i j :=
  fun i => ⟨p.1 i, p.2 i⟩

/-- 定理 31.2：Ψ(Φ(g)) = g，Φ(Ψ(f, h)) = (f, h)。两个等式按定义成立，不用函数外延性：除了
31.1 节的计算规则，Lean 还把函数 `g` 与 `fun i => g i` 看作同一个，把依赖和的项 `c` 与
`⟨c.1, c.2⟩` 看作同一个。 -/
theorem sigmaToProd_prodToSigma {I : Type u} {J : Type v} (M : I → J → Type w) :
    (∀ g, sigmaToProd M (prodToSigma M g) = g) ∧ ∀ p, prodToSigma M (sigmaToProd M p) = p :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- info: 'AC.Ch31.sigmaToProd_prodToSigma' does not depend on any axioms -/
#guard_msgs in #print axioms sigmaToProd_prodToSigma

/-- 定理 31.2：Φ 是从 `(i : I) → (j : J) × M i j` 到 `(f : I → J) × ((i : I) → M i (f i))` 的双射。 -/
theorem prodToSigma_bijective {I : Type u} {J : Type v} (M : I → J → Type w) :
    Function.Bijective (prodToSigma M) :=
  ⟨fun g g' h =>
    ((sigmaToProd_prodToSigma M).1 g).symm.trans
      ((congrArg (sigmaToProd M) h).trans ((sigmaToProd_prodToSigma M).1 g')),
   fun p => ⟨sigmaToProd M p, (sigmaToProd_prodToSigma M).2 p⟩⟩

/-- info: 'AC.Ch31.prodToSigma_bijective' does not depend on any axioms -/
#guard_msgs in #print axioms prodToSigma_bijective

/-- 定理 31.2：Φ 和 Ψ 合成类型的等价。 -/
def prodSigmaEquiv {I : Type u} {J : Type v} (M : I → J → Type w) :
    ((i : I) → (j : J) × M i j) ≃ ((f : I → J) × ((i : I) → M i (f i))) where
  toFun := prodToSigma M
  invFun := sigmaToProd M
  left_inv := (sigmaToProd_prodToSigma M).1
  right_inv := (sigmaToProd_prodToSigma M).2

/-- info: 'AC.Ch31.prodSigmaEquiv' does not depend on any axioms -/
#guard_msgs in #print axioms prodSigmaEquiv

/-! ## 定义 31.2、定理 31.3、定理 31.4、推论 31.1 外延选择公理 -/

/-- 定义 31.2 第 1 条：函数 `f : I → S` 是外延的，即 `i ∼ j` 推出 `f i ∼ f j`。
两个等价关系是 Lean 的 `Setoid`，`sI.r i j` 读作 `i ∼ j`。 -/
def IsExtensional {I : Type u} {S : Type v} (sI : Setoid I) (sS : Setoid S) (f : I → S) : Prop :=
  ∀ i j, sI.r i j → sS.r (f i) (f j)

/-- 定义 31.2 第 2 条：族 `Q` 是外延的，即它对两个变元都尊重等价关系。 -/
def IsExtensionalFamily {I : Type u} {S : Type v} (sI : Setoid I) (sS : Setoid S)
    (Q : I → S → Prop) : Prop :=
  (∀ i j x, sI.r i j → Q i x → Q j x) ∧ ∀ i x y, sS.r x y → Q i x → Q i y

/-- 定义 31.2 第 3 条：外延选择公理。对每组 `I`、`S`、外延的 `Q`，从
`(i : I) → {x : S // Q i x}` 到外延函数的类型有一个函数；"有项"写成 `Nonempty`。 -/
def ExtensionalChoice : Prop :=
  ∀ (I S : Type u) (sI : Setoid I) (sS : Setoid S) (Q : I → S → Prop),
    IsExtensionalFamily sI sS Q →
      Nonempty (((i : I) → {x : S // Q i x}) →
        {f : I → S // IsExtensional sI sS f ∧ ∀ i, Q i (f i)})

/-- 定理 31.3：`r` 是等价关系 `s` 的代表元函数：`r i ∼ i`，并且 `i ∼ j` 推出 `r i = r j`。 -/
def IsRepresentativeFunction {I : Type u} (s : Setoid I) (r : I → I) : Prop :=
  (∀ i, s.r (r i) i) ∧ ∀ i j, s.r i j → r i = r j

/-- 定理 31.3：代表元原理，每个类型上的每个等价关系都有代表元函数。 -/
def Representatives : Prop :=
  ∀ (I : Type u) (s : Setoid I), ∃ r : I → I, IsRepresentativeFunction s r

/-- 定理 31.3 的证明中以相等为等价关系的 `Setoid`。 -/
def eqSetoid (I : Type u) : Setoid I :=
  ⟨Eq, ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩⟩

/-- 定理 31.3 前一半：外延选择公理推出代表元原理。取 `S = I`，以相等为等价关系，
`Q i x` 为 `x ∼ i`，前提的项是 `i ↦ (i, 自反性)`。 -/
theorem representatives_of_extensionalChoice :
    ExtensionalChoice.{u} → Representatives.{u} := by
  intro hE I s
  have hQ : IsExtensionalFamily s (eqSetoid I) (fun i x => s.r x i) :=
    ⟨fun _ _ _ hij hxi => s.iseqv.trans hxi hij,
     fun _ _ _ hxy hxi => (hxy : _ = _) ▸ hxi⟩
  obtain ⟨F⟩ := hE I I s (eqSetoid I) (fun i x => s.r x i) hQ
  obtain ⟨r, hext, hr⟩ := F (fun i => ⟨i, s.iseqv.refl i⟩)
  exact ⟨r, hr, hext⟩

/-- info: 'AC.Ch31.representatives_of_extensionalChoice' does not depend on any axioms -/
#guard_msgs in #print axioms representatives_of_extensionalChoice

/-- 定理 31.3 后一半：代表元原理推出外延选择公理。`f` 是定理 31.1 的第一投影
`i ↦ (h i).1`，外延的函数是 `f' = f ∘ r`。 -/
theorem extensionalChoice_of_representatives :
    Representatives.{u} → ExtensionalChoice.{u} := by
  intro hR I S sI sS Q hQ
  obtain ⟨r, hr, hrext⟩ := hR I sI
  refine ⟨fun h => ⟨fun i => (h (r i)).1, fun i j hij => ?_, fun i => ?_⟩⟩
  · -- `i ∼ j` 给出 `r i = r j`，替换后由 `∼` 的自反性得 `f' i ∼ f' j`。
    show sS.r (h (r i)).1 (h (r j)).1
    rw [hrext i j hij]
    exact sS.iseqv.refl _
  · -- `Q (r i) (f (r i))` 和 `r i ∼ i`，由 `Q` 对第一个变元外延得 `Q i (f' i)`。
    exact hQ.1 (r i) i _ (hr i) (h (r i)).2

/-- info: 'AC.Ch31.extensionalChoice_of_representatives' does not depend on any axioms -/
#guard_msgs in #print axioms extensionalChoice_of_representatives

/-- 定理 31.3 的代表元原理在 Lean 中成立：代表元函数取 Mathlib 的 `Quotient.out`，它由
`Classical.choice` 从每个等价类中取出一个元素；`i ∼ j` 时两个等价类由 `Quot.sound` 相等。 -/
theorem representatives_of_classical : Representatives.{u} := fun _ s =>
  ⟨fun i => (Quotient.mk s i).out, fun i => Quotient.mk_out i,
   fun _ _ h => congrArg Quotient.out (Quotient.sound h)⟩

/-- info: 'AC.Ch31.representatives_of_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms representatives_of_classical

/-- 定义 31.2 的外延选择公理在 Lean 中成立：由 `representatives_of_classical` 和定理 31.3 后一半。 -/
theorem extensionalChoice_of_classical : ExtensionalChoice.{u} :=
  extensionalChoice_of_representatives representatives_of_classical

/-- info: 'AC.Ch31.extensionalChoice_of_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms extensionalChoice_of_classical

/-- 定理 31.4 的等价关系：在 `Bool` 上 `x ∼ y` 为 `x = y ∨ p`，`false` 和 `true` 是正文的
0₂ 和 1₂。三个字段是正文证明第一段中的自反、对称、传递。 -/
def twoSetoid (p : Prop) : Setoid Bool where
  r x y := x = y ∨ p
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun e => Or.inl e.symm) Or.inr
      trans := fun h₁ h₂ =>
        h₁.elim (fun e₁ => h₂.elim (fun e₂ => Or.inl (e₁.trans e₂)) Or.inr) Or.inr }

/-- 定理 31.4，保留见证的写法：代表元函数 `r` 给出判定 `p` 的数据 `Decidable p`，它对应正文
`P + ¬P` 的项。`Bool` 的相等由 `decEq` 判定。 -/
def decidableOfRepresentative (p : Prop) (r : Bool → Bool)
    (hr : IsRepresentativeFunction (twoSetoid p) r) : Decidable p :=
  match decEq (r false) (r true) with
  | isTrue h =>
    -- 情形一：由对称、相等和传递得 `false ∼ true`，左边不可能，所以 `p`。
    have h01 : (twoSetoid p).r false true :=
      (twoSetoid p).iseqv.trans ((twoSetoid p).iseqv.symm (hr.1 false))
        ((twoSetoid p).iseqv.trans (Or.inl h) (hr.1 true))
    isTrue (h01.elim (fun e => Bool.noConfusion e) id)
  | isFalse h =>
    -- 情形二：由 `p` 得 `false ∼ true`，于是 `r false = r true`，矛盾。
    isFalse (fun hp => h (hr.2 false true (Or.inr hp)))

/-- info: 'AC.Ch31.decidableOfRepresentative' does not depend on any axioms -/
#guard_msgs in #print axioms decidableOfRepresentative

/-- 定理 31.4：设 `p` 是命题，`Bool` 上的等价关系 `x = y ∨ p` 有代表元函数 `r`，则 `p ∨ ¬p`。 -/
theorem em_of_representative (p : Prop) (r : Bool → Bool)
    (hr : IsRepresentativeFunction (twoSetoid p) r) : p ∨ ¬p :=
  match decidableOfRepresentative p r hr with
  | isTrue h => Or.inl h
  | isFalse h => Or.inr h

/-- info: 'AC.Ch31.em_of_representative' does not depend on any axioms -/
#guard_msgs in #print axioms em_of_representative

/-- 定理 31.4，保留见证、对每个类型的写法：`P` 是任意类型，`i ∼ j` 是正文的类型
`(i = j) + P`（写成 `PSum`），`r` 是代表元函数，结论是 `P + ¬P` 的项 `PSum P (P → False)`。 -/
def sumNotOfRepresentative (P : Sort v) (r : Bool → Bool)
    (hr : (i : Bool) → PSum (r i = i) P) (hext : (i j : Bool) → PSum (i = j) P → r i = r j) :
    PSum P (P → False) :=
  match decEq (r false) (r true) with
  | isTrue h =>
    -- 情形一：`0 ∼ r 0`、`r 0 ∼ r 1`、`r 1 ∼ 1`，由传递性 `0 ∼ 1`；`0 = 1` 不可能，所以得 `P`。
    match hr false, hr true with
    | PSum.inr u, _ => PSum.inl u
    | _, PSum.inr u => PSum.inl u
    | PSum.inl e₀, PSum.inl e₁ => Bool.noConfusion (e₀.symm.trans (h.trans e₁))
  | isFalse h =>
    -- 情形二：由 `u : P` 得 `0 ∼ 1`，于是 `r 0 = r 1`，矛盾。
    PSum.inr (fun u => h (hext false true (PSum.inr u)))

/-- info: 'AC.Ch31.sumNotOfRepresentative' does not depend on any axioms -/
#guard_msgs in #print axioms sumNotOfRepresentative

/-- 推论 31.1 保留见证的写法所用的等价关系：`rel i j` 是类型，即正文的 `i ∼ j`；
三个字段是自反、对称、传递的证明，都是项。 -/
structure TypeSetoid (I : Type u) where
  /-- 关系 `i ∼ j`，取值为类型。 -/
  rel : I → I → Type v
  /-- 自反。 -/
  refl : (i : I) → rel i i
  /-- 对称。 -/
  symm : {i j : I} → rel i j → rel j i
  /-- 传递。 -/
  trans : {i j k : I} → rel i j → rel j k → rel i k

set_option linter.checkUnivs false in
/-- 推论 31.1 保留见证的写法：定义 31.2 的外延选择公理，等价关系和族 `Q` 取值为类型，
外延函数带着 `Ext(f)` 的项；公理是这个类型的一个项，作为数据给出。 -/
def ExtensionalChoiceData :=
  (I S : Type u) → (sI : TypeSetoid.{u, v} I) → (sS : TypeSetoid.{u, v} S) →
    (Q : I → S → Type v) →
    ((i j : I) → (x : S) → sI.rel i j → Q i x → Q j x) →
    ((i : I) → (x y : S) → sS.rel x y → Q i x → Q i y) →
    ((i : I) → (x : S) × Q i x) →
      (f : I → S) × ((i j : I) → sI.rel i j → sS.rel (f i) (f j)) × ((i : I) → Q i (f i))

set_option linter.checkUnivs false in
/-- 推论 31.1 保留见证的写法：定理 31.3 的代表元原理，等价关系取值为类型，作为数据给出。 -/
def RepresentativesData :=
  (I : Type u) → (s : TypeSetoid.{u, v} I) →
    (r : I → I) ×' (((i : I) → s.rel (r i) i) ×' ((i j : I) → s.rel i j → r i = r j))

/-- 定理 31.3 前一半，保留见证的写法：与 `representatives_of_extensionalChoice` 相同的论证，
`S = I` 上的等价关系是相等。 -/
def representativesData_of_extensionalChoiceData (ac : ExtensionalChoiceData.{u, v}) :
    RepresentativesData.{u, v} := fun I s =>
  let eqS : TypeSetoid.{u, v} I :=
    ⟨fun x y => ULift.{v} (PLift (x = y)), fun _ => ⟨⟨rfl⟩⟩,
     fun h => ⟨⟨h.down.down.symm⟩⟩, fun h₁ h₂ => ⟨⟨h₁.down.down.trans h₂.down.down⟩⟩⟩
  let res := ac I I s eqS (fun i x => s.rel x i)
    (fun _ _ _ hij hxi => s.trans hxi hij)
    (fun _ _ _ hxy hxi => hxy.down.down ▸ hxi)
    (fun i => ⟨i, s.refl i⟩)
  ⟨res.1, res.2.2, fun i j h => (res.2.1 i j h).down.down⟩

/-- info: 'AC.Ch31.representativesData_of_extensionalChoiceData' does not depend on any axioms -/
#guard_msgs in #print axioms representativesData_of_extensionalChoiceData

/-- 推论 31.1，保留见证、对每个类型的写法：外延选择公理作为数据给出时，对 `Type v` 中的每个
类型 `P` 造出 `P + ¬P` 的项。等价关系是 `ULift Bool` 上的 `(x = y) + P`，字段 `symm`、`trans`
是定理 31.4 证明第一段的对称和传递。 -/
def sumNotOfExtensionalChoiceData (ac : ExtensionalChoiceData.{u, v}) (P : Type v) :
    PSum P (P → False) :=
  let s : TypeSetoid.{u, v} (ULift.{u} Bool) :=
    { rel := fun x y => PSum (x.down = y.down) P
      refl := fun _ => PSum.inl rfl
      symm := fun h => match h with
        | PSum.inl e => PSum.inl e.symm
        | PSum.inr u => PSum.inr u
      trans := fun h₁ h₂ => match h₁, h₂ with
        | PSum.inl e₁, PSum.inl e₂ => PSum.inl (e₁.trans e₂)
        | PSum.inr u, _ => PSum.inr u
        | _, PSum.inr u => PSum.inr u }
  let rep := representativesData_of_extensionalChoiceData ac (ULift.{u} Bool) s
  sumNotOfRepresentative P (fun b => (rep.1 ⟨b⟩).down) (fun b => rep.2.1 ⟨b⟩)
    (fun a b h => congrArg ULift.down (rep.2.2 ⟨a⟩ ⟨b⟩ h))

/-- info: 'AC.Ch31.sumNotOfExtensionalChoiceData' does not depend on any axioms -/
#guard_msgs in #print axioms sumNotOfExtensionalChoiceData

/-- 推论 31.1：外延选择公理推出排中律。由定理 31.3 前一半得到代表元原理，用于
`ULift Bool`（`Bool` 在第 `u` 层的副本）上的等价关系 `x = y ∨ p`，再用定理 31.4。 -/
theorem em_of_extensionalChoice : ExtensionalChoice.{u} → ∀ p : Prop, p ∨ ¬p := by
  intro hE p
  let s : Setoid (ULift.{u} Bool) :=
    ⟨fun x y => (twoSetoid p).r x.down y.down,
     ⟨fun x => (twoSetoid p).iseqv.refl x.down, fun h => (twoSetoid p).iseqv.symm h,
      fun h₁ h₂ => (twoSetoid p).iseqv.trans h₁ h₂⟩⟩
  obtain ⟨r, hr, hext⟩ := representatives_of_extensionalChoice hE (ULift.{u} Bool) s
  exact em_of_representative p (fun b => (r ⟨b⟩).down)
    ⟨fun b => hr ⟨b⟩, fun a b h => congrArg ULift.down (hext ⟨a⟩ ⟨b⟩ h)⟩

/-- info: 'AC.Ch31.em_of_extensionalChoice' does not depend on any axioms -/
#guard_msgs in #print axioms em_of_extensionalChoice

/-! ## 定义 31.3 至 31.5、定理 31.5 同伦类型论 -/

/-- 定义 31.3：类型 `P` 是纯命题，即它的任意两个项相等。 -/
def IsMereProp (P : Sort u) : Prop := ∀ x y : P, x = y

/-- 定义 31.3：类型 `A` 是 h-集合，即对任意 `x y : A`，`x = y` 是纯命题。 -/
def IsHSet (A : Sort u) : Prop := ∀ x y : A, IsMereProp (x = y)

/-- 定义 31.3：在 Lean 中每个命题都是纯命题，同一个命题的两个证明按定义相等。 -/
theorem isMereProp_of_prop (p : Prop) : IsMereProp p := fun _ _ => rfl

/-- info: 'AC.Ch31.isMereProp_of_prop' does not depend on any axioms -/
#guard_msgs in #print axioms isMereProp_of_prop

/-- 定义 31.3：在 Lean 中每个类型都是 h-集合，因为 `x = y` 是命题。 -/
theorem isHSet (A : Sort u) : IsHSet A := fun _ _ _ _ => rfl

/-- info: 'AC.Ch31.isHSet' does not depend on any axioms -/
#guard_msgs in #print axioms isHSet

/-- 定义 31.3 之后的例子：`Bool`（正文的 `2`）不是纯命题。 -/
theorem not_isMereProp_bool : ¬IsMereProp Bool := fun h => Bool.noConfusion (h false true)

/-- info: 'AC.Ch31.not_isMereProp_bool' does not depend on any axioms -/
#guard_msgs in #print axioms not_isMereProp_bool

/-- 定义 31.4：Lean 核心的 `Squash α` 是 `α` 按处处成立的关系作的商，它满足命题截断的规则：
`Squash.mk a` 是它的项；任意两个项相等；对纯命题 `β` 和 `f : α → β`，有函数
`Squash α → β` 把 `Squash.mk a` 送到 `f a`。 -/
theorem squash_isTruncation (α : Sort u) :
    IsMereProp (Squash α) ∧
      ∀ (β : Sort v), IsMereProp β →
        ∀ f : α → β, ∃ F : Squash α → β, ∀ a, F (Squash.mk a) = f a :=
  ⟨fun x y => Subsingleton.elim x y,
   fun β hβ f => ⟨fun s => @Squash.lift α β ⟨hβ⟩ s f, fun _ => rfl⟩⟩

/-- info: 'AC.Ch31.squash_isTruncation' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms squash_isTruncation

/-- 定义 31.5：同伦类型论中的选择公理，用 Lean 写出。`X`、`A x` 是类型，在 Lean 中都是
h-集合（`isHSet`）；`P x a` 是命题，都是纯命题（`isMereProp_of_prop`）；截断后的存在是 `∃`。
它与 Lean 的 `Classical.axiomOfChoice` 形状相同。 -/
def TruncatedChoice : Prop :=
  ∀ (X : Type u) (A : X → Type v) (P : (x : X) → A x → Prop),
    (∀ x, ∃ a, P x a) → ∃ g : (x : X) → A x, ∀ x, P x (g x)

/-- 定理 31.5 证明中的类型 `T_P`：`Bool` 的两个元素在 `p` 成立时粘在一起，即按关系
"`p` 成立"作的商。`ULift` 把 `Bool` 放到第 `u` 层。 -/
def TP (p : Prop) : Type u := Quot (fun _ _ : ULift.{u} Bool => p)

/-- 定理 31.5 证明中的函数 `e : 2 → T_P`，`false` 送到 `n`，`true` 送到 `s`。 -/
def tpPoint (p : Prop) (b : Bool) : TP.{u} p := Quot.mk _ ⟨b⟩

/-- info: 'AC.Ch31.prodToSigma' does not depend on any axioms -/
#guard_msgs in #print axioms prodToSigma

/-- info: 'AC.Ch31.sigmaToProd' does not depend on any axioms -/
#guard_msgs in #print axioms sigmaToProd

/-- info: 'AC.Ch31.eqSetoid' does not depend on any axioms -/
#guard_msgs in #print axioms eqSetoid

/-- info: 'AC.Ch31.twoSetoid' does not depend on any axioms -/
#guard_msgs in #print axioms twoSetoid

/-- info: 'AC.Ch31.TP' does not depend on any axioms -/
#guard_msgs in #print axioms TP

/-- info: 'AC.Ch31.tpPoint' does not depend on any axioms -/
#guard_msgs in #print axioms tpPoint

/-- 定理 31.5 的证明：`n = s` 当且仅当 `p`。由 `p` 得 `n = s` 用商的公理 `Quot.sound`；
反过来把 `T_P` 上的谓词"是 `n` 或 `p` 成立"沿商定义出来，这一步用 `propext`。 -/
theorem tpPoint_eq_iff (p : Prop) : tpPoint.{u} p false = tpPoint p true ↔ p := by
  refine ⟨fun h => ?_, fun hp => Quot.sound hp⟩
  let c : TP.{u} p → Prop := Quot.lift (fun x => x.down = false ∨ p)
    (fun _ _ hp => propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩)
  have h0 : c (tpPoint p false) := Or.inl rfl
  have h1 : c (tpPoint p true) := h ▸ h0
  exact h1.elim (fun e => Bool.noConfusion e) id

/-- info: 'AC.Ch31.tpPoint_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tpPoint_eq_iff

/-- 定理 31.5：截断后的选择公理推出排中律。`e = tpPoint p` 是满射，选择公理给出右逆 `k`；
目标是命题，所以可以取出 `k`；判定 `k n` 与 `k s` 的值是否相等。 -/
theorem em_of_truncatedChoice : TruncatedChoice.{u, v} → ∀ p : Prop, p ∨ ¬p := by
  intro hAC p
  -- `e` 是满射：`T_P` 的每个项都是某个 `e b`，这里的"是"是截断后的存在 `∃`。
  have hsurj : ∀ t : TP.{u} p, ∃ a : ULift.{v} Bool, tpPoint p a.down = t := by
    intro t
    induction t using Quot.ind with
    | mk x => exact ⟨⟨x.down⟩, rfl⟩
  obtain ⟨k, hk⟩ :=
    hAC (TP.{u} p) (fun _ => ULift.{v} Bool) (fun t a => tpPoint p a.down = t) hsurj
  exact match decEq (k (tpPoint p false)).down (k (tpPoint p true)).down with
  | isTrue h =>
    -- `k n = k s`，由 `e (k t) = t` 得 `n = s`，即 `p`。
    Or.inl ((tpPoint_eq_iff p).1
      ((hk _).symm.trans ((congrArg (tpPoint p) h).trans (hk _))))
  | isFalse h =>
    -- `k n ≠ k s`：若 `p`，则 `n = s`，于是 `k n = k s`，矛盾。
    Or.inr (fun hp => h (congrArg (fun t => (k t).down) ((tpPoint_eq_iff p).2 hp)))

/-- info: 'AC.Ch31.em_of_truncatedChoice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms em_of_truncatedChoice

set_option linter.checkUnivs false in
/-- 定理 31.5 保留见证的写法：截断写成 `Squash`，定义 31.5 的选择公理是这个类型的一个项，
作为数据给出。 -/
def SquashChoice :=
  (X : Type u) → (A : X → Type v) → (P : (x : X) → A x → Prop) →
    ((x : X) → Squash {a : A x // P x a}) → Squash {g : (x : X) → A x // ∀ x, P x (g x)}

/-- 定理 31.5，保留见证的写法：与 `em_of_truncatedChoice` 相同的论证，右逆 `k` 由
`Squash.lift` 取出，它能消去到至多有一个元素的类型 `Decidable p`，所以得到判定 `p` 的数据，
即 `P + ¬P` 的项。 -/
def decidableOfSquashChoice (ac : SquashChoice.{u, v}) (p : Prop) : Decidable p :=
  -- `e` 是满射，"有原像"写成 `Squash`。
  let hsurj : (t : TP.{u} p) → Squash {a : ULift.{v} Bool // tpPoint p a.down = t} := fun t =>
    Quot.recOnSubsingleton (motive := fun t => Squash {a : ULift.{v} Bool // tpPoint p a.down = t})
      t (fun x => Squash.mk ⟨⟨x.down⟩, rfl⟩)
  Squash.lift (ac (TP.{u} p) (fun _ => ULift.{v} Bool) (fun t a => tpPoint p a.down = t) hsurj)
    fun kh =>
      match decEq (kh.1 (tpPoint p false)).down (kh.1 (tpPoint p true)).down with
      | isTrue h => isTrue ((tpPoint_eq_iff p).1
          ((kh.2 _).symm.trans ((congrArg (tpPoint p) h).trans (kh.2 _))))
      | isFalse h => isFalse (fun hp =>
          h (congrArg (fun t => (kh.1 t).down) ((tpPoint_eq_iff p).2 hp)))

/-- info: 'AC.Ch31.decidableOfSquashChoice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decidableOfSquashChoice

/-- 定理 31.5 保留见证的写法中的假设在 Lean 中成立：由 `Classical.choice` 从每个截断中取出元素。 -/
noncomputable def squashChoiceOfChoice : SquashChoice.{u, v} := fun _ _ _ h =>
  Squash.mk ⟨fun x => (Classical.choice ((h x).lift fun a => ⟨a⟩)).1,
    fun x => (Classical.choice ((h x).lift fun a => ⟨a⟩)).2⟩

/-- info: 'AC.Ch31.squashChoiceOfChoice' depends on axioms: [Classical.choice] -/
#guard_msgs in #print axioms squashChoiceOfChoice

/-- 定理 31.5 的另一个证明的第一步，沿习题 30.8（习题 30.4）的路线：截断后的选择公理推出
每个类型中两个元素的相等可以判定。指标是子类型 `{a, b}`，函数在 `a` 处取 `false`、在 `b`
处取 `true`。 -/
theorem eq_or_ne_of_truncatedChoice (hAC : TruncatedChoice.{u, v}) {α : Type u} (a b : α) :
    a = b ∨ a ≠ b := by
  let X := {x : α // x = a ∨ x = b}
  obtain ⟨g, hg⟩ := hAC X (fun _ => ULift.{v} Bool)
    (fun x i => (x.1 = a ∧ i.down = false) ∨ (x.1 = b ∧ i.down = true))
    (fun x => x.2.elim (fun h => ⟨⟨false⟩, Or.inl ⟨h, rfl⟩⟩) (fun h => ⟨⟨true⟩, Or.inr ⟨h, rfl⟩⟩))
  let xa : X := ⟨a, Or.inl rfl⟩
  let xb : X := ⟨b, Or.inr rfl⟩
  rcases hg xa with ⟨_, ha⟩ | ⟨hab, _⟩
  · rcases hg xb with ⟨hba, _⟩ | ⟨_, hb⟩
    · exact Or.inl hba.symm
    · -- `g a` 是 `false`，`g b` 是 `true`；若 `a = b`，则 `false = true`。
      refine Or.inr fun hab => ?_
      have hx : xa = xb := Subtype.ext hab
      exact Bool.noConfusion (ha.symm.trans ((congrArg (fun x => (g x).down) hx).trans hb))
  · exact Or.inl hab

/-- info: 'AC.Ch31.eq_or_ne_of_truncatedChoice' does not depend on any axioms -/
#guard_msgs in #print axioms eq_or_ne_of_truncatedChoice

/-- 定理 31.5 的另一个证明：再用习题 30.8 的 `AC.Ch30.Exercises.em_of_eq_or_ne`，命题之间的
相等可以判定推出排中律，那一步用 `propext`。 -/
theorem em_of_truncatedChoice_viaEq : TruncatedChoice.{u, v} → ∀ p : Prop, p ∨ ¬p :=
  fun hAC => AC.Ch30.Exercises.em_of_eq_or_ne fun a b =>
    (eq_or_ne_of_truncatedChoice hAC (ULift.up a : ULift.{u} Prop) (ULift.up b)).elim
      (fun h => Or.inl (congrArg ULift.down h)) (fun h => Or.inr fun hab => h (congrArg ULift.up hab))

/-- info: 'AC.Ch31.em_of_truncatedChoice_viaEq' depends on axioms: [propext] -/
#guard_msgs in #print axioms em_of_truncatedChoice_viaEq

namespace Exercises

/-- 习题 31.8：由 Lean 的选择公理证明定义 31.5 的选择公理。`Classical.indefiniteDescription`
把每个 `∃` 换成带见证的 `Subtype`，这是用到 `Classical.choice` 的唯一一步；函数由定理 31.1
的 `ac` 取第一投影得到。 -/
theorem truncatedChoice_of_choice : TruncatedChoice.{u, v} := fun _ _ P h =>
  let g : (x : _) → (a : _) ×' P x a := fun x =>
    ⟨(Classical.indefiniteDescription _ (h x)).1, (Classical.indefiniteDescription _ (h x)).2⟩
  ⟨(ac g).1, (ac g).2⟩

/-- info: 'AC.Ch31.Exercises.truncatedChoice_of_choice' depends on axioms: [Classical.choice] -/
#guard_msgs in #print axioms truncatedChoice_of_choice

/-- 习题 31.8：由此得到排中律，报告与 `Classical.em` 的相同。 -/
theorem em_of_choice : ∀ p : Prop, p ∨ ¬p :=
  em_of_truncatedChoice.{0, 0} truncatedChoice_of_choice.{0, 0}

/-- info: 'AC.Ch31.Exercises.em_of_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms em_of_choice

end Exercises

end AC.Ch31
