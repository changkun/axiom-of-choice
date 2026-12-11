import Mathlib.Basic.Logic.Basic
import ACStrict.Basic

/-!
# 第 30 章 构造性数学

本文件只从 Mathlib 导入最基本的逻辑文件，用于对照 `doubleNegationElim_of_mathlib`；
其余证明只用 Lean 核心。Lean 的排中律 `Classical.em` 不是推理规则，而是由
`Classical.choice`、`propext` 和 `Quot.sound` 推出的定理。除了这个对照，这里的证明都不用
`Classical.choice`，也就不用排中律，是直觉主义逻辑中的证明；每个定理后面的
`#guard_msgs` 把公理报告固定下来。Diaconescu 定理的严格检查在 `ACStrict.diaconescu` 中。

* 命题 30.1：反证法、排中律和双重否定消去写成对全部命题 `p : Prop` 的模式，
  证明按书中的论证，并写出每一步用的是哪个命题的实例。第 1 条引用 Lean 核心的
  `not_not_em`，它的证明与书中相同。Mathlib 的双重否定消去 `of_not_not` 经过
  `Classical.choice`，作为对照。
* 引理 30.1 和定理 30.1：集合论写成一个类型 `V` 和其上的二元谓词 `mem`，`mem x a` 读作
  `x ∈ a`。外延公理、配对公理和分离模式的实例是定理的假设。集合 `{a, b}`、有序对和函数
  写成"有集合 `c`，它的元素恰好是……"这样的谓词，与第 0.3 节的 Lean 形式化相同。
* `Exercises`：习题 30.8 的解答。
-/

namespace AC.Ch30

universe u

/-! ### 命题 30.1 -/

/-- 命题 30.1 第 2 条：反证法写成模式。在假设 `¬p` 之下推出了矛盾，即对某个命题 `q`
同时推出 `q` 和 `¬q`，就得 `p`。 -/
def ByContradiction : Prop := ∀ p q : Prop, (¬p → q) → (¬p → ¬q) → p

/-- 定义 30.1：排中律，`p` 取遍全部命题。 -/
def ExcludedMiddle : Prop := ∀ p : Prop, p ∨ ¬p

/-- 命题 30.1 第 2 条：双重否定消去，`p` 取遍全部命题。 -/
def DoubleNegationElim : Prop := ∀ p : Prop, ¬¬p → p

/-- 命题 30.1 第 1 条：对每个命题 `p`，`¬¬(p ∨ ¬p)` 在直觉主义逻辑中可证。
引用 Lean 核心的 `not_not_em`，它的证明是 `fun h => h (.inr (h ∘ .inl))`：假设 `¬(p ∨ ¬p)`，
由 `p` 得 `p ∨ ¬p`，矛盾，所以 `¬p`；于是又得 `p ∨ ¬p`，矛盾。 -/
theorem not_not_em (p : Prop) : ¬¬(p ∨ ¬p) :=
  _root_.not_not_em p

/-- info: 'AC.Ch30.not_not_em' does not depend on any axioms -/
#guard_msgs in #print axioms not_not_em

/-- 命题 30.1 第 2 条的证明，由反证法得排中律：反证法对命题 `p ∨ ¬p` 的实例给出 `p ∨ ¬p`。
矛盾取第 1 条中推出的 `p ∨ ¬p` 和假设 `¬(p ∨ ¬p)`。 -/
theorem em_of_byContradiction_at (p : Prop)
    (h : ∀ q : Prop, (¬(p ∨ ¬p) → q) → (¬(p ∨ ¬p) → ¬q) → p ∨ ¬p) : p ∨ ¬p :=
  h (p ∨ ¬p) (fun hn => Or.inr fun hp => hn (Or.inl hp)) (fun hn => hn)

/-- info: 'AC.Ch30.em_of_byContradiction_at' does not depend on any axioms -/
#guard_msgs in #print axioms em_of_byContradiction_at

/-- 命题 30.1 第 2 条的证明，由排中律得双重否定消去：对同一个命题 `p`。 -/
theorem dne_of_em_at (p : Prop) (h : p ∨ ¬p) : ¬¬p → p := by
  intro hnn
  cases h with
  | inl hp => exact hp
  | inr hnp => exact absurd hnp hnn

/-- info: 'AC.Ch30.dne_of_em_at' does not depend on any axioms -/
#guard_msgs in #print axioms dne_of_em_at

/-- 命题 30.1 第 2 条的证明，由双重否定消去得反证法：对同一个命题 `p`。
由 `¬p` 推出 `q` 和 `¬q`，用否定引入得 `¬¬p`。 -/
theorem byContradiction_of_dne_at (p : Prop) (h : ¬¬p → p) :
    ∀ q : Prop, (¬p → q) → (¬p → ¬q) → p :=
  fun _ hq hnq => h fun hnp => hnq hnp (hq hnp)

/-- info: 'AC.Ch30.byContradiction_of_dne_at' does not depend on any axioms -/
#guard_msgs in #print axioms byContradiction_of_dne_at

/-- 命题 30.1 第 2 条：加入反证法，就得到排中律的全部实例。 -/
theorem em_of_byContradiction : ByContradiction → ExcludedMiddle :=
  fun h p => em_of_byContradiction_at p (h (p ∨ ¬p))

/-- info: 'AC.Ch30.em_of_byContradiction' does not depend on any axioms -/
#guard_msgs in #print axioms em_of_byContradiction

/-- 命题 30.1 第 2 条：加入排中律的全部实例，就得到全部形如 `¬¬p → p` 的命题。 -/
theorem dne_of_em : ExcludedMiddle → DoubleNegationElim :=
  fun h p => dne_of_em_at p (h p)

/-- info: 'AC.Ch30.dne_of_em' does not depend on any axioms -/
#guard_msgs in #print axioms dne_of_em

/-- 命题 30.1 第 2 条：加入全部形如 `¬¬p → p` 的命题，就得到反证法。 -/
theorem byContradiction_of_dne : DoubleNegationElim → ByContradiction :=
  fun h p => byContradiction_of_dne_at p (h p)

/-- info: 'AC.Ch30.byContradiction_of_dne' does not depend on any axioms -/
#guard_msgs in #print axioms byContradiction_of_dne

/-- 命题 30.1 的对照：Mathlib 的双重否定消去 `of_not_not` 给出全部形如 `¬¬p → p` 的命题，
它由 Lean 的排中律推出，所以经过 `Classical.choice`。 -/
theorem doubleNegationElim_of_mathlib : DoubleNegationElim :=
  fun _ => of_not_not

/-- info: 'AC.Ch30.doubleNegationElim_of_mathlib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms doubleNegationElim_of_mathlib

/-! ### 引理 30.1 与定理 30.1：以公理为假设的集合论 -/

section SetTheory

variable {V : Type u} (mem : V → V → Prop)

/-- 引理 30.1 和定理 30.1 的外延公理：元素相同的两个集合相等。 -/
def Extensionality : Prop := ∀ a b, (∀ x, mem x a ↔ mem x b) → a = b

/-- 引理 30.1：`c = {a, b}`，即 `c` 的元素恰好是 `a` 和 `b`。`{a}` 是 `{a, a}`。 -/
def IsPair (a b c : V) : Prop := ∀ x, mem x c ↔ x = a ∨ x = b

/-- 引理 30.1 和定理 30.1 的配对公理：对集合 `a`、`b`，有集合 `{a, b}`。 -/
def Pairing : Prop := ∀ a b, ∃ c, IsPair mem a b c

/-- 引理 30.1 和定理 30.1：分离模式对谓词 `P` 的实例，对每个集合 `a` 有集合 `{x ∈ a : P x}`。 -/
def Separation (P : V → Prop) : Prop := ∀ a, ∃ c, ∀ x, mem x c ↔ mem x a ∧ P x

/-- 引理 30.1 第 1 条：`z` 是空集，它没有元素。 -/
def IsEmptySet (z : V) : Prop := ∀ x, ¬mem x z

/-- 引理 30.1 第 5 条：`p` 是有序对 `(a, b) = {{a}, {a, b}}`（定义 0.3.1）。 -/
def IsOrdPair (a b p : V) : Prop :=
  ∃ s t, IsPair mem a a s ∧ IsPair mem a b t ∧ IsPair mem s t p

/-- 引理 30.1 第 4 条：`(x, y) ∈ f`，即 `f(x) = y`。 -/
def Value (f x y : V) : Prop := ∃ q, IsOrdPair mem x y q ∧ mem q f

/-- 引理 30.1 第 4 条：`f` 是定义域为 `d` 的函数（第 0.3 节）。`f` 的元素都是第一个分量属于 `d`
的有序对，每个 `x ∈ d` 恰有一个 `y` 使 `(x, y) ∈ f`。 -/
def IsFunctionOn (f d : V) : Prop :=
  (∀ q, mem q f → ∃ x y, mem x d ∧ IsOrdPair mem x y q) ∧
    ∀ x, mem x d → ∃ y, Value mem f x y ∧ ∀ y', Value mem f x y' → y' = y

/-- 定理 30.1 的选择公理（30.2 节）：设 `X` 的每个元素都非空，则有定义域为 `X` 的函数 `f`，
使每个 `x ∈ X` 都满足 `f(x) ∈ x`。 -/
def Choice : Prop :=
  ∀ X, (∀ x, mem x X → ∃ y, mem y x) →
    ∃ f, IsFunctionOn mem f X ∧ ∀ x y, mem x X → Value mem f x y → mem y x

variable {mem}

/-- 引理 30.1 第 1 条：存在空集 `0`，它是唯一的；存在集合 `1 = {0}` 和 `2 = {0, 1}`。
`Nonempty V` 是一阶逻辑证明的"至少有一个集合"。 -/
theorem exists_zero_one_two (hV : Nonempty V) (hext : Extensionality mem)
    (hpair : Pairing mem) (hsep : Separation mem (fun x => x ≠ x)) :
    ∃ z o t, (IsEmptySet mem z ∧ ∀ z', IsEmptySet mem z' → z' = z) ∧
      IsPair mem z z o ∧ IsPair mem z o t := by
  obtain ⟨c⟩ := hV
  -- `{x ∈ c : x ≠ x}` 没有元素。
  obtain ⟨z, hz⟩ := hsep c
  have hze : IsEmptySet mem z := fun x hx => (hz x).1 hx |>.2 rfl
  -- 由外延公理，没有元素的集合只有一个。
  have hzu : ∀ z', IsEmptySet mem z' → z' = z :=
    fun z' hz' => hext z' z fun x => ⟨fun h => (hz' x h).elim, fun h => (hze x h).elim⟩
  obtain ⟨o, ho⟩ := hpair z z
  obtain ⟨t, ht⟩ := hpair z o
  exact ⟨z, o, t, ⟨hze, hzu⟩, ho, ht⟩

/-- info: 'AC.Ch30.exists_zero_one_two' does not depend on any axioms -/
#guard_msgs in #print axioms exists_zero_one_two

/-- 引理 30.1 第 2 条：`0 ≠ 1`。 -/
theorem zero_ne_one {z o : V} (hz : IsEmptySet mem z) (ho : IsPair mem z z o) : z ≠ o := by
  -- 假设 `0 = 1`。`0 ∈ 1`，由等号的替换性质得 `0 ∈ 0`，矛盾。
  intro h
  have hzo : mem z o := (ho z).2 (Or.inl rfl)
  exact hz z (h ▸ hzo)

/-- info: 'AC.Ch30.zero_ne_one' does not depend on any axioms -/
#guard_msgs in #print axioms zero_ne_one

/-- 引理 30.1 第 3 条：如果 `y ∈ 2`，那么 `y = 0` 或 `y = 1`。 -/
theorem eq_zero_or_eq_one {z o t y : V} (ht : IsPair mem z o t) (hy : mem y t) :
    y = z ∨ y = o :=
  (ht y).1 hy

/-- info: 'AC.Ch30.eq_zero_or_eq_one' does not depend on any axioms -/
#guard_msgs in #print axioms eq_zero_or_eq_one

/-- 引理 30.1 第 4 条（单值性）：设 `f` 是定义域为 `d` 的函数，`a`、`b` 属于 `d`。
如果 `a = b`，那么 `f(a) = f(b)`。 -/
theorem value_eq_of_eq {f d a b ya yb : V} (hf : IsFunctionOn mem f d) (_ : mem a d)
    (hb : mem b d) (hab : a = b) (hya : Value mem f a ya) (hyb : Value mem f b yb) :
    ya = yb := by
  -- 由等号的替换性质，`(b, f(a)) ∈ f`；使 `(b, y) ∈ f` 的 `y` 只有一个。
  have hya' : Value mem f b ya := hab ▸ hya
  obtain ⟨y, _, hyu⟩ := hf.2 b hb
  exact (hyu ya hya').trans (hyu yb hyb).symm

/-- info: 'AC.Ch30.value_eq_of_eq' does not depend on any axioms -/
#guard_msgs in #print axioms value_eq_of_eq

/-- 引理 30.1 第 5 条的证明用到：由外延公理，元素恰好是 `a` 和 `b` 的集合只有一个。 -/
theorem isPair_unique (hext : Extensionality mem) {a b c c' : V} (hc : IsPair mem a b c)
    (hc' : IsPair mem a b c') : c = c' :=
  hext c c' fun x => (hc x).trans (hc' x).symm

/-- info: 'AC.Ch30.isPair_unique' does not depend on any axioms -/
#guard_msgs in #print axioms isPair_unique

/-- 引理 30.1 第 5 条（定义 0.3.1）：由配对公理，有序对 `(a, b)` 存在。 -/
theorem exists_ordPair (hpair : Pairing mem) (a b : V) : ∃ p, IsOrdPair mem a b p := by
  obtain ⟨s, hs⟩ := hpair a a
  obtain ⟨t, ht⟩ := hpair a b
  obtain ⟨p, hp⟩ := hpair s t
  exact ⟨p, s, t, hs, ht, hp⟩

/-- info: 'AC.Ch30.exists_ordPair' does not depend on any axioms -/
#guard_msgs in #print axioms exists_ordPair

/-- 引理 30.1 第 5 条：`(a, b) = (c, d)` 当且仅当 `a = c` 并且 `b = d`。
证明不按 `a = b` 或 `a ≠ b` 分情形。 -/
theorem ordPair_eq_iff (hext : Extensionality mem) {a b c d p q : V}
    (hp : IsOrdPair mem a b p) (hq : IsOrdPair mem c d q) : p = q ↔ a = c ∧ b = d := by
  obtain ⟨s, t, hs, ht, hst⟩ := hp
  obtain ⟨s', t', hs', ht', hst'⟩ := hq
  constructor
  · intro hpq
    subst hpq
    -- `{a}` 属于 `(c, d)`，所以 `{a} = {c}` 或 `{a} = {c, d}`；两种情形下 `c ∈ {a}`。
    have hac : a = c := by
      cases (hst' s).1 ((hst s).2 (Or.inl rfl)) with
      | inl h =>
        subst h
        exact (((hs c).1 ((hs' c).2 (Or.inl rfl))).elim id id).symm
      | inr h =>
        subst h
        exact (((hs c).1 ((ht' c).2 (Or.inl rfl))).elim id id).symm
    subst hac
    refine ⟨rfl, ?_⟩
    -- `b = a` 的情形：`{a, b} = {a}`，`(a, b)` 唯一的元素是 `{a}`；`{c, d}` 是它的元素，
    -- 所以 `d ∈ {a}`，`d = a = b`。
    have hcase : b = a → b = d := by
      intro hba
      subst hba
      have hts : t = s := hext t s fun x => (ht x).trans (hs x).symm
      have hts' : t' = s := by
        cases (hst t').1 ((hst' t').2 (Or.inr rfl)) with
        | inl h => exact h
        | inr h => exact h.trans hts
      have hd : d = b := ((hs d).1 (hts' ▸ (ht' d).2 (Or.inr rfl))).elim id id
      exact hd.symm
    -- `{a, b}` 属于 `(a, d)`，所以 `{a, b} = {a}` 或 `{a, b} = {a, d}`。
    cases (hst' t).1 ((hst t).2 (Or.inr rfl)) with
    | inl h =>
      -- `b ∈ {a}`，所以 `b = a`。
      subst h
      exact hcase (((hs' b).1 ((ht b).2 (Or.inr rfl))).elim id id)
    | inr h =>
      -- `b ∈ {a, d}`，所以 `b = a` 或 `b = d`。
      subst h
      cases (ht' b).1 ((ht b).2 (Or.inr rfl)) with
      | inl hba => exact hcase hba
      | inr hbd => exact hbd
  · -- `a = c` 并且 `b = d` 时，两个集合的元素相同。
    intro ⟨hac, hbd⟩
    subst hac
    subst hbd
    have hss : s = s' := isPair_unique hext hs hs'
    have htt : t = t' := isPair_unique hext ht ht'
    subst hss
    subst htt
    exact isPair_unique hext hst hst'

/-- info: 'AC.Ch30.ordPair_eq_iff' does not depend on any axioms -/
#guard_msgs in #print axioms ordPair_eq_iff

/-- 定理 30.1（Diaconescu 定理），以理论 `T` 的公理为假设：设 `V` 中外延公理、配对公理、
分离模式对 `x ≠ x` 和 `x = p ∨ φ` 的实例以及选择公理成立，则 `φ ∨ ¬φ`。 -/
theorem diaconescu (φ : Prop) (hV : Nonempty V) (hext : Extensionality mem)
    (hpair : Pairing mem) (hsep₀ : Separation mem (fun x => x ≠ x))
    (hsep : ∀ p, Separation mem (fun x => x = p ∨ φ)) (hAC : Choice mem) : φ ∨ ¬φ := by
  -- 引理 30.1 的 `0`、`1`、`2`。
  obtain ⟨z, o, t, ⟨hz, _⟩, ho, ht⟩ := exists_zero_one_two hV hext hpair hsep₀
  -- (1) 分离模式：`A = {x ∈ 2 : x = 0 ∨ φ}`，`B = {x ∈ 2 : x = 1 ∨ φ}`。
  obtain ⟨A, hA⟩ := hsep z t
  obtain ⟨B, hB⟩ := hsep o t
  have hzA : mem z A := (hA z).2 ⟨(ht z).2 (Or.inl rfl), Or.inl rfl⟩
  have hoB : mem o B := (hB o).2 ⟨(ht o).2 (Or.inr rfl), Or.inl rfl⟩
  -- (2) 配对公理：`X = {A, B}`，它的元素都非空。
  obtain ⟨X, hX⟩ := hpair A B
  have hne : ∀ x, mem x X → ∃ y, mem y x := by
    intro x hx
    cases (hX x).1 hx with
    | inl h => exact ⟨z, h ▸ hzA⟩
    | inr h => exact ⟨o, h ▸ hoB⟩
  -- (3) 选择公理：定义域为 `X` 的函数 `f`，`f(A) ∈ A`，`f(B) ∈ B`。
  obtain ⟨f, hf, hsel⟩ := hAC X hne
  have hAX : mem A X := (hX A).2 (Or.inl rfl)
  have hBX : mem B X := (hX B).2 (Or.inr rfl)
  obtain ⟨yA, hyA, _⟩ := hf.2 A hAX
  obtain ⟨yB, hyB, _⟩ := hf.2 B hBX
  -- (4) `f(A) = 0 ∨ φ`，`f(B) = 1 ∨ φ`。
  have hA' : yA = z ∨ φ := ((hA yA).1 (hsel A yA hAX hyA)).2
  have hB' : yB = o ∨ φ := ((hB yB).1 (hsel B yB hBX hyB)).2
  cases hA' with
  | inr h => exact Or.inl h -- (5) `φ` 成立。
  | inl hA' =>
    cases hB' with
    | inr h => exact Or.inl h -- (5) `φ` 成立。
    | inl hB' =>
      -- (6) `f(A) = 0`，`f(B) = 1`。假设 `φ`。
      refine Or.inr fun hφ => ?_
      -- 外延公理：`A` 与 `2` 的元素相同，`B` 也是，所以 `A = B`。
      have hAB : A = B := hext A B fun x =>
        ⟨fun h => (hB x).2 ⟨((hA x).1 h).1, Or.inr hφ⟩,
          fun h => (hA x).2 ⟨((hB x).1 h).1, Or.inr hφ⟩⟩
      -- 单值性（引理 30.1 第 4 条）：`f(A) = f(B)`，即 `0 = 1`，与引理 30.1 第 2 条矛盾。
      have hyy : yA = yB := value_eq_of_eq hf hAX hBX hAB hyA hyB
      exact zero_ne_one hz ho (hA'.symm.trans (hyy.trans hB'))

/-- info: 'AC.Ch30.diaconescu' does not depend on any axioms -/
#guard_msgs in #print axioms diaconescu

/-- 定理 30.1 最后一句：分离模式不加限制，即对每个谓词成立时，选择公理推出排中律的每个实例。 -/
theorem excludedMiddle_of_choice (hV : Nonempty V) (hext : Extensionality mem)
    (hpair : Pairing mem) (hsep : ∀ P : V → Prop, Separation mem P) (hAC : Choice mem) :
    ExcludedMiddle :=
  fun φ => diaconescu φ hV hext hpair (hsep _) (fun _ => hsep _) hAC

/-- info: 'AC.Ch30.excludedMiddle_of_choice' does not depend on any axioms -/
#guard_msgs in #print axioms excludedMiddle_of_choice

end SetTheory

/-! ### 习题 -/

namespace Exercises

/-- 习题 30.8 第 1 小题（习题 30.4 第 1 小题）：选择公理推出每个类型中两个元素的相等可以判定。
指标的类型是 `{a, b}`，即子类型 `{x // x = a ∨ x = b}`；选择函数在 `a` 处取 `0`、在 `b` 处取 `1`，
即它包含于 `R = {(a, 0), (b, 1)}`。 -/
theorem eq_or_ne_of_ac (hAC : ACStrict.AxiomOfChoice.{u}) {α : Type u} (a b : α) :
    a = b ∨ a ≠ b := by
  let z : ULift.{u} Bool := ⟨false⟩
  let o : ULift.{u} Bool := ⟨true⟩
  have hzo : z ≠ o := fun h => Bool.noConfusion (congrArg ULift.down h)
  let X := {x : α // x = a ∨ x = b}
  -- `x` 对应的集合：使 `(x, i) ∈ R` 的 `i`。
  let S : X → ULift.{u} Bool → Prop := fun x i => (x.1 = a ∧ i = z) ∨ (x.1 = b ∧ i = o)
  have hne : ∀ x, ∃ i, S x i := by
    intro x
    cases x.2 with
    | inl h => exact ⟨z, Or.inl ⟨h, rfl⟩⟩
    | inr h => exact ⟨o, Or.inr ⟨h, rfl⟩⟩
  obtain ⟨F, hF, hFS⟩ := hAC X (ULift.{u} Bool) S hne
  let xa : X := ⟨a, Or.inl rfl⟩
  let xb : X := ⟨b, Or.inr rfl⟩
  obtain ⟨ia, hia, _⟩ := hF xa
  obtain ⟨ib, hib, hibu⟩ := hF xb
  cases hFS xa ia hia with
  | inr h => exact Or.inl h.1 -- `(a, 1) ∈ R`，所以 `a = b`。
  | inl ha =>
    cases hFS xb ib hib with
    | inl hb => exact Or.inl hb.1.symm -- `(b, 0) ∈ R`，所以 `b = a`。
    | inr hb =>
      -- `f(a) = 0`，`f(b) = 1`。若 `a = b`，则由单值性 `0 = 1`。
      refine Or.inr fun hab => ?_
      have hx : xa = xb := Subtype.ext hab
      have hia' : F xb ia := hx ▸ hia
      exact hzo (ha.2.symm.trans ((hibu ia hia').trans hb.2))

/-- info: 'AC.Ch30.Exercises.eq_or_ne_of_ac' does not depend on any axioms -/
#guard_msgs in #print axioms eq_or_ne_of_ac

/-- 习题 30.8 第 2 小题（习题 30.4 第 2 小题）：命题之间的相等可以判定，推出排中律。
集合 `{x ∈ 1 : p}` 写成命题 `p`，集合 `1` 写成 `True`；`p` 推出 `p = True` 这一步是外延性，
用 `propext`。 -/
theorem em_of_eq_or_ne (h : ∀ a b : Prop, a = b ∨ a ≠ b) (p : Prop) : p ∨ ¬p := by
  cases h p True with
  | inl hp => exact Or.inl (hp ▸ trivial)
  | inr hne => exact Or.inr fun hp => hne (propext ⟨fun _ => trivial, fun _ => hp⟩)

/-- info: 'AC.Ch30.Exercises.em_of_eq_or_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms em_of_eq_or_ne

/-- 习题 30.8 第 3 小题：两步合起来，选择公理推出排中律，陈述与 `ACStrict.diaconescu` 相同。
`Prop` 在第 `0` 层，第 1 小题用于它在第 `u` 层的副本 `ULift.{u} Prop`。 -/
theorem em_of_ac (hAC : ACStrict.AxiomOfChoice.{u}) (p : Prop) : p ∨ ¬p := by
  refine em_of_eq_or_ne (fun a b => ?_) p
  cases eq_or_ne_of_ac hAC (ULift.up a : ULift.{u} Prop) (ULift.up b) with
  | inl h => exact Or.inl (congrArg ULift.down h)
  | inr h => exact Or.inr fun hab => h (congrArg ULift.up hab)

/-- info: 'AC.Ch30.Exercises.em_of_ac' depends on axioms: [propext] -/
#guard_msgs in #print axioms em_of_ac

end Exercises

end AC.Ch30
