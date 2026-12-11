import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Skolem
import AC.Ch38.Countable

/-!
# Skolem 化（定义 43.1、定理 43.2、定理 43.3）

语言、公式和结构用 Mathlib 的模型论。前束句子 `Q₀x₀ ⋯ Q_{n-1}x_{n-1} ψ` 由量词前缀 `Q : ℕ → Bool`
（`Q i = true` 表示第 `i` 个量词是 `∀`）和公式 `ψ : L.BoundedFormula Empty n` 给出，`ψ` 中的第 `i` 个约束变元
是 `x_i`；`closePrefix Q ψ` 从里往外加上量词。

* 定义 43.1：`skolemLang Q n` 的函数符号是量词为 `∃` 的位置 `i`，元数是排在它前面的全称量词的个数
  `univBefore Q i`。`skolemize Q ψ` 是 `φ^S`：把第 `r` 个全称变元记作 `y_r`，存在变元 `x_i` 换成
  `f_i(y_0, …, y_{k-1})`（`k = univBefore Q i`，这些 `y` 正是排在 `x_i` 前面的全称变元），再对 `y` 取全称闭包。
* 定理 43.2 和 43.3 共用的一步：`skolemExpansion_of_choiceFn`，`M` 的非空子集族有选择函数 `g` 时，逐个解释
  Skolem 函数，取满足条件的元素组成的集合在 `g` 下的值。
* 定理 43.2：`skolemSatisfiable`。可数模型由 Mathlib 的 Löwenheim–Skolem 定理给出，`g` 取编号最小的元素
  （命题 38.1）。
* 定理 43.3：`skolemExpansion_of_ac`，`g` 由选择公理给出；反方向 `ac_of_skolemExpansion` 把假设用于句子
  `∀x ∃y R(x,y)`，得到 `TotalRelationChoice`，再照正文推出选择公理。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean
没有检查选择公理的使用。
-/

namespace AC.Ch43

open FirstOrder FirstOrder.Language AC.Sec05

universe u v w x

/-- 定义 43.1：前束句子 `Q₀x₀ ⋯ Q_{n-1}x_{n-1} ψ`，从第 `k - 1` 个量词起从里往外加上量词。 -/
def closePrefix {L : Language.{v, w}} (Q : ℕ → Bool) : ∀ {k : ℕ}, L.BoundedFormula Empty k → L.Sentence
  | 0, φ => φ
  | k + 1, φ => closePrefix Q (if Q k then φ.all else φ.ex)

/-- 定义 43.1：排在第 `i` 个量词前面的全称量词的个数。 -/
def univBefore (Q : ℕ → Bool) (i : ℕ) : ℕ := ((Finset.range i).filter fun j => Q j = true).card

/-- 定义 43.1 所用：`i ≤ j` 时排在 `i` 前面的全称量词不多于排在 `j` 前面的。 -/
theorem univBefore_mono (Q : ℕ → Bool) {i j : ℕ} (h : i ≤ j) : univBefore Q i ≤ univBefore Q j :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

/-- 定义 43.1 所用：第 `i` 个量词是 `∀`，`i < j` 时排在 `i` 前面的全称量词比排在 `j` 前面的少。 -/
theorem univBefore_lt (Q : ℕ → Bool) {i j : ℕ} (h : i < j) (hi : Q i = true) :
    univBefore Q i < univBefore Q j := by
  refine Finset.card_lt_card ⟨Finset.filter_subset_filter _ (Finset.range_subset_range.2 h.le), ?_⟩
  intro hsub
  have : i ∈ (Finset.range j).filter fun k => Q k = true := by simp [h, hi]
  simpa using hsub this

/-- 定义 43.1：`φ` 的 Skolem 函数符号，即量词为 `∃` 的位置 `i < n`，元数是 `univBefore Q i`。 -/
def skolemLang (Q : ℕ → Bool) (n : ℕ) : Language.{0, 0} :=
  ⟨fun m => {i : Fin n // Q i = false ∧ univBefore Q i = m}, fun _ => Empty⟩

/-- 定义 43.1：`x_i` 换成的项。全称变元换成 `y_{univBefore Q i}`，存在变元换成 `f_i(y_0, …, y_{k-1})`。 -/
def skolemTerm {L : Language.{v, w}} (Q : ℕ → Bool) (n : ℕ) (i : Fin n) :
    (L.sum (skolemLang Q n)).Term (Fin (univBefore Q n)) :=
  if h : Q i = true then Term.var ⟨univBefore Q i, univBefore_lt Q i.2 h⟩
  else Term.func (Sum.inr ⟨i, Bool.eq_false_iff.2 h, rfl⟩) fun r =>
    Term.var ⟨r, lt_of_lt_of_le r.2 (univBefore_mono Q i.2.le)⟩

/-- 定义 43.1：`φ^S`，删去存在量词，把 `ψ` 中的变元换成上面的项，再对 `y_0, …` 取全称闭包。 -/
def skolemize {L : Language.{v, w}} (Q : ℕ → Bool) {n : ℕ} (ψ : L.BoundedFormula Empty n) :
    (L.sum (skolemLang Q n)).Sentence :=
  ((((LHom.sumInl.onBoundedFormula ψ).toFormula).subst (Sum.elim Empty.elim (skolemTerm Q n))).relabel
    (Sum.inr : Fin (univBefore Q n) → Empty ⊕ Fin (univBefore Q n)) :
      (L.sum (skolemLang Q n)).BoundedFormula Empty (univBefore Q n + 0)).alls

/-- 定理 43.3 的命题：对每个语言 `L`、每个前束句子 `φ = closePrefix Q ψ`（`ψ` 不含量词）和它的每个模型 `M`，
可以给 `φ` 的每个 Skolem 函数符号一个 `M` 上的解释，使扩张后的结构满足 `φ^S`。 -/
def SkolemExpansion : Prop :=
  ∀ (L : Language.{v, w}) (Q : ℕ → Bool) (n : ℕ) (ψ : L.BoundedFormula Empty n), ψ.IsQF →
    ∀ (M : Type u) [Nonempty M] [L.Structure M], M ⊨ closePrefix Q ψ →
      ∃ S : (skolemLang Q n).Structure M, (letI := S; M ⊨ skolemize Q ψ)

/-- 定义 43.1 所用：`φ^S` 在扩张后的结构中成立，当且仅当对全称变元的每组值，`ψ` 在存在变元换成 Skolem 项后成立。 -/
theorem realize_skolemize {L : Language.{v, w}} {M : Type u} [L.Structure M] {Q : ℕ → Bool} {n : ℕ}
    [(skolemLang Q n).Structure M] (ψ : L.BoundedFormula Empty n) :
    M ⊨ skolemize Q ψ ↔
      ∀ u : Fin (univBefore Q n) → M, ψ.Realize default fun i => (skolemTerm (L := L) Q n i).realize u := by
  rw [skolemize, Sentence.Realize, BoundedFormula.realize_alls]
  refine forall_congr' fun u => ?_
  rw [BoundedFormula.realize_relabel, BoundedFormula.realize_subst,
    Subsingleton.elim (u ∘ Fin.natAdd (univBefore Q n)) default]
  change Formula.Realize _ _ ↔ _
  rw [BoundedFormula.realize_toFormula, LHom.realize_onBoundedFormula,
    Subsingleton.elim (_ ∘ Sum.inl) default]
  exact Iff.rfl

/-- 定理 43.2 和定理 43.3 的证明：存在变元按规则 `F` 取值、全称变元 `y_r` 取值 `a r` 时，`x_j` 的值。 -/
def stratVal {M : Type u} (Q : ℕ → Bool) (F : ℕ → (ℕ → M) → M) (a : ℕ → M) (j : ℕ) : M :=
  if Q j then a (univBefore Q j) else F j a

/-- 定理 43.2 和定理 43.3 的证明：`F j a` 只依赖排在 `x_j` 前面的全称变元的值，所以 `F j` 是 `f_j` 的解释。 -/
def DependsOnEarlier {M : Type u} (Q : ℕ → Bool) (F : ℕ → (ℕ → M) → M) : Prop :=
  ∀ j a a', (∀ r < univBefore Q j, a r = a' r) → F j a = F j a'

/-- 定理 43.2 和定理 43.3 的证明：`x_j`（`j < k`）的值只依赖排在 `x_k` 前面的全称变元的值。 -/
theorem stratVal_congr {M : Type u} (Q : ℕ → Bool) {F : ℕ → (ℕ → M) → M} (hF : DependsOnEarlier Q F)
    {k : ℕ} {a a' : ℕ → M} (h : ∀ r < univBefore Q k, a r = a' r) {j : ℕ} (hj : j < k) :
    stratVal Q F a j = stratVal Q F a' j := by
  unfold stratVal
  split_ifs with hQ
  · exact h _ (univBefore_lt Q hj hQ)
  · exact hF j a a' fun r hr => h r (lt_of_lt_of_le hr (univBefore_mono Q hj.le))

/-- 定理 43.2 和定理 43.3 的证明所用：`x_0, …, x_{k-1}` 的值后面接上 `x_k` 的值，就是 `x_0, …, x_k` 的值。 -/
theorem snoc_stratVal {M : Type u} (Q : ℕ → Bool) {k : ℕ} (G : ℕ → (ℕ → M) → M) (a : ℕ → M) :
    (Fin.snoc (fun t : Fin k => stratVal Q G a t) (stratVal Q G a k) : Fin (k + 1) → M) =
      fun t : Fin (k + 1) => stratVal Q G a t := by
  funext t
  refine Fin.lastCases ?_ (fun t => ?_) t
  · simp
  · simp

/-- 定理 43.2 和定理 43.3 的证明，对前缀的长度 `k` 归纳：`M` 满足 `closePrefix Q φ` 时，`x_0, …, x_{k-1}` 中的存在变元可以按
只依赖前面的全称变元的规则 `F` 取值，使 `φ` 对全称变元的每组值成立。归纳步中，量词是 `∃` 时 `F(k)` 取满足
条件的元素组成的集合在 `g` 下的值。 -/
theorem exists_strategy {L : Language.{v, w}} {M : Type u} [L.Structure M] (Q : ℕ → Bool)
    (g : {A : Set M // A.Nonempty} → M) (hg : ∀ A, g A ∈ A.1) (m₀ : M) :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k), M ⊨ closePrefix Q φ →
      ∃ F : ℕ → (ℕ → M) → M, DependsOnEarlier Q F ∧
        ∀ a, φ.Realize default fun t : Fin k => stratVal Q F a t := by
  intro k
  induction k with
  | zero =>
    intro φ hφ
    refine ⟨fun _ _ => m₀, fun _ _ _ _ => rfl, fun a => ?_⟩
    rw [Subsingleton.elim (fun t : Fin 0 => stratVal Q (fun _ _ => m₀) a t) default]
    exact hφ
  | succ k ih =>
    intro φ hφ
    obtain ⟨F, hF, hR⟩ := ih _ hφ
    have hsnoc := snoc_stratVal (M := M) (k := k) Q
    cases hQ : Q k with
    | true =>
      refine ⟨F, hF, fun a => ?_⟩
      have h := hR a
      simp only [hQ, ite_true, BoundedFormula.realize_all] at h
      rw [← hsnoc]
      exact h _
    | false =>
      -- 满足条件的元素组成的集合。
      let A : (ℕ → M) → Set M :=
        fun a => {b | φ.Realize default (Fin.snoc (fun t : Fin k => stratVal Q F a t) b)}
      have hA : ∀ a, (A a).Nonempty := fun a => by
        have h := hR a
        simp only [hQ, Bool.false_eq_true, ite_false, BoundedFormula.realize_ex] at h
        exact h
      let F' : ℕ → (ℕ → M) → M := fun j a => if j = k then g ⟨A a, hA a⟩ else F j a
      have hval : ∀ a, (fun t : Fin k => stratVal Q F' a t) = fun t : Fin k => stratVal Q F a t := by
        intro a
        funext t
        simp only [stratVal, F', t.2.ne, ↓reduceIte]
      refine ⟨F', fun j a a' h => ?_, fun a => ?_⟩
      · by_cases hj : j = k
        · subst hj
          have hAeq : A a = A a' := by
            simp only [A]
            rw [show (fun t : Fin j => stratVal Q F a t) = fun t : Fin j => stratVal Q F a' t from
              funext fun t => stratVal_congr Q hF h t.2]
          simp only [F', ↓reduceIte]
          exact congrArg g (Subtype.ext hAeq)
        · simp only [F', hj, ↓reduceIte]
          exact hF j a a' h
      · have hk : stratVal Q F' a k = g ⟨A a, hA a⟩ := by simp [stratVal, hQ, F']
        rw [← hsnoc, hk, hval]
        exact hg ⟨A a, hA a⟩

/-- 定理 43.2 和定理 43.3 的证明：`M` 的非空子集族有选择函数 `g` 时，`M` 扩张成 `φ^S` 的模型。`f_j` 解释为
`F j`，它的参数是 `y_0, …, y_{k-1}` 的值。 -/
theorem skolemExpansion_of_choiceFn {L : Language.{v, w}} {M : Type u} [L.Structure M] [Nonempty M]
    (Q : ℕ → Bool) {n : ℕ} (ψ : L.BoundedFormula Empty n)
    (g : {A : Set M // A.Nonempty} → M) (hg : ∀ A, g A ∈ A.1) (hM : M ⊨ closePrefix Q ψ) :
    ∃ S : (skolemLang Q n).Structure M, (letI := S; M ⊨ skolemize Q ψ) := by
  obtain ⟨m₀⟩ := ‹Nonempty M›
  obtain ⟨F, hF, hR⟩ := exists_strategy Q g hg m₀ ψ hM
  let ext : ∀ {k : ℕ}, (Fin k → M) → ℕ → M := fun {k} r t => if h : t < k then r ⟨t, h⟩ else m₀
  let S : (skolemLang Q n).Structure M :=
    { funMap := fun {_} f r => F f.1 (ext r), RelMap := fun r => Empty.elim r }
  refine ⟨S, ?_⟩
  let _ := S
  rw [realize_skolemize]
  intro u
  have key : (fun i : Fin n => (skolemTerm (L := L) Q n i).realize u) =
      fun i : Fin n => stratVal Q F (ext u) i := by
    funext i
    unfold skolemTerm stratVal
    by_cases hQ : Q i = true
    · simp only [hQ, ↓reduceDIte, ↓reduceIte, Term.realize_var, ext, univBefore_lt Q i.2 hQ]
    · simp only [hQ, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
      apply hF
      intro r hr
      simp [ext, hr, lt_of_lt_of_le hr (univBefore_mono Q i.2.le)]
  rw [key]
  exact hR (ext u)

/-- 定理 43.3：设选择公理成立，则每个前束句子的每个模型都能扩张成它的 Skolem 化的模型。照正文：`M` 的全体
非空子集组成的族有选择函数 `g`，逐个解释 Skolem 函数时取满足条件的元素组成的集合在 `g` 下的值。 -/
theorem skolemExpansion_of_ac : AxiomOfChoice.{u} → SkolemExpansion.{u, v, w} := by
  intro hAC L Q n ψ _ M _ _ hM
  obtain ⟨g, hg⟩ := hAC (I := {A : Set M // A.Nonempty}) (fun A => A.1) (fun A => A.2)
  exact skolemExpansion_of_choiceFn Q ψ g hg hM

/-- 定理 43.3 反方向所用的情形：句子 `∀x ∃y R(x,y)` 和它的 Skolem 化 `∀x R(x, f(x))`。对每个非空的论域 `M` 和 `M` 上的每个二元关系 `R`，若 `∀x ∃y R(x,y)` 成立，
则 Skolem 函数符号 `f` 有解释 `F : M → M`，使扩张后的结构满足 `∀x R(x, f(x))`。换句话说：每个对每个 `x`
都有 `y` 与之相关的关系，都含有一个函数。 -/
def TotalRelationChoice : Prop :=
  ∀ (M : Type u) [Nonempty M] (R : M → M → Prop), (∀ x, ∃ y, R x y) → ∃ F : M → M, ∀ x, R x (F x)

/-- 定理 43.3 反方向的论证：`TotalRelationChoice` 推出选择公理。照正文：论域
`M = ({0} × I) ∪ ({1} × ⋃ A_i)` 写成不交并 `I ⊕ ⋃ A_i`，`P` 解释为 `{0} × I`，`R` 解释为
`{((0,i),(1,a)) : a ∈ A_i}`，把假设用于句子 `∀x ∃y (P(x) → R(x,y))`；`γ(i)` 是 `F((0,i))` 的第二个分量。 -/
theorem ac_of_totalRelationChoice : TotalRelationChoice.{u} → AxiomOfChoice.{u} := by
  intro h I α S hS
  -- `I` 为空时空函数就是选择函数。
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  have hM : Nonempty (I ⊕ ↥(⋃ i, S i)) := ⟨Sum.inl i₀⟩
  -- `P(x)`：`x` 属于 `{0} × I`；`R(x,y)`：`x = (0,i)`，`y = (1,a)`，`a ∈ A_i`。
  let P : I ⊕ ↥(⋃ i, S i) → Prop := fun x => ∃ i, x = Sum.inl i
  let R : I ⊕ ↥(⋃ i, S i) → I ⊕ ↥(⋃ i, S i) → Prop :=
    fun x y => ∃ i a, x = Sum.inl i ∧ y = Sum.inr a ∧ (a : α) ∈ S i
  -- 每个 `A_i` 非空，所以句子 `∀x ∃y (P(x) → R(x,y))` 在这个结构中成立。
  have htot : ∀ x, ∃ y, P x → R x y := by
    rintro (i | b)
    · obtain ⟨a, ha⟩ := hS i
      exact ⟨Sum.inr ⟨a, Set.mem_iUnion.2 ⟨i, ha⟩⟩, fun _ => ⟨i, _, rfl, rfl, ha⟩⟩
    · exact ⟨Sum.inr b, fun ⟨_, hi⟩ => absurd hi Sum.inr_ne_inl⟩
  -- 由假设，`f` 有解释 `F`，满足 `∀x (P(x) → R(x, F x))`。
  obtain ⟨F, hF⟩ := h _ (fun x y => P x → R x y) htot
  have hR : ∀ i, R (Sum.inl i) (F (Sum.inl i)) := fun i => hF _ ⟨i, rfl⟩
  -- `F((0,i))` 形如 `(1,a)`。
  have hright : ∀ i, (F (Sum.inl i)).isRight = true := fun i => by
    obtain ⟨_, a, -, hy, -⟩ := hR i
    rw [hy]
    rfl
  -- `γ(i)` 是 `F((0,i))` 的第二个分量，它属于 `A_i`。
  refine ⟨fun i => ((F (Sum.inl i)).getRight (hright i)).1, fun i => ?_⟩
  obtain ⟨j, a, hij, hy, ha⟩ := hR i
  obtain rfl : i = j := Sum.inl_injective hij
  have : (F (Sum.inl i)).getRight (hright i) = a := (Sum.getRight_eq_iff _).2 hy
  show ((F (Sum.inl i)).getRight (hright i)).1 ∈ S i
  rw [this]
  exact ha

/-- 定理 43.3 反方向所用：只有一个二元关系符号 `R` 的语言。 -/
def relLang : Language.{0, 0} := ⟨fun _ => Empty, fun n => PLift (n = 2)⟩

/-- 定理 43.3 反方向所用：把 `relLang` 的关系符号解释为 `M` 上的关系 `R` 的结构。 -/
abbrev relStructure {M : Type u} (R : M → M → Prop) : relLang.Structure M where
  funMap f := Empty.elim f
  RelMap {n} r xs := R (xs ⟨0, by have := r.down; omega⟩) (xs ⟨1, by have := r.down; omega⟩)

/-- 定理 43.3 反方向：`SkolemExpansion` 用于句子 `∀x ∃y R(x,y)`，得到 `TotalRelationChoice`。 -/
theorem totalRelationChoice_of_skolemExpansion :
    SkolemExpansion.{u, 0, 0} → TotalRelationChoice.{u} := by
  intro h M _ R hR
  let _ : relLang.Structure M := relStructure R
  let Q : ℕ → Bool := fun i => i == 0
  let ψ : relLang.BoundedFormula Empty 2 :=
    Relations.boundedFormula₂ (⟨rfl⟩ : relLang.Relations 2) (&0) (&1)
  have hqf : ψ.IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF
  -- `closePrefix Q ψ` 是 `∀x ∃y R(x,y)`，它在 `M` 中成立。
  have hM : M ⊨ closePrefix Q ψ := by
    change Formula.Realize (BoundedFormula.all (BoundedFormula.ex ψ)) default
    simp only [Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_ex]
    intro a
    obtain ⟨b, hb⟩ := hR a
    exact ⟨b, hb⟩
  -- 由假设，`f` 有解释，`F(x)` 是它在 `x` 处的值。
  obtain ⟨S, hS⟩ := h relLang Q 2 ψ hqf M hM
  let sym : (skolemLang Q 2).Functions (univBefore Q 1) := ⟨1, rfl, rfl⟩
  refine ⟨fun x => S.funMap sym fun _ => x, fun x => ?_⟩
  let _ := S
  rw [realize_skolemize] at hS
  exact hS fun _ => x

/-- 定理 43.3 反方向：设对每个语言、每个前束句子和它的每个模型，Skolem 函数符号都能在模型上解释，使扩张后的
结构满足 Skolem 化，则选择公理成立。假设只用于句子 `∀x ∃y R(x,y)`，再照正文用
`ac_of_totalRelationChoice`。 -/
theorem ac_of_skolemExpansion : SkolemExpansion.{u, 0, 0} → AxiomOfChoice.{u} :=
  fun h => ac_of_totalRelationChoice (totalRelationChoice_of_skolemExpansion h)

/-- 定理 43.2 的证明所用：`φ^S` 推出 `φ`。存在变元取规则 `F` 给出的值，就是存在量词要的见证。 -/
theorem realize_closePrefix_of_strategy {L : Language.{v, w}} {M : Type u} [L.Structure M]
    [Nonempty M] (Q : ℕ → Bool) :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k) (F : ℕ → (ℕ → M) → M), DependsOnEarlier Q F →
      (∀ a, φ.Realize default fun t : Fin k => stratVal Q F a t) → M ⊨ closePrefix Q φ := by
  intro k
  induction k with
  | zero =>
    intro φ F _ h
    obtain ⟨m₀⟩ := ‹Nonempty M›
    have := h fun _ => m₀
    rwa [Subsingleton.elim (fun t : Fin 0 => stratVal Q F (fun _ => m₀) t) default] at this
  | succ k ih =>
    intro φ F hF h
    refine ih _ F hF fun a => ?_
    cases hQ : Q k with
    | false =>
      simp only [Bool.false_eq_true, ite_false, BoundedFormula.realize_ex]
      refine ⟨stratVal Q F a k, ?_⟩
      rw [snoc_stratVal]
      exact h a
    | true =>
      simp only [ite_true, BoundedFormula.realize_all]
      intro b
      -- 把 `y_{univBefore Q k}` 的值换成 `b`，`x_0, …, x_{k-1}` 的值不变，`x_k` 的值是 `b`。
      let a' := Function.update a (univBefore Q k) b
      have h1 : (fun t : Fin k => stratVal Q F a' t) = fun t : Fin k => stratVal Q F a t :=
        funext fun t => stratVal_congr Q hF (fun r hr => Function.update_of_ne hr.ne _ _) t.2
      have h2 : stratVal Q F a' k = b := by simp [stratVal, hQ, a']
      have := h a'
      rw [← snoc_stratVal, h1, h2] at this
      exact this

/-- 定理 43.2 的证明所用：扩张后的结构满足 `φ^S` 时，它在 `L` 上的部分满足 `φ`。 -/
theorem realize_closePrefix_of_skolemize {L : Language.{v, w}} {M : Type u} [L.Structure M]
    [Nonempty M] (Q : ℕ → Bool) {n : ℕ} (ψ : L.BoundedFormula Empty n)
    [S : (skolemLang Q n).Structure M] (h : M ⊨ skolemize Q ψ) : M ⊨ closePrefix Q ψ := by
  obtain ⟨m₀⟩ := ‹Nonempty M›
  -- `F j a` 是 `f_j` 在 `y_0, …, y_{k-1}` 的值 `a 0, …, a (k-1)` 处的值。
  let F : ℕ → (ℕ → M) → M := fun j a =>
    if hj : j < n then
      if hQ : Q j = true then m₀
      else S.funMap (⟨⟨j, hj⟩, Bool.eq_false_iff.2 hQ, rfl⟩ : (skolemLang Q n).Functions _) fun r => a r
    else m₀
  have hF : DependsOnEarlier Q F := by
    intro j a a' haa
    simp only [F]
    split_ifs with hj hQ
    · rfl
    · exact congrArg _ (funext fun r => haa r r.2)
    · rfl
  refine realize_closePrefix_of_strategy Q ψ F hF fun a => ?_
  have hS := (realize_skolemize ψ).1 h fun r : Fin (univBefore Q n) => a r
  have key : (fun i : Fin n => (skolemTerm (L := L) Q n i).realize fun r : Fin (univBefore Q n) => a r) =
      fun i : Fin n => stratVal Q F a i := by
    funext i
    unfold skolemTerm stratVal
    by_cases hQ : Q i = true
    · simp only [hQ, ↓reduceDIte, ↓reduceIte, Term.realize_var]
    · simp only [hQ, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, F, i.2]
      rfl
  rwa [key] at hS

/-- 定理 43.2 的命题：`L` 是可数语言，`Σ` 由前束句子 `closePrefix (Q i) (ψ i)`（`i ∈ I`，`ψ i` 不含量词）组成。
`Σ` 有模型当且仅当 `Σ^S` 有模型。不同的句子用不同的 Skolem 函数符号，所以 `Σ^S` 的结构就是 `L` 的结构加上
对每个句子的 Skolem 函数符号的一个解释 `S i`。 -/
def SkolemSatisfiable : Prop :=
  ∀ (L : Language.{v, w}) [Countable L.Symbols] (I : Type x) (Q : I → ℕ → Bool) (n : I → ℕ)
    (ψ : ∀ i, L.BoundedFormula Empty (n i)), (∀ i, (ψ i).IsQF) →
    ((∃ (M : Type u) (_ : Nonempty M) (_ : L.Structure M), ∀ i, M ⊨ closePrefix (Q i) (ψ i)) ↔
      ∃ (M : Type u) (_ : Nonempty M) (_ : L.Structure M)
        (S : ∀ i, (skolemLang (Q i) (n i)).Structure M), ∀ i, (letI := S i; M ⊨ skolemize (Q i) (ψ i)))

/-- 定理 43.2 的证明所用：可数语言的每个模型 `M` 都有一个可数的模型 `N`，满足 `M` 满足的每个句子。`M` 可数时取
`N = M`；否则由 Mathlib 的 Löwenheim–Skolem 定理 `exists_elementarySubstructure_card_eq` 取 `M` 的可数初等子结构。 -/
theorem exists_countable_model {L : Language.{v, w}} [Countable L.Symbols] {M : Type u} [Nonempty M]
    [L.Structure M] :
    ∃ (N : Type u) (_ : Nonempty N) (_ : L.Structure N), IsCountable N ∧
      ∀ φ : L.Sentence, M ⊨ φ → N ⊨ φ := by
  by_cases hM : Cardinal.mk M ≤ Cardinal.aleph0
  · refine ⟨M, inferInstance, inferInstance, ?_, fun _ h => h⟩
    have : Countable M := Cardinal.mk_le_aleph0_iff.1 hM
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat M
    exact (isCountable_iff_embedding M).2 ⟨⟨f, hf⟩⟩
  · have hL : L.card ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    obtain ⟨S, -, hS⟩ := exists_elementarySubstructure_card_eq L (∅ : Set M) Cardinal.aleph0.{0} le_rfl
      (by simp) (by simpa using hL) (by simpa using (not_le.1 hM).le)
    have hS' : Cardinal.mk S = Cardinal.aleph0 := by simpa using hS
    refine ⟨S, Cardinal.mk_ne_zero_iff.1 (by rw [hS']; exact Cardinal.aleph0_ne_zero), inferInstance,
      ?_, fun φ h => (S.realize_sentence φ).2 h⟩
    have : Countable S := Cardinal.mk_le_aleph0_iff.1 hS'.le
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
    exact (isCountable_iff_embedding S).2 ⟨⟨f, hf⟩⟩

/-- 定理 43.2（Skolem 化保持可满足性，可数语言）：`Σ` 有模型当且仅当 `Σ^S` 有模型。照正文：`Σ^S` 的模型去掉
新符号的解释是 `Σ` 的模型；反过来，先换成可数的模型 `N`，`N` 的非空子集族的选择函数取编号最小的元素
（命题 38.1），再照定理 43.3 的证明解释 Skolem 函数。 -/
theorem skolemSatisfiable : SkolemSatisfiable.{u, v, w, x} := by
  intro L _ I Q n ψ _
  constructor
  · rintro ⟨M, _, _, hM⟩
    -- 换成可数的模型 `N`。
    obtain ⟨N, hN, _, hcount, hNφ⟩ := exists_countable_model (L := L) (M := M)
    -- `N` 的非空子集族的选择函数：取编号最小的元素。
    obtain ⟨g, hg⟩ := (AC.Ch38.choice_of_isCountable.{u, u} hcount).2
      (fun A : {A : Set N // A.Nonempty} => A.1) fun A => A.2
    have h := fun i => skolemExpansion_of_choiceFn (Q i) (ψ i) g hg (hNφ _ (hM i))
    choose S hS using h
    exact ⟨N, hN, inferInstance, S, hS⟩
  · rintro ⟨M, hM, _, S, hS⟩
    refine ⟨M, hM, inferInstance, fun i => ?_⟩
    let _ := S i
    exact realize_closePrefix_of_skolemize (Q i) (ψ i) (hS i)

end AC.Ch43
