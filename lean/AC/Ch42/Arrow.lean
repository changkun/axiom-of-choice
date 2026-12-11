import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Fintype.EquivFin
import AC.Ch07.Principles
import AC.Ch12.Ultrafilter

/-!
# 社会福利函数与决定性联盟（第 42 章 42.1 至 42.3 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 定义 42.1：偏好是 `LO X`，即 `X` 上的严格线序；偏好组合是函数 `I → LO X`；
  社会福利函数是函数 `(I → LO X) → LO X`；`I_P(x, y)` 是 `voters P x y`。
* 定义 42.2、42.3：`Pareto`、`IIA`、`IsDictator`、`IsDecisive` 和 `decisive F`（即 `𝒟_F`）。
* 本章的总假设"`X` 是有限集，至少有三个元素"写成 `[Finite X]` 和 `AtLeastThree X`，
  "`I` 非空"写成 `[Nonempty I]`。
* 构造偏好组合的两种办法：取定 `X` 的一个排列 `σ : X ≃ Fin n`，偏好 `a b c ⋯` 是 `top3`；
  把选民分块是 `if i ∈ C then … else …`。
* 引理 42.1、定理 42.1 至 42.3 照正文证明。超滤子是第 7 章的 `Ch07.IsUltrafilterSets`，
  `decisiveUltrafilter` 把 `𝒟_F` 换成 Mathlib 的 `Ultrafilter`；主超滤子是第 12 章的
  `Ch12.IsPrincipal`，有限集上的超滤子是主超滤子是第 12 章的 `Ch12.isPrincipal_of_finite`。
-/

namespace AC.Ch42

universe u v

open Set Function

/-! ### 定义 42.1 -/

/-- 定义 42.1：`X` 上的偏好，即 `X` 上的严格线序（第 0.3 节）：反自反、传递，任意两个不同的
元素可以比较。`R.rel x y` 读作"按 `R`，`x` 优于 `y`"。全体偏好组成的类型是正文的 `LO(X)`。 -/
@[ext]
structure LO (X : Type v) where
  /-- 定义 42.1：偏好的关系本身。 -/
  rel : X → X → Prop
  /-- 定义 42.1：反自反。 -/
  irrefl : ∀ x, ¬ rel x x
  /-- 定义 42.1：传递。 -/
  trans : ∀ x y z, rel x y → rel y z → rel x z
  /-- 定义 42.1：两个不同的元素可以比较。 -/
  total : ∀ x y, x ≠ y → rel x y ∨ rel y x

variable {I : Type u} {X : Type v}

/-- 定义 42.1 之后：严格线序中 `x` 优于 `y` 时，`y` 不优于 `x`。 -/
theorem LO.asymm (R : LO X) {x y : X} (h : R.rel x y) : ¬ R.rel y x := fun h' =>
  R.irrefl x (R.trans x y x h h')

/-- 定义 42.1 之后：`x ≠ y` 时，`x` 优于 `y` 当且仅当 `y` 不优于 `x`。 -/
theorem LO.rel_iff_not {R : LO X} {x y : X} (hxy : x ≠ y) : R.rel x y ↔ ¬ R.rel y x :=
  ⟨R.asymm, fun h => (R.total x y hxy).resolve_right h⟩

/-- 定义 42.1：`I_P(x, y)`，偏好组合 `P` 中认为 `x` 优于 `y` 的选民组成的集合。 -/
def voters (P : I → LO X) (x y : X) : Set I := {i | (P i).rel x y}

/-- 定义 42.1 之后：`x ≠ y` 时 `I_P(y, x) = I \ I_P(x, y)`。 -/
theorem voters_swap (P : I → LO X) {x y : X} (hxy : x ≠ y) : voters P y x = (voters P x y)ᶜ := by
  ext i
  exact ((P i).rel_iff_not hxy.symm)

/-- 定义 42.1 之后：没有选民认为 `x` 优于 `x` 自身。 -/
theorem voters_self (P : I → LO X) (x : X) : voters P x x = ∅ := by
  ext i
  simp only [voters, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  exact (P i).irrefl x

/-! ### 定义 42.2、42.3 -/

/-- 定义 42.2 第 1 条：社会福利函数 `F` 满足 Pareto 条件，即 `I_P(x, y) = I` 推出 `x F(P) y`。 -/
def Pareto (F : (I → LO X) → LO X) : Prop :=
  ∀ P x y, voters P x y = univ → (F P).rel x y

/-- 定义 42.2 第 2 条：`F` 满足无关选项独立性，即 `I_P(x, y) = I_Q(x, y)` 推出
"`x F(P) y` 当且仅当 `x F(Q) y`"。 -/
def IIA (F : (I → LO X) → LO X) : Prop :=
  ∀ P Q x y, voters P x y = voters Q x y → ((F P).rel x y ↔ (F Q).rel x y)

/-- 定义 42.2 第 3 条：选民 `d` 是 `F` 的独裁者，即 `x P_d y` 推出 `x F(P) y`。 -/
def IsDictator (F : (I → LO X) → LO X) (d : I) : Prop :=
  ∀ P x y, (P d).rel x y → (F P).rel x y

/-- 定义 42.3：`C` 是 `F` 的决定性联盟，即对不同的 `x, y`，`C ⊆ I_P(x, y)` 推出 `x F(P) y`。 -/
def IsDecisive (F : (I → LO X) → LO X) (C : Set I) : Prop :=
  ∀ P x y, x ≠ y → C ⊆ voters P x y → (F P).rel x y

/-- 定义 42.3：`F` 的全体决定性联盟组成的族 `𝒟_F`。 -/
def decisive (F : (I → LO X) → LO X) : Set (Set I) := {C | IsDecisive F C}

/-- 本章的总假设：`X` 至少有三个元素。 -/
def AtLeastThree (X : Type v) : Prop := ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- 本章的总假设推出：对任意 `x, y`，有第三个选项 `z ∉ {x, y}`。 -/
theorem AtLeastThree.exists_ne (hX : AtLeastThree X) (x y : X) : ∃ z, z ≠ x ∧ z ≠ y := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := hX
  by_cases hax : a = x
  · by_cases hby : b = y
    · exact ⟨c, fun h => hac (hax.trans h.symm), fun h => hbc (hby.trans h.symm)⟩
    · exact ⟨b, fun h => hab (hax.trans h.symm), hby⟩
  · by_cases hay : a = y
    · by_cases hbx : b = x
      · exact ⟨c, fun h => hbc (hbx.trans h.symm), fun h => hac (hay.trans h.symm)⟩
      · exact ⟨b, hbx, fun h => hab (hay.trans h.symm)⟩
    · exact ⟨a, hax, hay⟩

/-- 本章的总假设推出：有两个不同的选项。 -/
theorem AtLeastThree.exists_pair (hX : AtLeastThree X) : ∃ x y : X, x ≠ y := by
  obtain ⟨a, b, -, hab, -, -⟩ := hX
  exact ⟨a, b, hab⟩

/-! ### 构造偏好组合 -/

/-- 42.1 节构造偏好的办法：由单射 `k : X → ℕ` 得到的偏好，`k` 的值小的优于值大的。 -/
def LO.ofRank (k : X → ℕ) (hk : Injective k) : LO X where
  rel x y := k x < k y
  irrefl _ := lt_irrefl _
  trans _ _ _ := lt_trans
  total _ _ h := lt_or_gt_of_ne (hk.ne h)

/-- 42.1 节构造偏好的办法：偏好 `a b c ⋯` 的排位，`a`、`b`、`c` 排在第 0、1、2 位，其余选项 `w` 排在第 `e w + 3` 位，
`e` 是取定的排列给出的单射。比较用 `e` 的值，所以由规则确定。 -/
def rank3 (e : X → ℕ) (a b c : X) (w : X) : ℕ :=
  if e w = e a then 0 else if e w = e b then 1 else if e w = e c then 2 else e w + 3

/-- 42.1 节构造偏好的办法：`rank3` 是单射。 -/
theorem rank3_injective {e : X → ℕ} (he : Injective e) (a b c : X) : Injective (rank3 e a b c) := by
  intro w w' h
  unfold rank3 at h
  apply he
  split_ifs at h <;> omega

/-- 42.1 节构造偏好的办法：正文的偏好 `a b c ⋯`，取定 `X` 的排列 `e`，把 `a, b, c` 依次放在最前面，其余选项按 `e` 排列。 -/
def top3 (e : X → ℕ) (he : Injective e) (a b c : X) : LO X :=
  LO.ofRank (rank3 e a b c) (rank3_injective he a b c)

section Top3

variable {e : X → ℕ} {a b c : X}

/-- 42.1 节构造偏好的办法：`a` 排在第 0 位。 -/
theorem rank3_fst : rank3 e a b c a = 0 := by simp [rank3]

/-- 42.1 节构造偏好的办法：`a ≠ b` 时 `b` 排在第 1 位。 -/
theorem rank3_snd (he : Injective e) (hab : a ≠ b) : rank3 e a b c b = 1 := by
  simp [rank3, he.eq_iff, hab.symm]

/-- 42.1 节构造偏好的办法：`c ∉ {a, b}` 时 `c` 排在第 2 位。 -/
theorem rank3_thd (he : Injective e) (hac : a ≠ c) (hbc : b ≠ c) : rank3 e a b c c = 2 := by
  simp [rank3, he.eq_iff, hac.symm, hbc.symm]

/-- 42.1 节构造偏好的办法：在 `a b c ⋯` 中 `a` 优于 `b`。 -/
theorem top3_ab (he : Injective e) (hab : a ≠ b) : (top3 e he a b c).rel a b := by
  show rank3 e a b c a < rank3 e a b c b
  rw [rank3_fst, rank3_snd he hab]; omega

/-- 42.1 节构造偏好的办法：在 `a b c ⋯` 中 `b` 优于 `c`。 -/
theorem top3_bc (he : Injective e) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (top3 e he a b c).rel b c := by
  show rank3 e a b c b < rank3 e a b c c
  rw [rank3_snd he hab, rank3_thd he hac hbc]; omega

/-- 42.1 节构造偏好的办法：在 `a b c ⋯` 中 `a` 优于 `c`。 -/
theorem top3_ac (he : Injective e) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : (top3 e he a b c).rel a c :=
  (top3 e he a b c).trans _ _ _ (top3_ab he hab) (top3_bc he hab hac hbc)

/-- 42.1 节构造偏好的办法：在 `a b c ⋯` 中 `b` 不优于 `a`。 -/
theorem top3_not_ba (he : Injective e) (hab : a ≠ b) : ¬ (top3 e he a b c).rel b a :=
  (top3 e he a b c).asymm (top3_ab he hab)

/-- 42.1 节构造偏好的办法：在 `a b c ⋯` 中 `c` 不优于 `b`。 -/
theorem top3_not_cb (he : Injective e) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ¬ (top3 e he a b c).rel c b :=
  (top3 e he a b c).asymm (top3_bc he hab hac hbc)

/-- 42.1 节构造偏好的办法：在 `a b c ⋯` 中 `c` 不优于 `a`。 -/
theorem top3_not_ca (he : Injective e) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ¬ (top3 e he a b c).rel c a :=
  (top3 e he a b c).asymm (top3_ac he hab hac hbc)

end Top3

/-- 42.1 节构造偏好的办法：取定 `X` 的一个排列，有限集 `X` 与某个 `{0, …, n-1}` 之间有双射，由它得到单射 `X → ℕ`。 -/
theorem exists_rank [Finite X] : ∃ e : X → ℕ, Injective e := by
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin X
  exact ⟨fun x => (σ x : ℕ), Fin.val_injective.comp σ.injective⟩

/-! ### 引理 42.1 -/

section Lemma

variable {F : (I → LO X) → LO X}

/-- 引理 42.1 的证明：`C` 对 `(a, b)` 弱决定，即每个满足 `I_Q(a, b) = C` 的 `Q` 都使 `a F(Q) b`。 -/
def WeaklyDecides (F : (I → LO X) → LO X) (C : Set I) (a b : X) : Prop :=
  ∀ Q, voters Q a b = C → (F Q).rel a b

/-- 引理 42.1 的证明：`C` 对 `(a, b)` 决定，即每个满足 `C ⊆ I_Q(a, b)` 的 `Q` 都使 `a F(Q) b`。 -/
def Decides (F : (I → LO X) → LO X) (C : Set I) (a b : X) : Prop :=
  ∀ Q, C ⊆ voters Q a b → (F Q).rel a b

/-- 引理 42.1 的证明：决定推出弱决定。 -/
theorem Decides.weakly {C : Set I} {a b : X} (h : Decides F C a b) : WeaklyDecides F C a b :=
  fun Q hQ => h Q hQ.symm.subset

/-- 引理 42.1 第一步前半：`C` 对 `(a, b)` 弱决定，`c ∉ {a, b}`，则 `C` 对 `(a, c)` 决定。
`C` 中的选民取 `a b c ⋯`，其余的选民 `i`，若 `a Q_i c` 取 `b a c ⋯`，否则取 `b c a ⋯`。 -/
theorem decides_left {e : X → ℕ} (he : Injective e) (hP : Pareto F) (hI : IIA F) {C : Set I}
    {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : WeaklyDecides F C a b) :
    Decides F C a c := by
  classical
  intro Q hQ
  let Q' : I → LO X := fun i =>
    if i ∈ C then top3 e he a b c else if (Q i).rel a c then top3 e he b a c else top3 e he b c a
  -- `C` 外的选民都把 `b` 放在最前面，所以 `I_{Q'}(a, b) = C`。
  have h₁ : voters Q' a b = C := by
    ext i
    by_cases hi : i ∈ C
    · simp only [voters, mem_ofPred_eq, Q', hi, ↓reduceIte, iff_true]
      exact top3_ab he hab
    · simp only [voters, mem_ofPred_eq, Q', hi, ↓reduceIte, iff_false]
      split_ifs
      · exact top3_not_ba he hab.symm
      · exact top3_not_ca he hbc hab.symm hac.symm
  -- 每个选民都认为 `b` 优于 `c`，由 Pareto 条件 `b F(Q') c`。
  have h₂ : (F Q').rel b c := by
    refine hP Q' b c (eq_univ_of_forall fun i => ?_)
    simp only [voters, mem_ofPred_eq, Q']
    split_ifs
    · exact top3_bc he hab hac hbc
    · exact top3_ac he hab.symm hbc hac
    · exact top3_ab he hbc
  -- 由弱决定和传递性，`a F(Q') c`。
  have h₃ : (F Q').rel a c := (F Q').trans _ _ _ (h Q' h₁) h₂
  -- `I_{Q'}(a, c) = I_Q(a, c)`，由无关选项独立性 `a F(Q) c`。
  have h₄ : voters Q' a c = voters Q a c := by
    ext i
    by_cases hi : i ∈ C
    · simp only [voters, mem_ofPred_eq, Q', hi, ↓reduceIte]
      exact iff_of_true (top3_ac he hab hac hbc) (hQ hi)
    · simp only [voters, mem_ofPred_eq, Q', hi, ↓reduceIte]
      by_cases hq : (Q i).rel a c
      · rw [ite_eq_left hq]
        exact iff_of_true (top3_bc he hab.symm hbc hac) hq
      · rw [ite_eq_right hq]
        exact iff_of_false (top3_not_cb he hbc hab.symm hac.symm) hq
  exact (hI Q' Q a c h₄).1 h₃

/-- 引理 42.1 第一步后半：`C` 对 `(a, b)` 弱决定，`c ∉ {a, b}`，则 `C` 对 `(c, b)` 决定。
`C` 中的选民取 `c a b ⋯`，其余的选民 `i`，若 `c Q_i b` 取 `c b a ⋯`，否则取 `b c a ⋯`。 -/
theorem decides_right {e : X → ℕ} (he : Injective e) (hP : Pareto F) (hI : IIA F) {C : Set I}
    {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : WeaklyDecides F C a b) :
    Decides F C c b := by
  classical
  intro Q hQ
  let Q' : I → LO X := fun i =>
    if i ∈ C then top3 e he c a b else if (Q i).rel c b then top3 e he c b a else top3 e he b c a
  -- `C` 外的选民都把 `a` 放在 `b` 之后，所以 `I_{Q'}(a, b) = C`。
  have h₁ : voters Q' a b = C := by
    ext i
    by_cases hi : i ∈ C
    · simp only [voters, mem_ofPred_eq, Q', hi, ↓reduceIte, iff_true]
      exact top3_bc he hac.symm hbc.symm hab
    · simp only [voters, mem_ofPred_eq, Q', hi, ↓reduceIte, iff_false]
      split_ifs
      · exact top3_not_cb he hbc.symm hac.symm hab.symm
      · exact top3_not_ca he hbc hab.symm hac.symm
  -- 每个选民都认为 `c` 优于 `a`，由 Pareto 条件 `c F(Q') a`。
  have h₂ : (F Q').rel c a := by
    refine hP Q' c a (eq_univ_of_forall fun i => ?_)
    simp only [voters, mem_ofPred_eq, Q']
    split_ifs
    · exact top3_ab he hac.symm
    · exact top3_ac he hbc.symm hac.symm hab.symm
    · exact top3_bc he hbc hab.symm hac.symm
  -- 由传递性 `c F(Q') b`。
  have h₃ : (F Q').rel c b := (F Q').trans _ _ _ h₂ (h Q' h₁)
  -- `I_{Q'}(c, b) = I_Q(c, b)`，由无关选项独立性 `c F(Q) b`。
  have h₄ : voters Q' c b = voters Q c b := by
    ext i
    by_cases hi : i ∈ C
    · simp only [voters, mem_ofPred_eq, Q', hi, ↓reduceIte]
      exact iff_of_true (top3_ac he hac.symm hbc.symm hab) (hQ hi)
    · simp only [voters, mem_ofPred_eq, Q', hi, ↓reduceIte]
      by_cases hq : (Q i).rel c b
      · rw [ite_eq_left hq]
        exact iff_of_true (top3_ab he hbc.symm) hq
      · rw [ite_eq_right hq]
        exact iff_of_false (top3_not_ba he hbc) hq
  exact (hI Q' Q c b h₄).1 h₃

/-- 引理 42.1 第二步：`C` 对 `(a, b)` 弱决定，`a, b, c` 两两不同，则 `C` 对三元集 `{a, b, c}` 内的
六个有序对都弱决定。 -/
theorem weaklyDecides_triangle {e : X → ℕ} (he : Injective e) (hP : Pareto F) (hI : IIA F)
    {C : Set I} {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : WeaklyDecides F C a b) :
    WeaklyDecides F C a c ∧ WeaklyDecides F C c b ∧ WeaklyDecides F C b c ∧
      WeaklyDecides F C c a ∧ WeaklyDecides F C b a := by
  -- 由 `(a, b)` 得 `(a, c)`、`(c, b)`。
  have hac' := (decides_left he hP hI hab hac hbc h).weakly
  have hcb' := (decides_right he hP hI hab hac hbc h).weakly
  -- 由 `(a, c)` 和 `b` 得 `(b, c)`；由 `(c, b)` 和 `a` 得 `(c, a)`。
  have hbc' := (decides_right he hP hI hac hab hbc.symm hac').weakly
  have hca' := (decides_left he hP hI hbc.symm hac.symm hab.symm hcb').weakly
  -- 由 `(b, c)` 和 `a` 得 `(b, a)`。
  have hba' := (decides_left he hP hI hbc hab.symm hac.symm hbc').weakly
  exact ⟨hac', hcb', hbc', hca', hba'⟩

/-- 引理 42.1 第二步：`C` 对一对不同的选项 `(x, y)` 弱决定，则对每一对不同的选项都弱决定。 -/
theorem weaklyDecides_all {e : X → ℕ} (he : Injective e) (hX : AtLeastThree X) (hP : Pareto F)
    (hI : IIA F) {C : Set I} {x y : X} (hxy : x ≠ y) (h : WeaklyDecides F C x y) {u w : X}
    (huw : u ≠ w) : WeaklyDecides F C u w := by
  by_cases hux : u = x
  · rw [hux]
    by_cases hwy : w = y
    · rw [hwy]; exact h
    · -- 三元集 `{x, y, w}`。
      have hwx : w ≠ x := fun h' => huw (hux.trans h'.symm)
      exact (weaklyDecides_triangle he hP hI hxy (Ne.symm hwx) (Ne.symm hwy) h).1
  · by_cases huy : u = y
    · rw [huy]
      by_cases hwx : w = x
      · -- 三元集 `{x, y, c}`，`c ∉ {x, y}`。
        rw [hwx]
        obtain ⟨c, hcx, hcy⟩ := hX.exists_ne x y
        exact (weaklyDecides_triangle he hP hI hxy (Ne.symm hcx) (Ne.symm hcy) h).2.2.2.2
      · -- 三元集 `{x, y, w}`。
        have hwy : w ≠ y := fun h' => huw (huy.trans h'.symm)
        exact (weaklyDecides_triangle he hP hI hxy (Ne.symm hwx) (Ne.symm hwy) h).2.2.1
    · -- `u ∉ {x, y}`：由三元集 `{x, y, u}` 得 `(x, u)`、`(u, y)`、`(u, x)`。
      obtain ⟨hxu, huy', -, hux', -⟩ :=
        weaklyDecides_triangle he hP hI hxy (Ne.symm hux) (Ne.symm huy) h
      by_cases hwx : w = x
      · rw [hwx]; exact hux'
      · by_cases hwy : w = y
        · rw [hwy]; exact huy'
        · -- 再由三元集 `{x, u, w}` 得 `(u, w)`。
          exact (weaklyDecides_triangle he hP hI (Ne.symm hux) (Ne.symm hwx) huw hxu).2.2.1

/-- 引理 42.1（一次决定，处处决定）：设 `F` 满足 Pareto 条件和无关选项独立性。如果有偏好组合
`P` 和两个不同的选项 `x, y`，使 `I_P(x, y) = C` 并且 `x F(P) y`，那么 `C ∈ 𝒟_F`。 -/
theorem decisive_of_decides [Nonempty I] [Finite X] (hX : AtLeastThree X) (hP : Pareto F)
    (hI : IIA F) {C : Set I} {P : I → LO X} {x y : X} (hxy : x ≠ y) (hC : voters P x y = C)
    (hF : (F P).rel x y) : C ∈ decisive F := by
  obtain ⟨e, he⟩ := exists_rank (X := X)
  -- 由无关选项独立性，`P` 说明 `C` 对 `(x, y)` 弱决定。
  have h : WeaklyDecides F C x y := fun Q hQ => (hI P Q x y (hC.trans hQ.symm)).1 hF
  -- 第三步：对不同的 `u, w` 取 `c ∉ {u, w}`，由 `(u, c)` 和第一步得 `C` 对 `(u, w)` 决定。
  intro Q u w huw hCQ
  obtain ⟨c, hcu, hcw⟩ := hX.exists_ne u w
  have huc := weaklyDecides_all he hX hP hI hxy h (Ne.symm hcu)
  exact decides_left he hP hI (Ne.symm hcu) huw hcw huc Q hCQ

end Lemma

end AC.Ch42
