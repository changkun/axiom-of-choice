import Mathlib.Computability.Partrec
import Mathlib.Analysis.SpecificLimits.Basic
import AC.Ch28.Trees

/-!
# 第 28 章 Weihrauch 归约

定义 28.7 的算法和问题都在名字的层面写出。名字是自然数的序列 `ℕ → ℕ`。

* 算法由一个可计算函数 `k : List α → ℕ → Option ℕ` 给出（`Computable₂ k`，Mathlib 的可计算性）：
  读了输入的前 `ℓ` 项（列表 `pre p ℓ`，见 `AC.Ch28.Trees`）之后，`k (pre p ℓ) n = some v` 表示此时写出第 `n` 项 `v`，
  `none` 表示还要往下读。`Writes k p q` 说算法读入 `p` 写出 `q`：`q` 的第 `n` 项是使 `k (pre p ℓ) n`
  不为 `none` 的最小的 `ℓ` 处的值。所以 `q` 由 `p` 唯一确定，写出每一项之前只读了 `p` 的有限多项。
* 问题 `Problem` 由两个关系组成：`inst p` 说 `p` 是某个实例的名字，`sol p q` 说 `q` 是 `p` 所描述的
  实例的某个解的名字。

* 定义 28.7：`Writes`、`Problem`、`WeihrauchLE`。
* 定义 28.8：`LPO`、`LLPO`、`CN`、`CI`、`CK`，以及正文中自然数、`ℕ` 的子集、实数和 `[0,1]` 的闭子集的名字。
* 定理 28.6：`lpo_le_cN`、`not_cN_le_lpo`。
* 定理 28.7：第 1 条 `ChoiceChains`，第 2 条 `TreeChoice`，第 3 条 `IVTChoice`（都只有陈述）。
-/

namespace AC.Ch28

/-! ### 名字与算法 -/

/-- 定义 28.7：算法 `k` 读入 `p`，写出 `q`。`q` 的第 `n` 项在读了 `p` 的前 `ℓ` 项时写出，`ℓ` 是使
`k (pre p ℓ) n` 不为 `none` 的最小的数。 -/
def Writes {α : Type} (k : List α → ℕ → Option ℕ) (p : ℕ → α) (q : ℕ → ℕ) : Prop :=
  ∀ n, ∃ ℓ, k (pre p ℓ) n = some (q n) ∧ ∀ ℓ' < ℓ, k (pre p ℓ') n = none

/-- 定理 28.6 的证明用到：算法写出一项之前只读了有限多项。`k` 读了 `p` 的前 `m` 项时已写出第 `n` 项，
`p'` 的前 `m` 项与 `p` 相同，那么 `k` 读入 `p'` 时写出的第 `n` 项与读入 `p` 时相同。 -/
theorem Writes.eq_of_agree {α : Type} {k : List α → ℕ → Option ℕ} {p p' : ℕ → α} {q q' : ℕ → ℕ}
    (hq : Writes k p q) (hq' : Writes k p' q') {n m : ℕ} (hm : k (pre p m) n ≠ none)
    (h : ∀ i < m, p i = p' i) : q' n = q n := by
  obtain ⟨ℓ, hℓ, hmin⟩ := hq n
  obtain ⟨ℓ', hℓ', hmin'⟩ := hq' n
  have hℓm : ℓ ≤ m := by
    by_contra hc
    exact hm (hmin m (not_le.1 hc))
  rcases lt_trichotomy ℓ ℓ' with hlt | rfl | hlt
  · have := hmin' ℓ hlt
    rw [← pre_eq_of_agree h hℓm, hℓ] at this
    exact absurd this (Option.some_ne_none _)
  · rw [← pre_eq_of_agree h hℓm, hℓ] at hℓ'
    exact (Option.some.inj hℓ').symm
  · have := hmin ℓ' hlt
    rw [pre_eq_of_agree h (hlt.le.trans hℓm), hℓ'] at this
    exact absurd this (Option.some_ne_none _)

/-- 定义 28.7 之前：问题。`inst p` 说 `p` 是某个实例的名字；`sol p q` 说 `q` 是 `p` 所描述的实例的
某个解的名字。 -/
structure Problem where
  /-- `p` 是某个实例的名字。 -/
  inst : (ℕ → ℕ) → Prop
  /-- `q` 是 `p` 所描述的实例的某个解的名字。 -/
  sol : (ℕ → ℕ) → (ℕ → ℕ) → Prop

/-- 定义 28.7：Weihrauch 归约 `f ≤_W g`。有算法 `K`、`H`：对 `f` 的每个实例的每个名字 `p`，`K` 把 `p`
变成 `g` 的某个实例的名字 `r`；对这个实例的每个解的每个名字 `q`，`H` 读入 `p` 和 `q`（逐项配成对），
写出 `p` 所描述的实例的一个解的名字。 -/
def WeihrauchLE (f g : Problem) : Prop :=
  ∃ (K : List ℕ → ℕ → Option ℕ) (H : List (ℕ × ℕ) → ℕ → Option ℕ),
    Computable₂ K ∧ Computable₂ H ∧
    ∀ p, f.inst p → ∃ r, Writes K p r ∧ g.inst r ∧
      ∀ q, g.sol r q → ∃ s, Writes H (fun n => (p n, q n)) s ∧ f.sol p s

/-- 定理 28.7 第 1 条：`f <_W g`，即 `f ≤_W g` 而 `g ≰_W f`。 -/
def WeihrauchLT (f g : Problem) : Prop := WeihrauchLE f g ∧ ¬ WeihrauchLE g f

/-- 定义 28.7：每个问题都能 Weihrauch 归约到它自己，`K` 照抄输入，`H` 照抄解的名字。 -/
theorem weihrauchLE_refl (f : Problem) : WeihrauchLE f f := by
  refine ⟨fun σ n => σ[n]?, fun σ n => (σ[n]?).map Prod.snd, Primrec.list_getElem?.to_comp,
    (Primrec.option_map Primrec.list_getElem? (Primrec.snd.comp Primrec.snd).to₂).to_comp,
    fun p hp => ⟨p, fun n => ⟨n + 1, by simp, fun ℓ' h => by simp; omega⟩, hp,
      fun q hq => ⟨q, fun n => ⟨n + 1, by simp, fun ℓ' h => by simp; omega⟩, hq⟩⟩⟩

/-! ### 定义 28.8 的问题 -/

/-- 可计算分析一段：自然数 `a` 的名字是常数序列 `a, a, a, …`。 -/
def NatName (q : ℕ → ℕ) (a : ℕ) : Prop := ∀ n, q n = a

/-- 可计算分析一段：`ℕ` 的子集 `A` 的名字是序列 `p`，`n ∉ A` 当且仅当 `n + 1` 在 `p` 中出现。 -/
def SetName (p : ℕ → ℕ) (A : Set ℕ) : Prop := ∀ n, n ∉ A ↔ ∃ k, p k = n + 1

/-- 可计算分析一段：每个序列都是某个集合的名字，即没有在其中以 `n + 1` 出现的那些 `n` 组成的集合。 -/
theorem setName_self (p : ℕ → ℕ) : SetName p {n | ∀ k, p k ≠ n + 1} := by
  intro n
  simp

/-- 可计算分析一段：一个序列至多是一个集合的名字。 -/
theorem SetName.eq {p : ℕ → ℕ} {A : Set ℕ} (h : SetName p A) : A = {n | ∀ k, p k ≠ n + 1} := by
  ext n
  have := h n
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hn k hk
    exact (this.2 ⟨k, hk⟩) hn
  · intro hn
    by_contra hc
    obtain ⟨k, hk⟩ := this.1 hc
    exact hn k hk

/-- 定义 28.8 第 1 条：LPO。实例是任意的 `p ∈ ℕ^ℕ`，它就是自己的名字；有 `n` 使 `p(n) = 0` 时解是 `0`，
否则解是 `1`。 -/
def LPO : Problem where
  inst _ := True
  sol p q := ((∃ n, p n = 0) ∧ NatName q 0) ∨ ((∀ n, p n ≠ 0) ∧ NatName q 1)

/-- 定义 28.8 第 2 条：LLPO。实例是至多有一项不为 `0` 的 `p ∈ ℕ^ℕ`；偶数位上全为 `0` 时 `0` 是解，
奇数位上全为 `0` 时 `1` 是解。 -/
def LLPO : Problem where
  inst p := ∀ m n, p m ≠ 0 → p n ≠ 0 → m = n
  sol p q := ((∀ n, p (2 * n) = 0) ∧ NatName q 0) ∨ ((∀ n, p (2 * n + 1) = 0) ∧ NatName q 1)

/-- 定义 28.8 第 3 条：离散选择 `C_ℕ`。实例是 `ℕ` 的非空子集 `A`，解是 `A` 的任意一个元素。 -/
def CN : Problem where
  inst p := ∃ A, SetName p A ∧ A.Nonempty
  sol p q := ∃ A, SetName p A ∧ ∃ a ∈ A, NatName q a

/-- 可计算分析一段：第 `n` 个有理数。`n` 拆成 `((i, j), d)`（Mathlib 的 `Nat.unpair`），对应
`(i - j)/(d + 1)`；每个有理数都有编号。 -/
def ratOf (n : ℕ) : ℚ := ((n.unpair.1.unpair.1 : ℚ) - n.unpair.1.unpair.2) / (n.unpair.2 + 1)

/-- 例 28.1 第 4 条：实数 `x` 的名字 `p`。有理数列 `q_k = ratOf (p k)` 满足 `k < l` 时
`|q_k - q_l| < 2^{-k}`，并且收敛到 `x`。 -/
def RealName (p : ℕ → ℕ) (x : ℝ) : Prop :=
  (∀ k l, k < l → |(ratOf (p k) : ℝ) - ratOf (p l)| < (2⁻¹ : ℝ) ^ k) ∧
    Filter.Tendsto (fun k => (ratOf (p k) : ℝ)) Filter.atTop (nhds x)

/-- 可计算分析一段：`[0,1]` 的闭子集 `A` 的名字 `p`。第 `k` 项 `p k` 拆成 `(a, b)`，给出有理端点的
开区间 `(ratOf a, ratOf b)`；`A` 恰好由 `[0,1]` 中不被这些开区间盖住的点组成。 -/
def ClosedName (p : ℕ → ℕ) (A : Set ℝ) : Prop :=
  A = Set.Icc 0 1 \ ⋃ k, Set.Ioo (ratOf (p k).unpair.1 : ℝ) (ratOf (p k).unpair.2)

/-- 定义 28.8 第 4 条：区间选择 `C_I`。实例是 `[0,1]` 的非空闭区间 `[a, b]`，`a ≤ b`，解是其中任意一点。 -/
def CI : Problem where
  inst p := ∃ A, ClosedName p A ∧ ∃ a b, a ≤ b ∧ A = Set.Icc a b
  sol p q := ∃ A, ClosedName p A ∧ ∃ x ∈ A, RealName q x

/-- 定义 28.8 第 4 条：紧选择 `C_K`。实例是 `[0,1]` 的非空紧子集，即非空闭子集，解是其中任意一点。 -/
def CK : Problem where
  inst p := ∃ A, ClosedName p A ∧ A.Nonempty
  sol p q := ∃ A, ClosedName p A ∧ ∃ x ∈ A, RealName q x

/-! ### 定理 28.6 -/

/-- 定理 28.6 前一半的算法 `K`。读了 `p` 的前 `ℓ` 项（列表 `σ`）后，若 `n < ℓ` 就写出第 `n` 项。
`x` 是 `σ` 中第一个 `0` 的位置（没有时是 `σ` 的长度）；`x ≤ n < 2x` 时第 `n` 项是 `n - x + 1`，
否则是 `0`。也就是说，读到第一个 `p(x) = 0` 时依次写出 `1, 2, …, x`，排除 `0, …, x-1`，其余各项写 `0`。 -/
def lpoK (σ : List ℕ) (n : ℕ) : Option ℕ :=
  if n < σ.length then
    some (if σ.findIdx (· == 0) ≤ n ∧ n < 2 * σ.findIdx (· == 0) then n - σ.findIdx (· == 0) + 1
      else 0)
  else none

/-- 定理 28.6 前一半的算法 `H`。输入是 `p` 与 `y ∈ A_p` 的名字配成的对，`y` 是第一个对的第二个分量；
读了 `y + 1` 项以后检查 `p(0), …, p(y)` 中有没有 `0`：有就写 `0`，没有就写 `1`。 -/
def lpoH (σ : List (ℕ × ℕ)) (_ : ℕ) : Option ℕ :=
  if σ.headI.2 < σ.length then some (if σ.findIdx (fun c => c.1 == 0) ≤ σ.headI.2 then 0 else 1)
  else none

/-- 定理 28.6：`lpoK` 可计算。 -/
theorem lpoK_computable : Computable₂ lpoK := by
  have hidx : Primrec fun x : List ℕ × ℕ => x.1.findIdx (· == 0) :=
    Primrec.list_findIdx Primrec.fst (Primrec.beq.comp Primrec.snd (Primrec.const 0)).to₂
  refine Primrec₂.to_comp ?_
  exact Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.list_length.comp Primrec.fst))
    (Primrec.option_some.comp
      (Primrec.ite ((Primrec.nat_le.comp hidx Primrec.snd).and
          (Primrec.nat_lt.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) hidx)))
        (Primrec.succ.comp (Primrec.nat_sub.comp Primrec.snd hidx)) (Primrec.const 0)))
    (Primrec.const none)

/-- 定理 28.6：`lpoH` 可计算。 -/
theorem lpoH_computable : Computable₂ lpoH := by
  have hy : Primrec fun x : List (ℕ × ℕ) × ℕ => x.1.headI.2 :=
    Primrec.snd.comp (Primrec.list_headI.comp Primrec.fst)
  have hidx : Primrec fun x : List (ℕ × ℕ) × ℕ => x.1.findIdx (fun c => c.1 == 0) :=
    Primrec.list_findIdx Primrec.fst
      (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0)).to₂
  refine Primrec₂.to_comp ?_
  exact Primrec.ite (Primrec.nat_lt.comp hy (Primrec.list_length.comp Primrec.fst))
    (Primrec.option_some.comp
      (Primrec.ite (Primrec.nat_le.comp hidx hy) (Primrec.const 0) (Primrec.const 1)))
    (Primrec.const none)

/-- 定理 28.6 前一半：`LPO ≤_W C_ℕ`。照正文的证明：`K` 把 `p` 变成 `A_p = {y : y ≥ x}` 的名字，`x` 是使
`p(x) = 0` 的最小的数，没有这样的数时 `A_p = ℕ`；`H` 读入 `p` 和 `y ∈ A_p`，检查 `p(0), …, p(y)`。 -/
theorem lpo_le_cN : WeihrauchLE LPO CN := by
  classical
  refine ⟨lpoK, lpoH, lpoK_computable, lpoH_computable, fun p _ => ?_⟩
  -- `r` 是 `K` 读入 `p` 写出的序列：第 `n` 项在读了 `n + 1` 项时写出。
  set r : ℕ → ℕ := fun n =>
    if (pre p (n + 1)).findIdx (· == 0) ≤ n ∧ n < 2 * (pre p (n + 1)).findIdx (· == 0) then
      n - (pre p (n + 1)).findIdx (· == 0) + 1 else 0 with hr_def
  have hr : Writes lpoK p r := fun n =>
    ⟨n + 1, by simp [lpoK, hr_def], fun ℓ' h => by simp [lpoK]; omega⟩
  -- `r` 排除的数恰好是第一个 `0` 之前的那些位置。
  have key : ∀ y, (∃ k, r k = y + 1) ↔ (∃ j, p j = 0) ∧ ∀ j ≤ y, p j ≠ 0 := by
    intro y
    constructor
    · rintro ⟨k, hk⟩
      simp only [hr_def] at hk
      split_ifs at hk with hc
      · set x := (pre p (k + 1)).findIdx (· == 0) with hx
        have hlt : x < (pre p (k + 1)).length := by simp; omega
        have hx0 : p x = 0 := by
          have := List.findIdx_getElem (w := hlt)
          simpa using this
        refine ⟨⟨x, hx0⟩, fun j hj hj0 => ?_⟩
        have hjx : j < x := by omega
        have := List.not_of_lt_findIdx hjx
        simp [hj0] at this
    · rintro ⟨⟨j, hj⟩, hy⟩
      -- `x` 是第一个 `0`，`y < x`，取 `k = x + y`。
      let x := Nat.find (⟨j, hj⟩ : ∃ j, p j = 0)
      have hx0 : p x = 0 := Nat.find_spec (⟨j, hj⟩ : ∃ j, p j = 0)
      have hxmin : ∀ i < x, p i ≠ 0 := fun i hi => Nat.find_min (⟨j, hj⟩ : ∃ j, p j = 0) hi
      have hyx : y < x := by
        by_contra hc
        exact hy x (not_lt.1 hc) hx0
      have hidx : (pre p (x + y + 1)).findIdx (· == 0) = x := by
        rw [List.findIdx_eq (by simp only [length_pre]; omega)]
        refine ⟨by simp [hx0], fun i hi => ?_⟩
        simp [hxmin i hi]
      refine ⟨x + y, ?_⟩
      simp only [hr_def, hidx]
      rw [ite_eq_left ⟨by omega, by omega⟩]
      omega
  refine ⟨r, hr, ⟨_, setName_self r, ?_⟩, ?_⟩
  · -- `A_p` 非空。
    by_cases h0 : ∃ j, p j = 0
    · obtain ⟨j, hj⟩ := h0
      refine ⟨j, fun k hk => ?_⟩
      exact ((key j).1 ⟨k, hk⟩).2 j le_rfl hj
    · refine ⟨0, fun k hk => ?_⟩
      exact h0 ((key 0).1 ⟨k, hk⟩).1
  · rintro q ⟨A, hA, y, hy, hq⟩
    have hyA : ¬ ∃ k, r k = y + 1 := fun h => (hA y).2 h hy
    refine ⟨fun _ => if ∃ j ≤ y, p j = 0 then 0 else 1, fun n => ⟨y + 1, ?_, fun ℓ' h => ?_⟩, ?_⟩
    · have hhead : (pre (fun n => (p n, q n)) (y + 1)).headI = (p 0, y) := by
        rw [headI_pre _ (Nat.succ_pos y), hq 0]
      have hiff := findIdx_pre_le (fun n => (p n, q n)) (fun c => c.1 == 0) (Nat.lt_succ_self y)
      simp only [lpoH, hhead, length_pre, Nat.lt_succ_self, ite_true]
      simp only [beq_iff_eq] at hiff
      by_cases hc : ∃ j ≤ y, p j = 0
      · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc (hiff.1 h)), ite_eq_right hc]
    · rcases Nat.eq_zero_or_pos ℓ' with rfl | hpos
      · simp [lpoH, pre]
      · simp only [lpoH, headI_pre _ hpos, hq 0, length_pre]
        rw [ite_eq_right (by omega)]
    · by_cases h0 : ∃ j, p j = 0
      · have : ∃ j ≤ y, p j = 0 := by
          by_contra hc
          push Not at hc
          exact hyA ((key y).2 ⟨h0, hc⟩)
        exact Or.inl ⟨h0, fun _ => ite_eq_left this⟩
      · push Not at h0
        have : ¬ ∃ j ≤ y, p j = 0 := fun ⟨j, _, hj⟩ => h0 j hj
        exact Or.inr ⟨h0, fun _ => ite_eq_right this⟩

/-- 定理 28.6 后一半：`C_ℕ ≰_W LPO`。照正文的证明：由全 `0` 序列 `p₀` 出发，每次在 `H` 写出答案之前
没有读到的位置排除 `H` 给出的数，得到 `p₁`、`p₂`；`LPO` 的回答只有 `0` 和 `1` 两种，到 `p₂` 时 `H`
只能重复已经被排除的答案。 -/
theorem not_cN_le_lpo : ¬ WeihrauchLE CN LPO := by
  classical
  rintro ⟨K, H, -, -, hKH⟩
  -- 对 `C_ℕ` 的每个实例的名字 `p`，`LPO` 对 `K` 的输出的回答 `b` 是 `0` 或 `1`；`H` 读入 `p` 和 `b` 的
  -- 常数序列，写出 `A_p` 的一个元素 `s(0)` 的名字。
  have answer : ∀ p, CN.inst p → ∃ b, (b = 0 ∨ b = 1) ∧
      ∃ s, Writes H (fun n => (p n, b)) s ∧ ∀ k, p k ≠ s 0 + 1 := by
    intro p hp
    obtain ⟨r, -, -, hsol⟩ := hKH p hp
    have hb : ∃ b, (b = 0 ∨ b = 1) ∧ LPO.sol r (fun _ => b) := by
      by_cases h0 : ∃ n, r n = 0
      · exact ⟨0, Or.inl rfl, Or.inl ⟨h0, fun _ => rfl⟩⟩
      · push Not at h0
        exact ⟨1, Or.inr rfl, Or.inr ⟨h0, fun _ => rfl⟩⟩
    obtain ⟨b, hb01, hb⟩ := hb
    obtain ⟨s, hs, A, hA, a, ha, hsa⟩ := hsol _ hb
    refine ⟨b, hb01, s, hs, fun k hk => ?_⟩
    rw [hsa 0] at hk
    exact (hA a).2 ⟨k, hk⟩ ha
  -- `H` 写出答案之前只读了有限多项。
  have cont : ∀ (p p' : ℕ → ℕ) (b : ℕ) (s s' : ℕ → ℕ) (m : ℕ), Writes H (fun n => (p n, b)) s →
      Writes H (fun n => (p' n, b)) s' → H (pre (fun n => (p n, b)) m) 0 ≠ none →
      (∀ i < m, p i = p' i) → s' 0 = s 0 := by
    intro p p' b s s' m hs hs' hm h
    exact hs.eq_of_agree hs' hm fun i hi => by simp [h i hi]
  have inst_of : ∀ (p : ℕ → ℕ) (a : ℕ), (∀ k, p k ≠ a + 1) → CN.inst p :=
    fun p a ha => ⟨_, setName_self p, a, ha⟩
  -- 第 0 步：`p₀` 是全 `0` 序列，`A₀ = ℕ`。
  let p₀ : ℕ → ℕ := fun _ => 0
  obtain ⟨b₀, hb₀, s₀, hs₀, -⟩ := answer p₀ (inst_of p₀ 0 fun k => by simp [p₀])
  obtain ⟨m₀, hm₀, -⟩ := hs₀ 0
  -- 第 1 步：在位置 `m₀` 排除 `n₀ = s₀(0)`。
  let p₁ : ℕ → ℕ := fun i => if i = m₀ then s₀ 0 + 1 else 0
  have hp₁ : ∀ k, p₁ k ≠ s₀ 0 + 1 + 1 := fun k => by simp only [p₁]; split_ifs <;> omega
  obtain ⟨b₁, hb₁, s₁, hs₁, hA₁⟩ := answer p₁ (inst_of p₁ _ hp₁)
  have hn₁ : s₁ 0 ≠ s₀ 0 := fun h => hA₁ m₀ (by simp [p₁, h])
  have hb₀₁ : b₁ ≠ b₀ := by
    rintro rfl
    exact hn₁ (cont p₀ p₁ b₁ s₀ s₁ m₀ hs₀ hs₁ (by rw [hm₀]; simp)
      fun i hi => by simp [p₀, p₁, hi.ne])
  obtain ⟨m₁, hm₁, -⟩ := hs₁ 0
  -- 第 2 步：在位置 `M = max m₁ (m₀ + 1)` 排除 `n₁ = s₁(0)`。
  let M := max m₁ (m₀ + 1)
  let p₂ : ℕ → ℕ := fun i => if i < M then p₁ i else if i = M then s₁ 0 + 1 else 0
  have hp₂ : ∀ k, p₂ k ≠ s₀ 0 + s₁ 0 + 1 + 1 := fun k => by
    simp only [p₂, p₁]
    split_ifs <;> omega
  obtain ⟨b₂, hb₂, s₂, hs₂, hA₂⟩ := answer p₂ (inst_of p₂ _ hp₂)
  have hn₂₀ : s₂ 0 ≠ s₀ 0 := fun h => hA₂ m₀ (by
    have : m₀ < M := lt_of_lt_of_le (Nat.lt_succ_self m₀) (le_max_right _ _)
    simp [p₂, p₁, this, h])
  have hn₂₁ : s₂ 0 ≠ s₁ 0 := fun h => hA₂ M (by simp [p₂, h])
  rcases (show b₂ = b₀ ∨ b₂ = b₁ by omega) with rfl | rfl
  · refine hn₂₀ (cont p₀ p₂ b₂ s₀ s₂ m₀ hs₀ hs₂ (by rw [hm₀]; simp) fun i hi => ?_)
    have : i < M := lt_of_lt_of_le (hi.trans (Nat.lt_succ_self m₀)) (le_max_right _ _)
    simp [p₀, p₂, p₁, this, hi.ne]
  · refine hn₂₁ (cont p₁ p₂ b₂ s₁ s₂ m₁ hs₁ hs₂ (by rw [hm₁]; simp) fun i hi => ?_)
    have : i < M := lt_of_lt_of_le hi (le_max_left _ _)
    simp [p₂, this]

/-! ### 定理 28.7 -/

/-- 定理 28.7 第 1 条：`LLPO <_W C_I <_W C_K`，`LLPO <_W LPO <_W C_ℕ`，`C_ℕ` 与 `C_K` 互相都不能
Weihrauch 归约到对方。 -/
def ChoiceChains : Prop :=
  WeihrauchLT LLPO CI ∧ WeihrauchLT CI CK ∧ WeihrauchLT LLPO LPO ∧ WeihrauchLT LPO CN ∧
    ¬ WeihrauchLE CN CK ∧ ¬ WeihrauchLE CK CN

/-- 定理 28.7 第 2 条：树 `T ⊆ ℕ^{<ℕ}` 的名字。有限序列按 Mathlib 的编号 `Denumerable.ofNat (List ℕ)` 编成
自然数，树就是一个自然数集合，它的名字是 `ℕ` 的这个子集的名字（`SetName`）。 -/
def TreeName (p : ℕ → ℕ) (T : Set (List ℕ)) : Prop :=
  SetName p {n | Denumerable.ofNat (List ℕ) n ∈ T}

/-- 定理 28.7 第 2 条：以有无穷多个元素的二叉树为实例、以它的枝为解的问题。枝 `g ∈ ℕ^ℕ` 就是自己的名字。 -/
def WKLProblem : Problem where
  inst p := ∃ T, TreeName p T ∧ IsTree T ∧ IsBinary T ∧ T.Infinite
  sol p q := ∃ T, TreeName p T ∧ IsBranch T q

/-- 定理 28.7 第 2 条：二叉树的枝的问题与 `C_K` 互相 Weihrauch 归约。 -/
def TreeChoice : Prop := WeihrauchLE WKLProblem CK ∧ WeihrauchLE CK WKLProblem

/-- 定理 28.7 第 3 条：编号为 `n` 的有理顶点列表 `(u₀, v₀), …, (u_k, v_k)`。 -/
def ratPairs (n : ℕ) : List (ℚ × ℚ) :=
  (Denumerable.ofNat (List (ℕ × ℕ)) n).map fun c => (ratOf c.1, ratOf c.2)

/-- 定理 28.7 第 3 条：顶点列表给出 `[0,1]` 上的有理折线，即 `0 = u₀ < u₁ < … < u_k = 1`。 -/
def IsPolygon (l : List (ℚ × ℚ)) : Prop :=
  (l.map Prod.fst).head? = some 0 ∧ (l.map Prod.fst).getLast? = some 1 ∧
    (l.map Prod.fst).Pairwise (· < ·)

/-- 定理 28.7 第 3 条：以 `(u₀, v₀), …, (u_k, v_k)` 为顶点的折线在 `x` 处的值；`x ∈ [u_i, u_{i+1}]` 时它是
连接 `(u_i, v_i)` 与 `(u_{i+1}, v_{i+1})` 的线段在 `x` 处的值。 -/
noncomputable def polyVal : List (ℚ × ℚ) → ℝ → ℝ
  | [] => fun _ => 0
  | [(_, v)] => fun _ => (v : ℝ)
  | (u₀, v₀) :: (u₁, v₁) :: rest => fun x =>
      if x ≤ (u₁ : ℝ) then (v₀ : ℝ) + ((v₁ : ℝ) - v₀) * (x - u₀) / ((u₁ : ℝ) - u₀)
      else polyVal ((u₁, v₁) :: rest) x

/-- 定理 28.7 第 3 条：连续函数 `f : [0,1] → ℝ` 的名字，Weihrauch 的 Cauchy 表示 `δ_C`：一列有理折线
`P_k`，`k < i` 时 `P_i` 与 `P_k` 在 `[0,1]` 上处处相差小于 `2^{-k}`，`f` 与 `P_k` 处处相差不超过 `2^{-k}`。
`f` 在 `[0,1]` 以外的值不起作用。 -/
def FunName (p : ℕ → ℕ) (f : ℝ → ℝ) : Prop :=
  (∀ k, IsPolygon (ratPairs (p k))) ∧
  (∀ k i, k < i → ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |polyVal (ratPairs (p i)) x - polyVal (ratPairs (p k)) x| < (2⁻¹ : ℝ) ^ k) ∧
  ∀ k, ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - polyVal (ratPairs (p k)) x| ≤ (2⁻¹ : ℝ) ^ k

/-- 定理 28.7 第 3 条：以满足 `f(0) f(1) < 0` 的连续函数 `f : [0,1] → ℝ` 为实例、以它在 `[0,1]` 中的零点
为解的问题。实例只要求 `f` 有名字；有名字的 `f` 是折线的一致极限，所以在 `[0,1]` 上连续。 -/
def IVTProblem : Problem where
  inst p := ∃ f, FunName p f ∧ f 0 * f 1 < 0
  sol p q := ∃ f, FunName p f ∧ ∃ x ∈ Set.Icc (0 : ℝ) 1, f x = 0 ∧ RealName q x

/-- 定理 28.7 第 3 条：这个问题与 `C_I` 互相 Weihrauch 归约。 -/
def IVTChoice : Prop := WeihrauchLE IVTProblem CI ∧ WeihrauchLE CI IVTProblem

end AC.Ch28
