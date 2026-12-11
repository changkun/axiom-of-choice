import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.EquivFin
import AC.Ch02.Dedekind
import AC.Ch27.Conservativity

/-!
# 第 36 章 公理的辩护

本文件建立在 Mathlib 上，命题 36.3 的部分还建立在数理逻辑库 Foundation 上。它们到处使用 Lean 内置的
选择公理 `Classical.choice`，所以这里 Lean 一般不检查选择公理的使用；命题 36.2 的证明是例外，见下。

* 命题 36.1：两个方向都按正文。集合写成类型 `X`，有限是 Mathlib 的 `Finite X`（定义 0.5.2），
  线序是关系 `r` 连同 `IsLinearOrder X r`（第 0.3 节）。反方向中的 `G` 和 `F` 由规则写出：
  `X \ Y` 的最小元组成的集合，没有选取。
* 命题 36.2：Zermelo 的第 2 条是假设 `ZermeloSecond`，结论是以 `ℕ` 为指标的二元集族的选择函数，
  二元集族和选择函数的写法与命题 2.1 相同。证明照正文用 `A_n = {n} × P_n`、`B_n = {n} × {0, 1}`，`c(n)` 由规则写出。
  这个证明的公理报告只有 `propext` 和 `Quot.sound`：它没有用 `Classical.choice`，选择函数来自假设给出的双射。
* 命题 36.3：第 1 条第一句是第 27 章的 `AC.Ch27.ConservativeArithmetic`（只有陈述）的特殊情形，
  `zfc_conservative_of_conservativeArithmetic` 写出这一步。`Con(ZF)` 和 `Con(ZFC)` 写不成集合论的句子，
  其余三句没有 Lean 声明。
* `Exercises`：习题 36.8 的解答。
-/

namespace AC.Ch36

universe u

/-! ## 命题 36.1 -/

section MinMax

variable {X : Type u}

/-- 命题 36.1：`X` 上的关系 `r` 使 `X` 的每个非空子集都有最小元和最大元（第 0.3 节）。 -/
def HasMinMax (r : X → X → Prop) : Prop :=
  ∀ S : Set X, S.Nonempty → (∃ a ∈ S, ∀ x ∈ S, r a x) ∧ (∃ b ∈ S, ∀ x ∈ S, r x b)

/-- 命题 36.1 的证明：线序中每个非空有限子集都有最大元，对元素个数归纳。 -/
theorem exists_greatest_of_finite {α : Type u} [LinearOrder α] (S : Set α) (hS : S.Finite)
    (hne : S.Nonempty) : ∃ b ∈ S, ∀ x ∈ S, x ≤ b := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact absurd hne Set.not_nonempty_empty
  | @insert a s _ _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · -- 只有一个元素 `a`。
      refine ⟨a, Set.mem_insert a ∅, fun x hx => ?_⟩
      rw [Set.mem_insert_iff] at hx
      rcases hx with rfl | hx
      · exact le_rfl
      · exact absurd hx (Set.notMem_empty x)
    · -- `s` 有最大元 `b`，比较 `a` 与 `b`。
      obtain ⟨b, hb, hmax⟩ := ih hs
      rcases le_total a b with hab | hba
      · refine ⟨b, Set.mem_insert_of_mem a hb, fun x hx => ?_⟩
        rcases hx with rfl | hx
        · exact hab
        · exact hmax x hx
      · refine ⟨a, Set.mem_insert a s, fun x hx => ?_⟩
        rcases hx with rfl | hx
        · exact le_rfl
        · exact (hmax x hx).trans hba

/-- 命题 36.1 正方向：有限集 `X` 上有这样的线序。取双射 `e : X ≃ Fin n`，把 `n = {0, …, n-1}`
上的顺序沿 `e` 搬到 `X` 上：最小元由 `ℕ` 的良序（定理 0.4.4，Mathlib 的 `WellFounded.has_min`）
得到，最大元由 `exists_greatest_of_finite` 得到。 -/
theorem hasMinMax_of_finite (hX : Finite X) :
    ∃ r : X → X → Prop, IsLinearOrder X r ∧ HasMinMax r := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  refine ⟨fun x y => e x ≤ e y, ?_, fun S hS => ⟨?_, ?_⟩⟩
  · exact { refl := fun x => le_refl (e x), trans := fun _ _ _ => le_trans,
            antisymm := fun _ _ h₁ h₂ => e.injective (le_antisymm h₁ h₂),
            total := fun x y => le_total (e x) (e y) }
  · obtain ⟨_, ⟨x, hx, rfl⟩, ha⟩ := WellFounded.has_min wellFounded_lt (e '' S) (hS.image e)
    exact ⟨x, hx, fun y hy => not_lt.1 (ha (e y) ⟨y, hy, rfl⟩)⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, hb⟩ :=
      exists_greatest_of_finite (e '' S) (Set.toFinite _) (hS.image e)
    exact ⟨x, hx, fun y hy => hb (e y) ⟨y, hy, rfl⟩⟩

variable (r : X → X → Prop)

/-- 命题 36.1 的证明：`X \ Y` 的最小元组成的集合。`X \ Y` 非空时它是 `{min (X \ Y)}`，
否则是空集；它由公式写出，没有选取。 -/
def leastOutside (Y : Set X) : Set X := {x | x ∉ Y ∧ ∀ y, y ∉ Y → r x y}

/-- 命题 36.1 的证明中的 `G`：`G(Y) = Y ∪ {min (X \ Y)}`，`X \ Y` 为空时 `G(Y) = Y`。 -/
def grow (Y : Set X) : Set X := Y ∪ leastOutside r Y

/-- 命题 36.1 的证明中由递归定理得到的 `F`：`F(0) = {min X}`，`F(k + 1) = G(F(k))`。 -/
def stage : ℕ → Set X
  | 0 => leastOutside r ∅
  | k + 1 => grow r (stage k)

variable {r}

/-- 命题 36.1 的证明：由反对称性，`X \ Y` 的最小元至多有一个。 -/
theorem leastOutside_subsingleton (hr : IsLinearOrder X r) (Y : Set X) :
    (leastOutside r Y).Subsingleton :=
  fun _ hx _ hy => antisymm (hx.2 _ hy.1) (hy.2 _ hx.1)

/-- 命题 36.1 的证明：每个 `F(k)` 都是有限集。 -/
theorem stage_finite (hr : IsLinearOrder X r) (k : ℕ) : (stage r k).Finite := by
  induction k with
  | zero => exact (leastOutside_subsingleton hr ∅).finite
  | succ k ih => exact ih.union (leastOutside_subsingleton hr _).finite

/-- 命题 36.1 的证明：`F(k)` 的每个元素都不大于 `X \ F(k)` 的每个元素；两者不相等，所以是小于。 -/
theorem stage_le (k : ℕ) : ∀ x ∈ stage r k, ∀ y, y ∉ stage r k → r x y := by
  induction k with
  | zero => exact fun x hx y _ => hx.2 y (Set.notMem_empty y)
  | succ k ih =>
    intro x hx y hy
    -- `y ∉ F(k + 1)`，所以 `y ∉ F(k)`。
    have hy' : y ∉ stage r k := fun h => hy (Or.inl h)
    rcases hx with hx | hx
    · exact ih x hx y hy'
    · exact hx.2 y hy'

/-- 命题 36.1 反方向：`X` 上有线序 `r`，使 `X` 的每个非空子集都有最小元和最大元，则 `X` 有限。
假设 `X` 无穷，令 `S = ⋃ F(k)`，`S` 的最大元 `y` 属于某个 `F(k)`，`X \ F(k)` 的最小元 `z` 属于
`F(k + 1) ⊆ S`，并且 `y < z`，矛盾。 -/
theorem finite_of_hasMinMax (hr : IsLinearOrder X r) (h : HasMinMax r) : Finite X := by
  by_contra hX
  -- `X` 非空，否则 `X` 有限。
  have hne : (Set.univ : Set X).Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty, Set.univ_eq_empty_iff] at h0
    exact hX (Finite.of_subsingleton)
  -- `S = ⋃ F(k)` 非空：`min X` 属于 `F(0)`。
  obtain ⟨m, -, hm⟩ := (h Set.univ hne).1
  have hS : (⋃ k, stage r k).Nonempty :=
    ⟨m, Set.mem_iUnion.2 ⟨0, fun h0 => h0, fun y _ => hm y trivial⟩⟩
  -- `S` 的最大元 `y` 属于某个 `F(k)`。
  obtain ⟨y, hyS, hy⟩ := (h _ hS).2
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hyS
  -- `F(k)` 有限，`X` 无穷，所以 `X \ F(k)` 非空，它的最小元 `z` 属于 `F(k + 1) ⊆ S`。
  have hc : (stage r k)ᶜ.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hc
    exact hX (Set.finite_univ_iff.1 (hc ▸ stage_finite hr k))
  obtain ⟨z, hz, hzmin⟩ := (h _ hc).1
  have hzS : z ∈ ⋃ k, stage r k :=
    Set.mem_iUnion.2 ⟨k + 1, Or.inr ⟨hz, fun x hx => hzmin x hx⟩⟩
  -- `z ≤ y`，又 `y ≤ z` 并且 `y ∈ F(k)`、`z ∉ F(k)`，矛盾。
  have hyz : y = z := antisymm (stage_le k y hk z hz) (hy z hzS)
  exact hz (hyz ▸ hk)

/-- 命题 36.1：集合 `X` 是有限集，当且仅当 `X` 上有一个线序，使 `X` 的每个非空子集都有最小元和最大元。 -/
theorem finite_iff_hasMinMax (X : Type u) :
    Finite X ↔ ∃ r : X → X → Prop, IsLinearOrder X r ∧ HasMinMax r :=
  ⟨hasMinMax_of_finite, fun ⟨_, hr, h⟩ => finite_of_hasMinMax hr h⟩

end MinMax

/-! ## 命题 36.2 -/

/-- 命题 36.2 的假设（Zermelo 的第 2 条，对以 `ℕ` 为指标的族）：`A n` 都是类型 `α` 的子集，`B n` 都是
类型 `β` 的子集；只要每一族中的集合两两不相交（`A m ∩ A n = ∅`），并且对每个 `n` 都有 `A n ≈ B n`，
就有 `⋃ A n ≈ ⋃ B n`。 -/
def ZermeloSecond : Prop :=
  ∀ {α β : Type u} (A : ℕ → Set α) (B : ℕ → Set β),
    (∀ m n, m ≠ n → A m ∩ A n = ∅) → (∀ m n, m ≠ n → B m ∩ B n = ∅) →
    (∀ n, Nonempty (A n ≃ B n)) → Nonempty (↥(⋃ n, A n) ≃ ↥(⋃ n, B n))

section Socks

variable {α : Type u} (P : ℕ → Set α)

/-- 命题 36.2 的证明中的 `A_n = {n} × P_n`，`ℕ × α` 的子集。 -/
def pairA (n : ℕ) : Set (ℕ × α) := {p | p.1 = n ∧ p.2 ∈ P n}

/-- 命题 36.2 的证明中的 `B_n = {n} × {0, 1}`。`{0, 1}` 写成 `Fin 2`，`ULift` 把它放到 `α` 所在的层。 -/
def pairB (n : ℕ) : Set (ℕ × ULift.{u} (Fin 2)) := {b | b.1 = n}

/-- 命题 36.2 的证明：`A_n` 与 `P_n` 之间的双射 `(n, p) ↦ p`。 -/
def pairAEquiv (n : ℕ) : pairA P n ≃ P n where
  toFun p := ⟨p.1.2, p.2.2⟩
  invFun x := ⟨(n, x.1), rfl, x.2⟩
  left_inv p := Subtype.ext (Prod.ext p.2.1.symm rfl)
  right_inv _ := rfl

/-- 命题 36.2 的证明：`B_n` 与 `{0, 1}` 之间的双射 `(n, i) ↦ i`。 -/
def pairBEquiv (n : ℕ) : pairB.{u} n ≃ Fin 2 where
  toFun b := b.1.2.down
  invFun i := ⟨(n, ⟨i⟩), rfl⟩
  left_inv b := Subtype.ext (Prod.ext b.2.symm rfl)
  right_inv _ := rfl

/-- 命题 36.2 的证明：`ℕ × {0, 1}` 上的字典序写成编码 `(m, i) ↦ 2m + i` 的大小。 -/
def lexCode (b : ℕ × ULift.{u} (Fin 2)) : ℕ := 2 * b.1 + b.2.down.val

/-- 命题 36.2 的证明：编码的逆 `k ↦ (k / 2, k % 2)`，作为 `⋃ B_n` 的元素。 -/
def lexDecode (k : ℕ) : ↥(⋃ n, pairB.{u} n) :=
  ⟨(k / 2, ⟨⟨k % 2, Nat.mod_lt k two_pos⟩⟩), Set.mem_iUnion.2 ⟨k / 2, rfl⟩⟩

/-- 命题 36.2 的证明：先编码再解码回到原来的元素。 -/
theorem lexDecode_lexCode (b : ↥(⋃ n, pairB.{u} n)) : lexDecode (lexCode b.1) = b := by
  obtain ⟨⟨m, ⟨i⟩⟩, _⟩ := b
  have hi := i.isLt
  refine Subtype.ext (Prod.ext ?_ (congrArg ULift.up (Fin.ext ?_))) <;>
    simp only [lexDecode, lexCode] <;> omega

/-- 命题 36.2 的证明：先解码再编码回到原来的数。 -/
theorem lexCode_lexDecode (k : ℕ) : lexCode (lexDecode.{u} k).1 = k := by
  simp only [lexDecode, lexCode]
  omega

/-- 命题 36.2 的证明：`P_n` 的元素 `p` 给出 `⋃ A_n` 的元素 `(n, p)`。 -/
def toA (n : ℕ) (p : α) (hp : p ∈ P n) : ↥(⋃ m, pairA P m) :=
  ⟨(n, p), Set.mem_iUnion.2 ⟨n, rfl, hp⟩⟩

variable {P}

/-- 命题 36.2 的证明中的 `c`：`h` 是从 `⋃ A_n` 到 `⋃ B_n` 的双射。`c(n)` 是 `h` 的逆把
`ℕ × {0, 1}` 中按字典序最小的、被送进 `A_n` 的元素送到的那个 `(n, p)` 的第二个坐标 `p`，
也就是 `P_n` 中使 `h(n, p)` 较小的那个 `p`（`pairPick_le`）。最小的元素由 `Nat.find` 按编码取出，
`hex` 说这样的元素存在。`c` 由规则写出，是可以计算的 Lean 定义，没有选取。 -/
def pairPick (h : ↥(⋃ n, pairA P n) ≃ ↥(⋃ n, pairB.{u} n))
    (hex : ∀ n, ∃ k, (h.symm (lexDecode k)).1.1 = n) (n : ℕ) : α :=
  (h.symm (lexDecode (Nat.find (hex n)))).1.2

/-- 命题 36.2 的证明：`c(n) ∈ P_n`。 -/
theorem pairPick_mem (h : ↥(⋃ n, pairA P n) ≃ ↥(⋃ n, pairB.{u} n))
    (hex : ∀ n, ∃ k, (h.symm (lexDecode k)).1.1 = n) (n : ℕ) : pairPick h hex n ∈ P n := by
  obtain ⟨m, hm, hp⟩ := Set.mem_iUnion.1 (h.symm (lexDecode (Nat.find (hex n)))).2
  rw [Nat.find_spec (hex n)] at hm
  exact hm ▸ hp

/-- 命题 36.2 的证明：`c(n)` 是 `P_n` 中使 `h(n, p)` 在字典序中较小的那个 `p`：
对 `P_n` 的每个元素 `p`，`h(n, c(n))` 的编码不大于 `h(n, p)` 的编码。 -/
theorem pairPick_le (h : ↥(⋃ n, pairA P n) ≃ ↥(⋃ n, pairB.{u} n))
    (hex : ∀ n, ∃ k, (h.symm (lexDecode k)).1.1 = n) (n : ℕ) (p : α) (hp : p ∈ P n) :
    lexCode (h (toA P n (pairPick h hex n) (pairPick_mem h hex n))).1 ≤
      lexCode (h (toA P n p hp)).1 := by
  -- `(n, c(n))` 就是 `h` 的逆在最小的编码处的值。
  have hw : toA P n (pairPick h hex n) (pairPick_mem h hex n) =
      h.symm (lexDecode (Nat.find (hex n))) :=
    Subtype.ext (Prod.ext (Nat.find_spec (hex n)).symm rfl)
  rw [hw, Equiv.apply_symm_apply, lexCode_lexDecode]
  -- `h(n, p)` 的编码也满足条件，所以不小于最小的那个。
  refine Nat.find_min' (hex n) ?_
  rw [lexDecode_lexCode, Equiv.symm_apply_apply]
  rfl

/-- 命题 36.2：设 Zermelo 的第 2 条成立（`ZermeloSecond`），则每一族二元集 `(P_n)` 都有选择函数。
`P n` 是类型 `α` 的子集，恰有两个元素写成 `P n` 与 `Fin 2` 等势，二元集族和选择函数的写法与命题 2.1 相同。
按正文：把假设用于 `A_n = {n} × P_n` 和 `B_n = {n} × {0, 1}`，得到双射 `h`，`c = pairPick h`。 -/
theorem pairChoice_of_zermeloSecond : ZermeloSecond.{u} →
    ∀ {α : Type u} (P : ℕ → Set α), (∀ n, Nonempty (P n ≃ Fin 2)) →
      ∃ c : ℕ → α, ∀ n, c n ∈ P n := by
  intro hZ α P hP
  -- 两族各自两两不相交：元素的第一个坐标不同。
  have hdA : ∀ m n, m ≠ n → pairA P m ∩ pairA P n = ∅ := fun m n hmn =>
    Set.ext fun _ => ⟨fun ⟨hm, hn⟩ => hmn (hm.1.symm.trans hn.1), False.elim⟩
  have hdB : ∀ m n, m ≠ n → pairB.{u} m ∩ pairB.{u} n = ∅ := fun m n hmn =>
    Set.ext fun _ => ⟨fun ⟨hm, hn⟩ => hmn (hm.symm.trans hn), False.elim⟩
  -- `A_n` 和 `B_n` 都恰有两个元素，所以 `A_n ≈ B_n`。
  have heq : ∀ n, Nonempty (pairA P n ≃ pairB.{u} n) := fun n => by
    obtain ⟨e⟩ := hP n
    exact ⟨(pairAEquiv P n).trans (e.trans (pairBEquiv n).symm)⟩
  -- 由假设，有双射 `h : ⋃ A_n → ⋃ B_n`。
  obtain ⟨h⟩ := hZ (pairA P) pairB hdA hdB heq
  -- 每个 `A_n` 非空，所以 `h` 的逆把某个编码送进 `A_n`。
  have hex : ∀ n, ∃ k, (h.symm (lexDecode k)).1.1 = n := by
    intro n
    obtain ⟨e⟩ := hP n
    refine ⟨lexCode (h (toA P n (e.symm 0).1 (e.symm 0).2)).1, ?_⟩
    rw [lexDecode_lexCode, Equiv.symm_apply_apply]
    rfl
  exact ⟨pairPick h hex, pairPick_mem h hex⟩

end Socks

/-! ## 命题 36.3 -/

section Provability

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- 命题 36.3 第 1 条第一句由定理 27.3 得到：第 27 章的 `ConservativeArithmetic` 说 `𝗭𝗙𝗖` 加上广义连续统
假设证明的算术句子 `𝗭𝗙` 都证明；`𝗭𝗙𝗖` 证明的句子 `𝗭𝗙𝗖` 加上它也证明，所以 `𝗭𝗙𝗖` 证明的算术句子
`𝗭𝗙` 都证明。 -/
theorem zfc_conservative_of_conservativeArithmetic (hC : Ch27.ConservativeArithmetic)
    (ψ : SetTheorySemisentence 3) (hψ : ℬ[∈, ℒₛₑₜ].Closure ψ)
    (hzfc : 𝗭𝗙𝗖 ⊢ Ch27.arithSentence ψ) : 𝗭𝗙 ⊢ Ch27.arithSentence ψ :=
  hC ψ hψ (Entailment.Axiomatized.weakening (Set.subset_insert _ _) hzfc)

end Provability

namespace Exercises

/-- 习题 36.8（习题 36.3）：Zermelo 的第 4 条（不与自己的任何真子集等势的集合都能排成每个非空子集
都有第一个元素和最后一个元素的顺序）等价于每个无穷集都是 Dedekind 无穷的。用命题 36.1。 -/
theorem zermeloFourth_iff :
    (∀ X : Type u, Ch02.DedekindFinite X → ∃ r : X → X → Prop, IsLinearOrder X r ∧ HasMinMax r) ↔
      ∀ X : Type u, ¬ Finite X → Ch02.DedekindInfinite X := by
  constructor
  · intro hZ X hX
    by_contra hD
    obtain ⟨r, hr, h⟩ := hZ X hD
    exact hX ((finite_iff_hasMinMax X).2 ⟨r, hr, h⟩)
  · intro hD X hX
    have hfin : Finite X := by
      by_contra hfin
      exact hX (hD X hfin)
    exact (finite_iff_hasMinMax X).1 hfin

end Exercises

end AC.Ch36
