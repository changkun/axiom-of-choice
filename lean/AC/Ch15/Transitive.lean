import AC.Ch15.Relativization

/-!
# 有界公式对传递类绝对（定理 15.2，命题 15.1 第 1 条）

* 定理 15.2：`relativize_absolute`（类）和 `bounded_absolute_set`（集合）。类 `M` 是结构 `V` 中由不带参数的
  公式 `C` 给出的 `extension V C`；"`M` 是传递类"写成 `V` 中属于 `M` 的元素的元素都属于 `M`。
  证明由引理 15.1 第 1 条和引理 15.2 合成，对任意结构成立，不要求良基，也不要求 `V` 满足 ZF。
* 命题 15.1 第 1 条：八个公式照第 0.2 节的写法写出（`emptyF` 等），各配一个有界公式（`emptyB` 等）。
  `IsLogicallyBounded ψ` 说 `ψ` 与一个有界公式在每个结构中同真同假，`IsAbsolute ψ` 说 `ψ` 对每个结构 `V`
  和 `V` 中每个向下封闭的 `N` 绝对；两者合在 `absolute_of_logicallyBounded` 中。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace AC.Ch15

universe u

variable {ξ : Type*} {V : Type*} [SetStructure V]

/-! ### 定理 15.2 -/

/-- 定理 15.2：设 `V` 中由 `C` 给出的类 `M` 是传递类，`φ` 是有界公式。则对 `M` 中的赋值，`φ^C` 与 `φ`
在 `V` 中同真同假，即 `φ` 对 `M` 绝对。由引理 15.1 第 1 条（`eval_relativize`）和引理 15.2
（`bounded_absolute`）得到。 -/
theorem relativize_absolute (C : SetTheorySemisentence 1)
    (hC : ∀ b ∈ extension V C, ∀ a, a ∈ b → a ∈ extension V C) {n : ℕ}
    {φ : SetTheorySemiformula ξ n} (hφ : ℬ[∈, ℒₛₑₜ].Closure φ)
    (e : Fin n → extension V C) (ε : ξ → extension V C) :
    Semiformula.Eval (Subtype.val ∘ e) (Subtype.val ∘ ε) (relativize C φ) ↔
      Semiformula.Eval (Subtype.val ∘ e) (Subtype.val ∘ ε) φ :=
  (eval_relativize C φ e ε).symm.trans (bounded_absolute _ hC hφ e ε)

/-- 定理 15.2 第二句：设 `A` 是 `V` 中的传递集，`(A, ∈)` 是 `A` 的元素组成的子结构。则对每个有界公式
`φ` 和 `A` 中的赋值，`φ` 在 `(A, ∈)` 中成立当且仅当它在 `V` 中成立。`V` 取 Mathlib 的 `ZFSet` 时，
这就是正文对集合的说法。 -/
theorem bounded_absolute_set (A : V) (hA : ∀ b, b ∈ A → ∀ a, a ∈ b → a ∈ A) {n : ℕ}
    {φ : SetTheorySemiformula ξ n} (hφ : ℬ[∈, ℒₛₑₜ].Closure φ)
    (e : Fin n → {x : V | x ∈ A}) (ε : ξ → {x : V | x ∈ A}) :
    Semiformula.Eval e ε φ ↔ Semiformula.Eval (Subtype.val ∘ e) (Subtype.val ∘ ε) φ :=
  bounded_absolute {x : V | x ∈ A} (fun b hb a ha => hA b hb a ha) hφ e ε

/-! ### 命题 15.1 第 1 条 -/

/-- 命题 15.1 所用：`ψ` 在每个结构中与一个有界公式同真同假，即与一个有界公式逻辑等价。 -/
def IsLogicallyBounded {k : ℕ} (ψ : SetTheorySemisentence k) : Prop :=
  ∃ θ : SetTheorySemisentence k, ℬ[∈, ℒₛₑₜ].Closure θ ∧
    ∀ (W : Type u) [SetStructure W] (v : Fin k → W), W ⊧/v ψ ↔ W ⊧/v θ

/-- 命题 15.1 所用：`ψ` 对每个结构 `W` 中每个向下封闭的 `N` 绝对（引理 15.2 的条件；`W` 取全体集合时
`N` 就是传递类）。 -/
def IsAbsolute {k : ℕ} (ψ : SetTheorySemisentence k) : Prop :=
  ∀ (W : Type u) [SetStructure W] (N : Set W), (∀ b ∈ N, ∀ a, a ∈ b → a ∈ N) →
    ∀ v : Fin k → N, N ⊧/v ψ ↔ W ⊧/(Subtype.val ∘ v) ψ

/-- 命题 15.1 第 1 条的"因而"：与有界公式逻辑等价的公式绝对。在 `N` 中和在 `W` 中各换成有界公式，
再用引理 15.2。 -/
theorem absolute_of_logicallyBounded {k : ℕ} {ψ : SetTheorySemisentence k}
    (h : IsLogicallyBounded.{u} ψ) : IsAbsolute.{u} ψ := by
  obtain ⟨θ, hθ, hψθ⟩ := h
  intro W _ N hN v
  rw [hψθ N v, hψθ W]
  have h2 : (Subtype.val ∘ (Empty.elim : Empty → N)) = Empty.elim := funext fun i => i.elim
  have := bounded_absolute N hN hθ v Empty.elim
  rw [h2] at this
  exact this

/-- 命题 15.1：`x = ∅`，即 `∀ y (y ∉ x)`。 -/
def emptyF : SetTheorySemisentence 1 := “x. ∀ y, y ∉ x”
/-- 命题 15.1：`x = ∅` 的有界写法 `∀ z ∈ x (z ≠ z)`。 -/
def emptyB : SetTheorySemisentence 1 := “x. ∀ z ∈ x, z ≠ z”

/-- 命题 15.1：`x ⊆ y`，即 `∀ z (z ∈ x → z ∈ y)`。 -/
def subsetF : SetTheorySemisentence 2 := “x y. ∀ z, z ∈ x → z ∈ y”
/-- 命题 15.1：`x ⊆ y` 的有界写法 `∀ z ∈ x (z ∈ y)`。 -/
def subsetB : SetTheorySemisentence 2 := “x y. ∀ z ∈ x, z ∈ y”

/-- 命题 15.1：`z = {x, y}`，即 `∀ w (w ∈ z ↔ w = x ∨ w = y)`。 -/
def pairF : SetTheorySemisentence 3 := “z x y. ∀ w, w ∈ z ↔ w = x ∨ w = y”
/-- 命题 15.1：`z = {x, y}` 的有界写法。 -/
def pairB : SetTheorySemisentence 3 := “z x y. x ∈ z ∧ y ∈ z ∧ ∀ w ∈ z, w = x ∨ w = y”

/-- 命题 15.1：`z = (x, y)`，即 `∃ u ∃ v (u = {x} ∧ v = {x, y} ∧ z = {u, v})`，三个等式写成描述元素的公式。 -/
def kpairF : SetTheorySemisentence 3 :=
  “z x y. ∃ u, ∃ v, (∀ w, w ∈ u ↔ w = x) ∧ (∀ w, w ∈ v ↔ w = x ∨ w = y) ∧
    (∀ w, w ∈ z ↔ w = u ∨ w = v)”
/-- 命题 15.1：`z = (x, y)` 的有界写法，即正文证明中显示的公式。 -/
def kpairB : SetTheorySemisentence 3 :=
  “z x y. ∃ u ∈ z, ∃ v ∈ z, x ∈ u ∧ (∀ w ∈ u, w = x) ∧ x ∈ v ∧ y ∈ v ∧
    (∀ w ∈ v, w = x ∨ w = y) ∧ ∀ w ∈ z, w = u ∨ w = v”

/-- 命题 15.1：`z = x ∪ y`，即 `∀ w (w ∈ z ↔ w ∈ x ∨ w ∈ y)`。 -/
def unionF : SetTheorySemisentence 3 := “z x y. ∀ w, w ∈ z ↔ w ∈ x ∨ w ∈ y”
/-- 命题 15.1：`z = x ∪ y` 的有界写法。 -/
def unionB : SetTheorySemisentence 3 :=
  “z x y. (∀ w ∈ z, w ∈ x ∨ w ∈ y) ∧ (∀ w ∈ x, w ∈ z) ∧ ∀ w ∈ y, w ∈ z”

/-- 命题 15.1：`z = ⋃x`，即 `∀ w (w ∈ z ↔ ∃ u (u ∈ x ∧ w ∈ u))`。 -/
def sUnionF : SetTheorySemisentence 2 := “z x. ∀ w, w ∈ z ↔ ∃ u, u ∈ x ∧ w ∈ u”
/-- 命题 15.1：`z = ⋃x` 的有界写法。 -/
def sUnionB : SetTheorySemisentence 2 :=
  “z x. (∀ w ∈ z, ∃ u ∈ x, w ∈ u) ∧ ∀ u ∈ x, ∀ w ∈ u, w ∈ z”

/-- 命题 15.1：`y = x ∪ {x}`，照第 0.2 节无穷公理的写法 `∀ w (w ∈ y ↔ w ∈ x ∨ w = x)`。 -/
def succF : SetTheorySemisentence 2 := “y x. ∀ w, w ∈ y ↔ w ∈ x ∨ w = x”
/-- 命题 15.1：`y = x ∪ {x}` 的有界写法。 -/
def succB : SetTheorySemisentence 2 := “y x. x ∈ y ∧ (∀ w ∈ x, w ∈ y) ∧ ∀ w ∈ y, w ∈ x ∨ w = x”

/-- 命题 15.1："`x` 是传递集"（定义 5.3），即 `∀ u (u ∈ x → ∀ w (w ∈ u → w ∈ x))`。 -/
def transF : SetTheorySemisentence 1 := “x. ∀ u, u ∈ x → ∀ w, w ∈ u → w ∈ x”
/-- 命题 15.1："`x` 是传递集"的有界写法 `∀ u ∈ x ∀ w ∈ u (w ∈ x)`。 -/
def transB : SetTheorySemisentence 1 := “x. ∀ u ∈ x, ∀ w ∈ u, w ∈ x”

/-- 命题 15.1 第 1 条：`x = ∅` 与有界公式逻辑等价。 -/
theorem empty_logicallyBounded : IsLogicallyBounded.{u} emptyF := by
  refine ⟨emptyB, by simp [emptyB, Semiformula.Operator.eq_def], fun W _ v => ?_⟩
  simp [emptyF, emptyB]

/-- 命题 15.1 第 1 条：`x ⊆ y` 与有界公式逻辑等价。 -/
theorem subset_logicallyBounded : IsLogicallyBounded.{u} subsetF := by
  refine ⟨subsetB, by simp [subsetB, Semiformula.Operator.mem_def], fun W _ v => ?_⟩
  simp [subsetF, subsetB]

/-- 命题 15.1 第 1 条：`z = {x, y}` 与有界公式逻辑等价。 -/
theorem pair_logicallyBounded : IsLogicallyBounded.{u} pairF := by
  refine ⟨pairB, by simp [pairB, Semiformula.Operator.eq_def, Semiformula.Operator.mem_def],
    fun W _ v => ?_⟩
  simp [pairF, pairB]
  constructor
  · intro h
    exact ⟨(h _).2 (Or.inl rfl), (h _).2 (Or.inr rfl), fun w hw => (h w).1 hw⟩
  · rintro ⟨hx, hy, h⟩ w
    exact ⟨h w, by rintro (rfl | rfl) <;> assumption⟩

/-- 命题 15.1 第 1 条：`z = (x, y)` 与有界公式逻辑等价。`z = {u, v}` 推出 `u ∈ z`、`v ∈ z`，
所以两个量词可以界在 `z` 中。 -/
theorem kpair_logicallyBounded : IsLogicallyBounded.{u} kpairF := by
  refine ⟨kpairB, by simp [kpairB, Semiformula.Operator.eq_def, Semiformula.Operator.mem_def],
    fun W _ v => ?_⟩
  simp [kpairF, kpairB]
  constructor
  · rintro ⟨u, hu, p, hp, hz⟩
    refine ⟨u, (hz u).2 (Or.inl rfl), p, (hz p).2 (Or.inr rfl), (hu _).2 rfl,
      fun w hw => (hu w).1 hw, (hp _).2 (Or.inl rfl), (hp _).2 (Or.inr rfl),
      fun w hw => (hp w).1 hw, fun w hw => (hz w).1 hw⟩
  · rintro ⟨u, huz, p, hpz, hxu, hu, hxp, hyp, hp, hz⟩
    refine ⟨u, fun w => ⟨hu w, fun h => h ▸ hxu⟩, p,
      fun w => ⟨hp w, fun h => h.elim (fun h1 => h1 ▸ hxp) (fun h2 => h2 ▸ hyp)⟩,
      fun w => ⟨hz w, fun h => h.elim (fun h1 => h1 ▸ huz) (fun h2 => h2 ▸ hpz)⟩⟩

/-- 命题 15.1 第 1 条：`z = x ∪ y` 与有界公式逻辑等价。 -/
theorem union_logicallyBounded : IsLogicallyBounded.{u} unionF := by
  refine ⟨unionB, by simp [unionB, Semiformula.Operator.mem_def], fun W _ v => ?_⟩
  simp [unionF, unionB]
  constructor
  · intro h
    exact ⟨fun w hw => (h w).1 hw, fun w hw => (h w).2 (Or.inl hw), fun w hw => (h w).2 (Or.inr hw)⟩
  · rintro ⟨h1, h2, h3⟩ w
    exact ⟨h1 w, by rintro (hw | hw); exacts [h2 w hw, h3 w hw]⟩

/-- 命题 15.1 第 1 条：`z = ⋃x` 与有界公式逻辑等价。 -/
theorem sUnion_logicallyBounded : IsLogicallyBounded.{u} sUnionF := by
  refine ⟨sUnionB, by simp [sUnionB, Semiformula.Operator.mem_def], fun W _ v => ?_⟩
  simp [sUnionF, sUnionB]
  constructor
  · intro h
    exact ⟨fun w hw => (h w).1 hw, fun u hu w hw => (h w).2 ⟨u, hu, hw⟩⟩
  · rintro ⟨h1, h2⟩ w
    exact ⟨h1 w, fun ⟨u, hu, hw⟩ => h2 u hu w hw⟩

/-- 命题 15.1 第 1 条：`y = x ∪ {x}` 与有界公式逻辑等价。 -/
theorem succ_logicallyBounded : IsLogicallyBounded.{u} succF := by
  refine ⟨succB, by simp [succB, Semiformula.Operator.eq_def, Semiformula.Operator.mem_def],
    fun W _ v => ?_⟩
  simp [succF, succB]
  constructor
  · intro h
    exact ⟨(h _).2 (Or.inr rfl), fun w hw => (h w).2 (Or.inl hw), fun w hw => (h w).1 hw⟩
  · rintro ⟨hx, h1, h2⟩ w
    exact ⟨h2 w, by rintro (hw | rfl); exacts [h1 w hw, hx]⟩

/-- 命题 15.1 第 1 条："`x` 是传递集"与有界公式逻辑等价。 -/
theorem trans_logicallyBounded : IsLogicallyBounded.{u} transF := by
  refine ⟨transB, by simp [transB, Semiformula.Operator.mem_def], fun W _ v => ?_⟩
  simp [transF, transB]

/-- 命题 15.1 第 1 条：八个公式都与有界公式逻辑等价，因而对每个传递类绝对。 -/
theorem absolute_notions :
    (IsLogicallyBounded.{u} emptyF ∧ IsAbsolute.{u} emptyF) ∧
    (IsLogicallyBounded.{u} subsetF ∧ IsAbsolute.{u} subsetF) ∧
    (IsLogicallyBounded.{u} pairF ∧ IsAbsolute.{u} pairF) ∧
    (IsLogicallyBounded.{u} kpairF ∧ IsAbsolute.{u} kpairF) ∧
    (IsLogicallyBounded.{u} unionF ∧ IsAbsolute.{u} unionF) ∧
    (IsLogicallyBounded.{u} sUnionF ∧ IsAbsolute.{u} sUnionF) ∧
    (IsLogicallyBounded.{u} succF ∧ IsAbsolute.{u} succF) ∧
    (IsLogicallyBounded.{u} transF ∧ IsAbsolute.{u} transF) :=
  ⟨⟨empty_logicallyBounded, absolute_of_logicallyBounded empty_logicallyBounded⟩,
    ⟨subset_logicallyBounded, absolute_of_logicallyBounded subset_logicallyBounded⟩,
    ⟨pair_logicallyBounded, absolute_of_logicallyBounded pair_logicallyBounded⟩,
    ⟨kpair_logicallyBounded, absolute_of_logicallyBounded kpair_logicallyBounded⟩,
    ⟨union_logicallyBounded, absolute_of_logicallyBounded union_logicallyBounded⟩,
    ⟨sUnion_logicallyBounded, absolute_of_logicallyBounded sUnion_logicallyBounded⟩,
    ⟨succ_logicallyBounded, absolute_of_logicallyBounded succ_logicallyBounded⟩,
    ⟨trans_logicallyBounded, absolute_of_logicallyBounded trans_logicallyBounded⟩⟩

end AC.Ch15
