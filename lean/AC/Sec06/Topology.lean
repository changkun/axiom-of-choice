import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Perfect
import AC.Defs

/-!
# 第 0.6 节 点集拓扑与度量空间（定理 0.6.4、0.6.5，贫集、Baire 性质、完全集）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。两个定理在正文中都是〔ZF〕。

* 定理 0.6.4：按正文的证明，用上确界 `sSup S`。紧性写成正文的说法：`ℝ` 的开集组成的族
  `𝒰` 只要并集包含 `[a, b]`，其中就有有限多个的并集包含 `[a, b]`。
* 定理 0.6.5：引用 Mathlib 的 `dense_iInter_of_isOpen_nat`。完备度量空间是 Baire 空间，
  这是 Mathlib 的实例 `BaireSpace.of_completelyPseudoMetrizable`。它的证明不用可分性，
  而是用选择公理为每个点和每个半径一次取定一个闭球，再逐步递归。可分的假设写在陈述中，
  使陈述与正文相同；Lean 的证明不说明可分时不用选择。完备写成 Mathlib 的 `CompleteSpace`，
  它用 Cauchy 滤子定义，对度量空间与"每个 Cauchy 序列都收敛"等价
  （`Metric.complete_of_cauchySeq_tendsto`）。
* 贫集、Baire 性质、完全集：照本节的定义对任意拓扑空间写成 `IsMeagerSet`、`HasBaireProperty`、
  `IsPerfectSet`，第 10、22、24、25 章用的都是这里的定义。无处稠密是 Mathlib 的 `IsNowhereDense`
  （闭包的内部为空）。`isPerfectSet_iff_perfect` 说明完全集就是 Mathlib 的 `Perfect`（闭集，
  并且每一点都是它的聚点）。
* 关于贫集的几个事实，供各章使用：包含于一列无处稠密的集合之并的集合、贫集的子集、两个贫集的并、
  贫集在同胚下的像都是贫集。可数多个贫集的并是贫集，以可数选择公理 `AC.CountableChoice` 为假设，
  用它为每个贫集取一列无处稠密的集合（`isMeagerSet_iUnion_of_countableChoice`）。
-/

namespace AC.Sec06

universe u

open Set

/-- 定理 0.6.4：设 `a ≤ b`，`ℝ` 的一族开集 `𝒰` 的并集包含 `[a, b]`，则其中有有限多个成员的并集包含 `[a, b]`。 -/
theorem Icc_finite_subcover {a b : ℝ} (hab : a ≤ b) (𝒰 : Set (Set ℝ))
    (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) (hcover : Icc a b ⊆ ⋃₀ 𝒰) :
    ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧ Icc a b ⊆ ⋃₀ 𝒱 := by
  -- `S`：`[a, b]` 中这样的 `x`，`𝒰` 中有有限多个成员的并集包含 `[a, x]`。
  let S : Set ℝ := {x | x ∈ Icc a b ∧ ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧ Icc a x ⊆ ⋃₀ 𝒱}
  have haS : a ∈ S := by
    obtain ⟨U, hU, haU⟩ := hcover ⟨le_rfl, hab⟩
    refine ⟨⟨le_rfl, hab⟩, {U}, singleton_subset_iff.2 hU, finite_singleton U, ?_⟩
    intro z hz
    rw [le_antisymm hz.2 hz.1]
    exact ⟨U, rfl, haU⟩
  have hbdd : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
  -- `s = sup S`，`a ≤ s ≤ b`。
  have has : a ≤ sSup S := le_csSup hbdd haS
  have hsb : sSup S ≤ b := csSup_le ⟨a, haS⟩ fun x hx => hx.1.2
  -- 取 `U ∈ 𝒰` 使 `s ∈ U`，取 `r > 0` 使开区间 `(s - r, s + r) ⊆ U`。
  obtain ⟨U, hU, hsU⟩ := hcover ⟨has, hsb⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (h𝒰 U hU) _ hsU
  rw [Real.ball_eq_Ioo] at hball
  -- `s - r` 不是 `S` 的上界，取 `x ∈ S` 使 `x > s - r`，以及并集包含 `[a, x]` 的有限多个成员。
  obtain ⟨x, hxS, hx⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ (show sSup S - r < sSup S by linarith)
  have hxs : x ≤ sSup S := le_csSup hbdd hxS
  obtain ⟨-, 𝒱, h𝒱, h𝒱fin, hx𝒱⟩ := hxS
  have hsub : insert U 𝒱 ⊆ 𝒰 := insert_subset hU h𝒱
  have hfin : (insert U 𝒱).Finite := h𝒱fin.insert U
  -- 对 `x ≤ y < s + r`，`[a, y] ⊆ U₁ ∪ ⋯ ∪ Uₖ ∪ U`。
  have key : ∀ y, x ≤ y → y < sSup S + r → Icc a y ⊆ ⋃₀ insert U 𝒱 := by
    intro y hxy hy z hz
    by_cases hzx : z ≤ x
    · obtain ⟨V, hV, hzV⟩ := hx𝒱 ⟨hz.1, hzx⟩
      exact ⟨V, mem_insert_of_mem U hV, hzV⟩
    · exact ⟨U, mem_insert U 𝒱, hball ⟨by linarith [not_le.1 hzx], by linarith [hz.2]⟩⟩
  -- 如果 `s < b`，`y = min(b, s + r/2)` 是 `S` 中大于 `s` 的元素，矛盾。所以 `s = b`。
  have hsb' : sSup S = b := by
    by_contra hne
    have hlt : sSup S < b := lt_of_le_of_ne hsb hne
    have hy : sSup S < min b (sSup S + r / 2) := lt_min hlt (by linarith)
    have hyS : min b (sSup S + r / 2) ∈ S :=
      ⟨⟨by linarith, min_le_left _ _⟩, insert U 𝒱, hsub, hfin,
        key _ (by linarith) (lt_of_le_of_lt (min_le_right _ _) (by linarith))⟩
    linarith [le_csSup hbdd hyS]
  -- 取 `y = b` 即得结论。
  exact ⟨insert U 𝒱, hsub, hfin, key b (hsb' ▸ hxs) (by linarith)⟩

/-- 定理 0.6.5：可分的完备度量空间 `X` 中，一列稠密开集 `U n` 的交是稠密的。 -/
theorem baire_of_separable {X : Type u} [MetricSpace X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (U : ℕ → Set X) (hUo : ∀ n, IsOpen (U n))
    (hUd : ∀ n, Dense (U n)) : Dense (⋂ n, U n) :=
  dense_iInter_of_isOpen_nat hUo hUd

/-! ## 贫集、Baire 性质与完全集 -/

section Meager

variable {X : Type u} [TopologicalSpace X]

/-- 第 0.6 节：贫集，即一列无处稠密的集合 `N n` 的并。 -/
def IsMeagerSet (A : Set X) : Prop :=
  ∃ N : ℕ → Set X, (∀ n, IsNowhereDense (N n)) ∧ A = ⋃ n, N n

/-- 第 0.6 节：`A` 有 Baire 性质，即有开集 `U` 使 `(A \ U) ∪ (U \ A)` 是贫集。 -/
def HasBaireProperty (A : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ IsMeagerSet ((A \ U) ∪ (U \ A))

/-- 第 0.6 节：完全集，即没有孤立点的闭集。`x ∈ P` 是 `P` 的孤立点，指有开集 `U` 使 `U ∩ P = {x}`。 -/
def IsPerfectSet (P : Set X) : Prop :=
  IsClosed P ∧ ∀ x ∈ P, ¬ ∃ U : Set X, IsOpen U ∧ U ∩ P = {x}

/-- 第 0.6 节的完全集：`IsPerfectSet` 与 Mathlib 的 `Perfect` 相同。 -/
theorem isPerfectSet_iff_perfect (P : Set X) : IsPerfectSet P ↔ Perfect P := by
  rw [perfect_def, preperfect_iff_nhds]
  refine and_congr_right fun _ => forall₂_congr fun x hx => ?_
  constructor
  · intro h U hU
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
    by_contra hne
    push Not at hne
    refine h ⟨V, hVo, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hyV, hyP⟩
      exact hne y ⟨hVU hyV, hyP⟩
    · rintro rfl
      exact ⟨hxV, hx⟩
  · rintro h ⟨U, hUo, hUP⟩
    have hxU : x ∈ U := (hUP.symm ▸ mem_singleton x : x ∈ U ∩ P).1
    obtain ⟨y, hy, hyx⟩ := h U (hUo.mem_nhds hxU)
    have : y ∈ U ∩ P := hy
    rw [hUP] at this
    exact hyx this

/-- 第 0.6 节的贫集：包含于一列无处稠密的集合之并的集合是贫集。 -/
theorem isMeagerSet_of_subset {A : Set X} {N : ℕ → Set X} (hN : ∀ n, IsNowhereDense (N n))
    (hA : A ⊆ ⋃ n, N n) : IsMeagerSet A := by
  refine ⟨fun n => N n ∩ A, fun n => (hN n).mono inter_subset_left, ?_⟩
  ext x
  simp only [mem_iUnion, mem_inter_iff]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hA hx)
    exact ⟨n, hn, hx⟩
  · rintro ⟨n, -, hx⟩
    exact hx

/-- 第 0.6 节的贫集：贫集的子集是贫集。 -/
theorem IsMeagerSet.subset {A B : Set X} (hA : IsMeagerSet A) (hBA : B ⊆ A) : IsMeagerSet B := by
  obtain ⟨N, hN, rfl⟩ := hA
  exact isMeagerSet_of_subset hN hBA

/-- 第 0.6 节的贫集：两个贫集的并是贫集，两列无处稠密的集合交错排成一列。 -/
theorem IsMeagerSet.union {A B : Set X} (hA : IsMeagerSet A) (hB : IsMeagerSet B) :
    IsMeagerSet (A ∪ B) := by
  obtain ⟨M, hM, rfl⟩ := hA
  obtain ⟨N, hN, rfl⟩ := hB
  refine isMeagerSet_of_subset (N := fun k => if k % 2 = 0 then M (k / 2) else N (k / 2))
    (fun k => by split_ifs <;> simp [hM, hN]) ?_
  rintro x (hx | hx)
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨2 * n, ?_⟩
    have h1 : 2 * n % 2 = 0 := by omega
    have h2 : 2 * n / 2 = n := by omega
    simpa [h1, h2] using hn
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨2 * n + 1, ?_⟩
    have h1 : (2 * n + 1) % 2 = 1 := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    simpa [h1, h2] using hn

/-- 第 0.6 节的贫集：同胚把贫集映成贫集。 -/
theorem IsMeagerSet.image_homeomorph {A : Set X} (hA : IsMeagerSet A) (e : X ≃ₜ X) :
    IsMeagerSet (e '' A) := by
  obtain ⟨N, hN, rfl⟩ := hA
  refine ⟨fun n => e '' N n, fun n => ?_, image_iUnion⟩
  rw [IsNowhereDense, ← e.image_closure, ← e.image_interior, hN n, image_empty]

/-- 第 0.6 节的贫集：设可数选择公理成立，可数多个贫集的并是贫集。为每个贫集取
一列无处稠密的集合，再用 `Nat.unpair` 排成一列。 -/
theorem isMeagerSet_iUnion_of_countableChoice (hCC : CountableChoice.{u}) (A : ℕ → Set X)
    (hA : ∀ m, IsMeagerSet (A m)) : IsMeagerSet (⋃ m, A m) := by
  -- 可数选择公理只用在这一步：为每个 `A m` 取一列无处稠密的集合 `f m`。
  obtain ⟨f, hf⟩ := hCC (fun m => {N : ℕ → Set X | (∀ k, IsNowhereDense (N k)) ∧ A m = ⋃ k, N k})
    hA
  refine isMeagerSet_of_subset (N := fun n => f n.unpair.1 n.unpair.2) (fun n => (hf _).1 _) ?_
  intro x hx
  obtain ⟨m, hm⟩ := mem_iUnion.1 hx
  rw [(hf m).2] at hm
  obtain ⟨k, hk⟩ := mem_iUnion.1 hm
  exact mem_iUnion.2 ⟨Nat.pair m k, by simpa [Nat.unpair_pair] using hk⟩

end Meager

end AC.Sec06
