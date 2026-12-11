import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Logic.Equiv.Nat
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import AC.Defs
import AC.Ch09.ClosedGraph

/-!
# Borel 层级（定义 25.1，命题 25.1，定理 25.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。命题 25.1 标注为〔可数选择〕，第 3、4 条中正文用到
可数选择的地方以 `AC.CountableChoice.{u}` 为假设，`u` 是空间所在的层。

* 定义 25.1 写成归纳定义的谓词 `IsSigma0 ξ A`，序数是 Mathlib 的 `Ordinal.{0}`：开集属于第 `1` 层；
  `1 < ξ` 时，一列集合 `A n` 的并属于第 `ξ` 层，只要每个 `A n` 的补集属于某个第 `η n` 层，
  `1 ≤ η n < ξ`。`IsPi0 ξ A` 说 `A` 的补集属于 `IsSigma0 ξ`。归纳定义中的 `η` 是一个序列；
  `isSigma0_iff_of_one_lt` 证明这与正文"每个 `A n` 属于某个 `Π⁰_η`"的说法相同，序列取每个 `n` 处
  最小的 `η`，不用选择。层的编号在 `ω₁` 以外也有定义，命题 25.1 和定理 25.1 只用 `1 ≤ ξ < ω₁`。
* Borel 集是 `MeasurableSet[borel X]`，即包含全部开集的最小 σ-代数中的集合（第 0.6 节）。
* 命题 25.1 照正文证明。第 2 条中把开集写成一列闭集的并，引用 Mathlib 的
  `IsOpen.exists_iUnion_isClosed`，那里的闭集是 `{x | d(x, X \ V) ≥ a^n}`，与正文的 `F_n` 同样构造，
  `2^(-n)` 换成某个 `a^n`（`0 < a < 1`）。第 3 条和第 4 条照正文，用假设为可数多个集合各取一种写法。
  第 4 条中"可数多个可数序数的上确界可数"（`iSup_lt_omega_one_of_countableChoice`）也用假设：
  先由 `AC.Ch09.countableChoice_of_max` 把它降到最低一层，为每个 `ξ_k` 取一个到 `ℕ` 的单射（正文取
  从 `ℕ` 出发的满射），拼成从上确界到 `ℕ × ℕ` 的单射。
* 定理 25.1 只有陈述。
-/

namespace AC.Ch25

universe u

open Set Ordinal Cardinal MeasureTheory

/-! ## 定义 25.1 -/

/-- 定义 25.1（Borel 层级）：`IsSigma0 ξ A` 说 `A` 属于 `Σ⁰_ξ`。开集属于 `Σ⁰_1`；`1 < ξ` 时，若每个
`A n` 的补集属于 `Σ⁰_(η n)`（即 `A n` 属于 `Π⁰_(η n)`），`1 ≤ η n < ξ`，则 `⋃ A n` 属于 `Σ⁰_ξ`。 -/
inductive IsSigma0 {X : Type u} [TopologicalSpace X] : Ordinal.{0} → Set X → Prop
  | isOpen {U : Set X} (hU : IsOpen U) : IsSigma0 1 U
  | iUnion {ξ : Ordinal.{0}} (A : ℕ → Set X) (η : ℕ → Ordinal.{0}) (hξ : 1 < ξ)
      (hη1 : ∀ n, 1 ≤ η n) (hηξ : ∀ n, η n < ξ) (hA : ∀ n, IsSigma0 (η n) (A n)ᶜ) :
      IsSigma0 ξ (⋃ n, A n)

/-- 定义 25.1：`A` 属于 `Π⁰_ξ`，即 `A` 的补集属于 `Σ⁰_ξ`。 -/
def IsPi0 {X : Type u} [TopologicalSpace X] (ξ : Ordinal.{0}) (A : Set X) : Prop :=
  IsSigma0 ξ Aᶜ

/-- 定义 25.1：`Aᶜ` 属于 `Π⁰_ξ`，当且仅当 `A` 属于 `Σ⁰_ξ`。 -/
theorem isPi0_compl_iff {X : Type u} [TopologicalSpace X] {ξ : Ordinal.{0}} {A : Set X} :
    IsPi0 ξ Aᶜ ↔ IsSigma0 ξ A := by
  rw [IsPi0, compl_compl]

/-- 定义 25.1：各层的编号不小于 `1`。 -/
theorem IsSigma0.one_le {X : Type u} [TopologicalSpace X] {ξ : Ordinal.{0}} {A : Set X}
    (h : IsSigma0 ξ A) : 1 ≤ ξ := by
  cases h with
  | isOpen _ => exact le_rfl
  | iUnion _ _ hξ _ _ _ => exact hξ.le

/-- 定义 25.1：`Σ⁰_1` 由全体开集组成。 -/
theorem isSigma0_one_iff {X : Type u} [TopologicalSpace X] {U : Set X} :
    IsSigma0 1 U ↔ IsOpen U := by
  constructor
  · intro h
    cases h with
    | isOpen hU => exact hU
    | iUnion _ _ hξ _ _ _ => exact absurd hξ (lt_irrefl _)
  · exact IsSigma0.isOpen

/-- 定义 25.1：`1 < ξ` 时，`Σ⁰_ξ` 由形如 `⋃ A n` 的集合组成，其中每个 `A n` 属于某个 `Π⁰_η`，
`1 ≤ η < ξ`。从右到左取每个 `n` 处最小的 `η`。 -/
theorem isSigma0_iff_of_one_lt {X : Type u} [TopologicalSpace X] {ξ : Ordinal.{0}} (hξ : 1 < ξ)
    {S : Set X} :
    IsSigma0 ξ S ↔ ∃ A : ℕ → Set X, S = ⋃ n, A n ∧ ∀ n, ∃ η, 1 ≤ η ∧ η < ξ ∧ IsPi0 η (A n) := by
  constructor
  · intro h
    cases h with
    | isOpen _ => exact absurd hξ (lt_irrefl _)
    | iUnion A η _ h1 h2 h3 => exact ⟨A, rfl, fun n => ⟨η n, h1 n, h2 n, h3 n⟩⟩
  · rintro ⟨A, rfl, hA⟩
    let η : ℕ → Ordinal.{0} := fun n => sInf {η | 1 ≤ η ∧ η < ξ ∧ IsPi0 η (A n)}
    have hη : ∀ n, 1 ≤ η n ∧ η n < ξ ∧ IsPi0 (η n) (A n) := fun n => csInf_mem (hA n)
    exact .iUnion A η hξ (fun n => (hη n).1) (fun n => (hη n).2.1) fun n => (hη n).2.2

/-- 命题 25.1 的证明所用：`1 < ξ` 时，以 `ℕ` 的一个重排 `e` 为指标、每项属于某个低层 `Π⁰_η` 的
一族集合的并属于 `Σ⁰_ξ`。 -/
theorem isSigma0_iUnion_of_equiv {X : Type u} [TopologicalSpace X] {ι : Type} (e : ℕ ≃ ι)
    {ξ : Ordinal.{0}} (hξ : 1 < ξ) (C : ι → Set X)
    (hC : ∀ i, ∃ η, 1 ≤ η ∧ η < ξ ∧ IsPi0 η (C i)) : IsSigma0 ξ (⋃ i, C i) := by
  rw [isSigma0_iff_of_one_lt hξ]
  exact ⟨fun n => C (e n), (e.surjective.iUnion_comp C).symm, fun n => hC (e n)⟩

/-! ## 命题 25.1 第 1 条 -/

/-- 命题 25.1 第 1 条：`f` 连续时，`Σ⁰_ξ(Y)` 中集合的原像属于 `Σ⁰_ξ(X)`。对 `ξ` 归纳。 -/
theorem IsSigma0.preimage {X : Type u} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {ξ : Ordinal.{0}} {A : Set Y} (hA : IsSigma0 ξ A) :
    IsSigma0 ξ (f ⁻¹' A) := by
  induction hA with
  | isOpen hU => exact .isOpen (hU.preimage hf)
  | iUnion A η hξ h1 h2 _ ih =>
    rw [preimage_iUnion]
    exact .iUnion _ η hξ h1 h2 fun n => by rw [← preimage_compl]; exact ih n

/-- 命题 25.1 第 1 条：`f` 连续时，`Π⁰_ξ(Y)` 中集合的原像属于 `Π⁰_ξ(X)`。 -/
theorem IsPi0.preimage {X : Type u} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {ξ : Ordinal.{0}} {A : Set Y} (hA : IsPi0 ξ A) :
    IsPi0 ξ (f ⁻¹' A) := by
  rw [IsPi0, ← preimage_compl]
  exact IsSigma0.preimage hf hA

/-! ## 命题 25.1 第 2 条 -/

/-- 命题 25.1 第 2 条的证明所用：度量空间中的开集属于每个 `Σ⁰_ξ`（`1 ≤ ξ`）。`ξ > 1` 时把开集 `V`
写成一列闭集的并（Mathlib 的 `IsOpen.exists_iUnion_isClosed`），它们与正文的 `F_n` 同样构造，
`2^(-n)` 换成某个 `a^n`（`0 < a < 1`）。 -/
theorem isSigma0_of_isOpen {X : Type u} [MetricSpace X] {U : Set X} (hU : IsOpen U)
    {ξ : Ordinal.{0}} (hξ : 1 ≤ ξ) : IsSigma0 ξ U := by
  rcases hξ.eq_or_lt with rfl | hξ
  · exact .isOpen hU
  · obtain ⟨F, hFc, -, hFU, -⟩ := hU.exists_iUnion_isClosed
    rw [← hFU]
    exact .iUnion F (fun _ => 1) hξ (fun _ => le_rfl) (fun _ => hξ) fun n =>
      .isOpen (hFc n).isOpen_compl

/-- 命题 25.1 第 2 条的证明所用：`1 ≤ η < ξ` 时 `Π⁰_η ⊆ Σ⁰_ξ`，由定义直接得到。 -/
theorem IsPi0.isSigma0_of_lt {X : Type u} [TopologicalSpace X] {η ξ : Ordinal.{0}} (h1 : 1 ≤ η)
    (h : η < ξ) {A : Set X} (hA : IsPi0 η A) : IsSigma0 ξ A := by
  have hA' : A = ⋃ _n : ℕ, A := (iUnion_const A).symm
  rw [hA']
  exact .iUnion (fun _ => A) (fun _ => η) (h1.trans_lt h) (fun _ => h1) (fun _ => h) fun _ => hA

/-- 命题 25.1 第 2 条的证明所用：度量空间中 `η ≤ ξ` 时 `Σ⁰_η ⊆ Σ⁰_ξ`。 -/
theorem IsSigma0.mono {X : Type u} [MetricSpace X] {η ξ : Ordinal.{0}} {A : Set X}
    (hA : IsSigma0 η A) (h : η ≤ ξ) : IsSigma0 ξ A := by
  cases hA with
  | isOpen hU => exact isSigma0_of_isOpen hU h
  | iUnion A η' hη h1 h2 h3 => exact .iUnion A η' (hη.trans_le h) h1 (fun n => (h2 n).trans_le h) h3

/-- 命题 25.1 第 2 条：度量空间中，`1 ≤ η < ξ` 时 `Σ⁰_η ∪ Π⁰_η ⊆ Σ⁰_ξ ∩ Π⁰_ξ`。 -/
theorem isSigma0_and_isPi0_of_lt {X : Type u} [MetricSpace X] {η ξ : Ordinal.{0}} (h1 : 1 ≤ η)
    (h : η < ξ) {A : Set X} (hA : IsSigma0 η A ∨ IsPi0 η A) : IsSigma0 ξ A ∧ IsPi0 ξ A := by
  rcases hA with hA | hA
  · exact ⟨hA.mono h.le, (isPi0_compl_iff.2 hA).isSigma0_of_lt h1 h⟩
  · exact ⟨hA.isSigma0_of_lt h1 h, IsSigma0.mono hA h.le⟩

/-! ## 命题 25.1 第 3 条 -/

/-- 命题 25.1 第 3 条的证明所用：`Σ⁰_ξ` 对两个集合的并封闭，把两个序列交错排成一列。 -/
theorem IsSigma0.union {X : Type u} [TopologicalSpace X] {ξ : Ordinal.{0}} {A B : Set X}
    (hA : IsSigma0 ξ A) (hB : IsSigma0 ξ B) : IsSigma0 ξ (A ∪ B) := by
  rcases hA.one_le.eq_or_lt with rfl | hξ
  · rw [isSigma0_one_iff] at hA hB ⊢
    exact hA.union hB
  · obtain ⟨a, rfl, ha⟩ := (isSigma0_iff_of_one_lt hξ).1 hA
    obtain ⟨b, rfl, hb⟩ := (isSigma0_iff_of_one_lt hξ).1 hB
    have : (⋃ n, a n) ∪ ⋃ n, b n = ⋃ i : ℕ ⊕ ℕ, Sum.elim a b i := (iUnion_sum (s := Sum.elim a b)).symm
    rw [this]
    refine isSigma0_iUnion_of_equiv Equiv.natSumNatEquivNat.symm hξ _ ?_
    rintro (n | n)
    exacts [ha n, hb n]

/-- 命题 25.1 第 3 条：设可数选择公理成立，则 `Σ⁰_ξ` 对可数并封闭。可数选择用来为每个 `A k`
同时取一种写法 `⋃ n, B k n`，再经过 `ℕ × ℕ` 到 `ℕ` 的双射排成一列。 -/
theorem isSigma0_iUnion (hCC : AC.CountableChoice.{u}) {X : Type u} [TopologicalSpace X]
    {ξ : Ordinal.{0}} {A : ℕ → Set X} (hA : ∀ k, IsSigma0 ξ (A k)) :
    IsSigma0 ξ (⋃ k, A k) := by
  rcases (hA 0).one_le.eq_or_lt with rfl | hξ
  · simp only [isSigma0_one_iff] at hA ⊢
    exact isOpen_iUnion hA
  · -- 可数选择：为每个 `k` 取一列 `B k`，`A k = ⋃ n, B k n`，每项属于某个低层的 `Π⁰_η`。
    let S : ℕ → Set (ℕ → Set X) := fun k =>
      {B | A k = ⋃ n, B n ∧ ∀ n, ∃ η, 1 ≤ η ∧ η < ξ ∧ IsPi0 η (B n)}
    obtain ⟨B, hB⟩ := hCC S fun k => (isSigma0_iff_of_one_lt hξ).1 (hA k)
    have hAB : ⋃ k, A k = ⋃ p : ℕ × ℕ, B p.1 p.2 := by
      rw [iUnion_prod']
      exact iUnion_congr fun k => (hB k).1
    rw [hAB]
    exact isSigma0_iUnion_of_equiv Nat.pairEquiv.symm hξ _ fun p => (hB p.1).2 p.2

/-- 命题 25.1 第 3 条：度量空间中 `Σ⁰_ξ` 对有限交封闭。`A = ⋃ A n`、`B = ⋃ B m` 时
`A ∩ B = ⋃ (A n ∩ B m)`，`A n`、`B m` 属于同一个低层的 `Π⁰_ζ`，它对两个集合的交封闭。 -/
theorem IsSigma0.inter {X : Type u} [MetricSpace X] {ξ : Ordinal.{0}} {A B : Set X}
    (hA : IsSigma0 ξ A) (hB : IsSigma0 ξ B) : IsSigma0 ξ (A ∩ B) := by
  rcases hA.one_le.eq_or_lt with rfl | hξ
  · rw [isSigma0_one_iff] at hA hB ⊢
    exact hA.inter hB
  · obtain ⟨a, rfl, ha⟩ := (isSigma0_iff_of_one_lt hξ).1 hA
    obtain ⟨b, rfl, hb⟩ := (isSigma0_iff_of_one_lt hξ).1 hB
    have : (⋃ n, a n) ∩ ⋃ m, b m = ⋃ p : ℕ × ℕ, (a p.1 ∩ b p.2) := by
      rw [iUnion_inter_iUnion, iUnion_prod']
    rw [this]
    refine isSigma0_iUnion_of_equiv Nat.pairEquiv.symm hξ _ fun p => ?_
    obtain ⟨η, h1, h2, h3⟩ := ha p.1
    obtain ⟨η', h1', h2', h3'⟩ := hb p.2
    -- 两项都属于 `Π⁰_ζ`，`ζ = max η η'`；`Π⁰_ζ` 对交封闭，因为 `Σ⁰_ζ` 对并封闭。
    refine ⟨max η η', h1.trans (le_max_left _ _), max_lt h2 h2', ?_⟩
    rw [IsPi0, compl_inter]
    exact (IsSigma0.mono h3 (le_max_left _ _)).union (IsSigma0.mono h3' (le_max_right _ _))

/-- 命题 25.1 第 3 条：设可数选择公理成立，则 `Π⁰_ξ` 对可数交封闭（取补集）。 -/
theorem isPi0_iInter (hCC : AC.CountableChoice.{u}) {X : Type u} [TopologicalSpace X]
    {ξ : Ordinal.{0}} {A : ℕ → Set X} (hA : ∀ k, IsPi0 ξ (A k)) : IsPi0 ξ (⋂ k, A k) := by
  rw [IsPi0, compl_iInter]
  exact isSigma0_iUnion hCC hA

/-- 命题 25.1 第 3 条：度量空间中 `Π⁰_ξ` 对有限并封闭（取补集）。 -/
theorem IsPi0.union {X : Type u} [MetricSpace X] {ξ : Ordinal.{0}} {A B : Set X}
    (hA : IsPi0 ξ A) (hB : IsPi0 ξ B) : IsPi0 ξ (A ∪ B) := by
  rw [IsPi0, compl_union]
  exact IsSigma0.inter hA hB

/-! ## 命题 25.1 第 4 条 -/

/-- 命题 25.1 第 4 条：每个 `Σ⁰_ξ` 集都是 Borel 集。对 `ξ` 归纳，不用假设。 -/
theorem IsSigma0.measurableSet {X : Type u} [TopologicalSpace X] {ξ : Ordinal.{0}} {A : Set X}
    (hA : IsSigma0 ξ A) : MeasurableSet[borel X] A := by
  let _ : MeasurableSpace X := borel X
  induction hA with
  | isOpen hU => exact MeasurableSpace.measurableSet_generateFrom hU
  | iUnion A η _ _ _ _ ih => exact MeasurableSet.iUnion fun n => by simpa using (ih n).compl

/-- 命题 25.1 第 4 条的证明所用：可数的序数小于 `ω₁`（`o.ToType` 是 `o` 之前的序数组成的类型）。 -/
theorem lt_omega_one_of_countable_toType {o : Ordinal.{0}} (h : Countable o.ToType) : o < ω₁ := by
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord, Cardinal.lt_aleph_one_iff, ← Cardinal.mk_toType,
    Cardinal.mk_le_aleph0_iff]
  exact h

/-- 命题 25.1 第 4 条的证明所用：设可数选择公理成立，则可数多个可数序数 `ξ k` 的上确界 `σ` 可数。
可数选择为每个 `k` 取一个在 `ξ k` 之前的序数上单射的 `g k : σ → ℕ`；`x ↦ (k, g k x)`，`k` 取使
`x < ξ k` 的最小者，是从 `σ` 到 `ℕ × ℕ` 的单射。 -/
theorem iSup_lt_omega_one_of_countableChoice (hCC : AC.CountableChoice.{u}) {ξ : ℕ → Ordinal.{0}}
    (h : ∀ k, ξ k < ω₁) : ⨆ k, ξ k < ω₁ := by
  have hCC0 : AC.CountableChoice.{0} := AC.Ch09.countableChoice_of_max.{0, u} hCC
  set σ := ⨆ k, ξ k
  -- `T k`：`σ.ToType` 中对应于小于 `ξ k` 的序数的元素，它们可数。
  let T : ℕ → Set σ.ToType := fun k => {x | (ToType.mk.symm x : Ordinal) < ξ k}
  have hT : ∀ k, (T k).Countable := by
    intro k
    have hc : Countable (Iio (ξ k)) := (Cardinal.countable_Iio_of_lt_omega_one (h k)).to_subtype
    have hinj : Function.Injective fun x : T k =>
        (⟨(ToType.mk.symm x.1 : Ordinal), x.2⟩ : Iio (ξ k)) := by
      intro x y hxy
      have h2 := congrArg Subtype.val hxy
      exact Subtype.ext (ToType.mk.symm.injective (Subtype.ext h2))
    exact Set.countable_coe_iff.1 hinj.countable
  -- 可数选择：为每个 `k` 取一个在 `T k` 上单射的 `g k`。
  obtain ⟨g, hg⟩ := hCC0 (fun k => {f : σ.ToType → ℕ | InjOn f (T k)}) fun k =>
    countable_iff_exists_injOn.1 (hT k)
  have hex : ∀ x : σ.ToType, ∃ k, x ∈ T k := fun x => Ordinal.lt_iSup_iff.1 (ToType.mk.symm x).2
  classical
  let K : σ.ToType → ℕ := fun x => Nat.find (hex x)
  have hinj : Function.Injective fun x => (K x, g (K x) x) := by
    intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have hx : x ∈ T (K x) := Nat.find_spec (hex x)
    have hy : y ∈ T (K x) := by rw [h1]; exact Nat.find_spec (hex y)
    rw [← h1] at h2
    exact hg (K x) hx hy h2
  exact lt_omega_one_of_countable_toType hinj.countable

/-- 命题 25.1 第 4 条：设可数选择公理成立，`X` 是度量空间，则 `X` 的 Borel 集恰好是属于某个
`Σ⁰_ξ`（`1 ≤ ξ < ω₁`）的集合。 -/
theorem measurableSet_iff_exists_isSigma0 (hCC : AC.CountableChoice.{u}) {X : Type u}
    [MetricSpace X] (A : Set X) :
    MeasurableSet[borel X] A ↔ ∃ ξ : Ordinal.{0}, 1 ≤ ξ ∧ ξ < ω₁ ∧ IsSigma0 ξ A := by
  refine ⟨fun hA => ?_, fun ⟨_, _, _, hA⟩ => hA.measurableSet⟩
  have h1ω : (1 : Ordinal.{0}) < ω₁ := one_lt_omega0.trans omega0_lt_omega_one
  -- 各层的并 `𝒮` 是包含开集的 σ-代数。
  refine MeasurableSpace.generateFrom_induction {s : Set X | IsOpen s}
    (fun B _ => ∃ ξ : Ordinal.{0}, 1 ≤ ξ ∧ ξ < ω₁ ∧ IsSigma0 ξ B) ?_ ?_ ?_ ?_ A hA
  · exact fun t ht _ => ⟨1, le_rfl, h1ω, .isOpen ht⟩
  · exact ⟨1, le_rfl, h1ω, .isOpen isOpen_empty⟩
  · -- 补集：`Π⁰_ξ ⊆ Σ⁰_(ξ+1)`，`ξ + 1 < ω₁`。
    rintro t - ⟨ξ, h1, hω, ht⟩
    exact ⟨ξ + 1, h1.trans (le_self_add), (isSuccLimit_omega 1).add_one_lt hω,
      (isPi0_compl_iff.2 ht).isSigma0_of_lt h1 (lt_add_one ξ)⟩
  · -- 可数并：`ξ k` 取最小的层，`ξ = sup ξ k` 可数，各项属于 `Σ⁰_(ξ+1)`，再用第 3 条。
    intro s _ hs
    let ξ : ℕ → Ordinal.{0} := fun k => sInf {ζ | 1 ≤ ζ ∧ ζ < ω₁ ∧ IsSigma0 ζ (s k)}
    have hξ : ∀ k, 1 ≤ ξ k ∧ ξ k < ω₁ ∧ IsSigma0 (ξ k) (s k) := fun k => csInf_mem (hs k)
    have hsup : (⨆ k, ξ k) < ω₁ := iSup_lt_omega_one_of_countableChoice hCC fun k => (hξ k).2.1
    refine ⟨(⨆ k, ξ k) + 1, ((hξ 0).1.trans (Ordinal.le_iSup ξ 0)).trans (le_self_add),
      (isSuccLimit_omega 1).add_one_lt hsup, isSigma0_iUnion hCC fun k => ?_⟩
    exact (hξ k).2.2.mono ((Ordinal.le_iSup ξ k).trans (le_self_add))

/-! ## 定理 25.1 -/

/-- 定理 25.1（Lebesgue）的陈述：设可数选择公理成立。对每个 `1 ≤ ξ < ω₁`，有 `ℕ^ℕ` 的子集属于
`Σ⁰_ξ` 而不属于 `Π⁰_ξ`，并且 `Σ⁰_ξ(ℕ^ℕ)` 是 `Σ⁰_(ξ+1)(ℕ^ℕ)` 的真子集。 -/
def BorelHierarchyStrict : Prop :=
  AC.CountableChoice.{0} → ∀ ξ : Ordinal.{0}, 1 ≤ ξ → ξ < ω₁ →
    (∃ A : Set (ℕ → ℕ), IsSigma0 ξ A ∧ ¬ IsPi0 ξ A) ∧
      {A : Set (ℕ → ℕ) | IsSigma0 ξ A} ⊂ {A | IsSigma0 (ξ + 1) A}

end AC.Ch25
