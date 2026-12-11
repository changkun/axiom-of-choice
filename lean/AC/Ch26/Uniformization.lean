import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.Rat
import AC.Ch25.Analytic

/-!
# 截线与一致化（定义 26.1，命题 26.1）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 平面集合 `P ⊆ X × Y` 是 `Set (X × Y)`。截线 `P_x` 是 `slice P x`，投影是 `proj P`。
* 一致化写成它的图像 `G ⊆ X × Y`（`IsUniformization P G`）：`G ⊆ P`，并且对投影中的每个 `x`
  恰有一个 `y` 使 `(x, y) ∈ G`。这样的 `G` 就是一个定义域恰为投影、在每个 `x` 处取 `P_x` 中的点
  的函数的图像。原像 `f⁻¹[U]` 是 `preimg G U`。
* 由 Lean 的函数 `f : X → Y` 和定义域 `D` 给出的图像是 `graphOn D f`。
* Borel 集是 `MeasurableSet[borel X]`，与第 0.6 节相同。Borel 一致化是 `IsBorelUniformization`。
* 26.1 节中"Borel 一致化的图像是 Borel 集"是 `IsBorelUniformization.measurableSet`。
* 命题 26.1 照正文证明：`r` 是 `nearestRadius P`，`f` 是 `nearestPoint P`，`K_c` 是 `nearSet P c`。
  第一步用 Mathlib 的 `generalized_tube_lemma`；第三步由 `{x | r(x) < a}` 的可测性经 Mathlib 的
  `measurable_of_Iio` 得到每个开集的原像可测。"如果 `-r(x) ∈ P_x`"这一判断用 Lean 的经典逻辑。
-/

namespace AC.Ch26

universe u v

open Set MeasureTheory Topology

section Definitions

variable {X : Type u} {Y : Type v}

/-- 定义 26.1：`P` 在 `x` 处的截线 `P_x = {y | (x, y) ∈ P}`。 -/
def slice (P : Set (X × Y)) (x : X) : Set Y := {y | (x, y) ∈ P}

/-- 定义 26.1：`P` 在 `X` 上的投影，即截线 `P_x` 非空的 `x` 组成的集合。 -/
def proj (P : Set (X × Y)) : Set X := {x | (slice P x).Nonempty}

/-- 定义 26.1：投影就是 `P` 在第一个坐标下的像。 -/
theorem proj_eq_image_fst (P : Set (X × Y)) : proj P = Prod.fst '' P := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(x, y), hy, rfl⟩
  · rintro ⟨⟨x', y⟩, hp, rfl⟩
    exact ⟨y, hp⟩

/-- 定义 26.1：`G` 是 `P` 的一致化，函数写成它的图像：`G ⊆ P`，并且对投影中的每个 `x`，恰有一个 `y`
使 `(x, y) ∈ G`。 -/
def IsUniformization (P G : Set (X × Y)) : Prop :=
  G ⊆ P ∧ ∀ x ∈ proj P, ∃! y, (x, y) ∈ G

/-- 26.1 节：图像为 `G` 的函数 `f` 下集合 `U` 的原像 `f⁻¹[U] = {x | 有 y ∈ U 使 (x, y) ∈ G}`。 -/
def preimg (G : Set (X × Y)) (U : Set Y) : Set X := {x | ∃ y ∈ U, (x, y) ∈ G}

/-- 26.1 节：定义在 `D` 上的函数 `f` 的图像 `{(x, f x) | x ∈ D}`。 -/
def graphOn (D : Set X) (f : X → Y) : Set (X × Y) := {p | p.1 ∈ D ∧ f p.1 = p.2}

/-- 26.1 节：`f⁻¹[U]` 对定义在 `D` 上的函数就是 `D ∩ f⁻¹' U`。 -/
theorem preimg_graphOn (D : Set X) (f : X → Y) (U : Set Y) :
    preimg (graphOn D f) U = D ∩ f ⁻¹' U := by
  ext x
  constructor
  · rintro ⟨y, hy, hxD, hfy⟩
    have hfy' : f x = y := hfy
    exact ⟨hxD, show f x ∈ U from hfy' ▸ hy⟩
  · rintro ⟨hxD, hU⟩
    exact ⟨f x, hU, hxD, rfl⟩

/-- 定义 26.1：定义在投影上、在每个 `x` 处取 `P_x` 中的点的函数，它的图像是 `P` 的一致化。 -/
theorem isUniformization_graphOn {P : Set (X × Y)} {f : X → Y}
    (hf : ∀ x ∈ proj P, f x ∈ slice P x) : IsUniformization P (graphOn (proj P) f) := by
  refine ⟨?_, fun x hx => ⟨f x, ⟨hx, rfl⟩, fun y hy => hy.2.symm⟩⟩
  rintro ⟨x, y⟩ ⟨hx, hfy⟩
  have hfy' : f x = y := hfy
  subst hfy'
  exact hf x hx

/-- 26.1 节：`G` 是 `P` 的 Borel 一致化：它是 `P` 的一致化，它的定义域（`P` 的投影）是 Borel 集，
并且 `Y` 的每个开集的原像是 Borel 集。 -/
def IsBorelUniformization [TopologicalSpace X] [TopologicalSpace Y] (P G : Set (X × Y)) : Prop :=
  IsUniformization P G ∧ MeasurableSet[borel X] (proj P) ∧
    ∀ U : Set Y, IsOpen U → MeasurableSet[borel X] (preimg G U)

/-- 26.1 节：`Y` 有可数的拓扑基 `B n` 时，Borel 一致化的图像是 Borel 集：它是
`{(x, y) | x ∈ D，并且对每个 n，y ∈ B n 推出 x ∈ f⁻¹[B n]}`。 -/
theorem IsBorelUniformization.measurableSet [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] [T1Space Y] {P G : Set (X × Y)} (h : IsBorelUniformization P G) :
    MeasurableSet[borel (X × Y)] G := by
  obtain ⟨⟨hGP, hG⟩, hD, hpre⟩ := h
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis Y
  have hfst : @Measurable (X × Y) X (borel (X × Y)) (borel X) Prod.fst :=
    continuous_fst.borel_measurable
  have hsnd : @Measurable (X × Y) Y (borel (X × Y)) (borel Y) Prod.snd :=
    continuous_snd.borel_measurable
  have hGeq : G = Prod.fst ⁻¹' proj P ∩
      ⋂ b ∈ B, ((Prod.snd ⁻¹' b)ᶜ ∪ Prod.fst ⁻¹' preimg G b) := by
    ext ⟨x, y⟩
    simp only [mem_inter_iff, mem_preimage, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro hxy
      have hx : x ∈ proj P := ⟨y, hGP hxy⟩
      exact ⟨hx, fun b _ => or_iff_not_imp_left.2 fun hy => ⟨y, not_not.1 hy, hxy⟩⟩
    · rintro ⟨hx, hall⟩
      obtain ⟨y₀, hy₀, huniq⟩ := hG x hx
      by_contra hne
      have hyy : y ≠ y₀ := fun h => hne (h ▸ hy₀)
      -- 有基本开集含 `y` 而不含 `f(x) = y₀`。
      obtain ⟨b, hbB, hyb, hb⟩ := hB.isOpen_iff.1 (isOpen_compl_singleton (x := y₀)) y hyy
      rcases hall b hbB with hn | ⟨y', hy'b, hy'⟩
      · exact hn hyb
      · exact hb hy'b (huniq y' hy')
  rw [hGeq]
  refine MeasurableSet.inter (hfst hD) (MeasurableSet.biInter hBc fun b hb => ?_)
  exact ((hsnd (MeasurableSpace.measurableSet_generateFrom (hB.isOpen hb))).compl).union
    (hfst (hpre b (hB.isOpen hb)))

end Definitions

/-! ## 命题 26.1 -/

section Nearest

/-- 命题 26.1：`r(x) = inf {|y| : y ∈ P_x}`。截线为空时 Lean 的下确界是 `0`。 -/
noncomputable def nearestRadius (P : Set (ℝ × ℝ)) (x : ℝ) : ℝ := sInf ((fun y => |y|) '' slice P x)

open Classical in
/-- 命题 26.1：若 `-r(x) ∈ P_x`，`f(x) = -r(x)`，否则 `f(x) = r(x)`。 -/
noncomputable def nearestPoint (P : Set (ℝ × ℝ)) (x : ℝ) : ℝ :=
  if -nearestRadius P x ∈ slice P x then -nearestRadius P x else nearestRadius P x

/-- 命题 26.1 的证明：`K_c = {x | P_x ∩ [-c, c] ≠ ∅}`。 -/
def nearSet (P : Set (ℝ × ℝ)) (c : ℝ) : Set ℝ := {x | (slice P x ∩ Icc (-c) c).Nonempty}

variable {P : Set (ℝ × ℝ)}

/-- 命题 26.1 的证明：截线是闭集。 -/
theorem isClosed_slice (hP : IsClosed P) (x : ℝ) : IsClosed (slice P x) :=
  hP.preimage (Continuous.prodMk_right x)

/-- 命题 26.1 第一步：`K_c` 是闭集。`x ∉ K_c` 时 `{x} × [-c, c]` 落在开集 `P` 的补集中，由
`[-c, c]` 的紧性，有开集 `u ∋ x` 和 `v ⊇ [-c, c]` 使 `u × v` 与 `P` 不相交（Mathlib 的
`generalized_tube_lemma`），于是 `u` 与 `K_c` 不相交。 -/
theorem isClosed_nearSet (hP : IsClosed P) (c : ℝ) : IsClosed (nearSet P c) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hsub : ({x} : Set ℝ) ×ˢ Icc (-c) c ⊆ Pᶜ := by
    rintro ⟨x', y⟩ ⟨hx', hy⟩ hxy
    rw [mem_singleton_iff] at hx'
    subst hx'
    exact hx ⟨y, hxy, hy⟩
  obtain ⟨u, v, hu, -, hxu, hcv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hP.isOpen_compl hsub
  refine Filter.mem_of_superset (hu.mem_nhds (hxu rfl)) fun x' hx' ⟨y, hy, hyc⟩ => ?_
  exact huv ⟨hx', hcv hyc⟩ hy

/-- 命题 26.1 第二步的证明所用：`r(x) ≥ 0`。 -/
theorem nearestRadius_nonneg (x : ℝ) : 0 ≤ nearestRadius P x := by
  rw [nearestRadius]
  by_cases h : ((fun y => |y|) '' slice P x).Nonempty
  · exact le_csInf h (by rintro _ ⟨y, -, rfl⟩; exact abs_nonneg y)
  · rw [not_nonempty_iff_eq_empty.1 h, Real.sInf_empty]

/-- 命题 26.1 第二步的证明所用：`y ∈ P_x` 时 `r(x) ≤ |y|`。 -/
theorem nearestRadius_le {x y : ℝ} (hy : y ∈ slice P x) : nearestRadius P x ≤ |y| :=
  csInf_le ⟨0, by rintro _ ⟨z, -, rfl⟩; exact abs_nonneg z⟩ ⟨y, hy, rfl⟩

/-- 命题 26.1 第二步：`x ∈ D` 时 `f(x) ∈ P_x`。若 `r(x)` 和 `-r(x)` 都不属于闭集 `P_x`，有 `ε > 0`
使两个开区间都与 `P_x` 不相交，`r(x) + ε` 也是下界，矛盾。 -/
theorem nearestPoint_mem (hP : IsClosed P) {x : ℝ} (hx : x ∈ proj P) :
    nearestPoint P x ∈ slice P x := by
  set r := nearestRadius P x
  have key : r ∈ slice P x ∨ -r ∈ slice P x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have ho := (isClosed_slice hP x).isOpen_compl
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 ho r h1
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.1 ho (-r) h2
    set ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    have hlow : ∀ y ∈ slice P x, r + ε ≤ |y| := by
      intro y hy
      by_contra hlt
      push Not at hlt
      have hry : r ≤ |y| := nearestRadius_le hy
      rcases le_or_gt 0 y with h0 | h0
      · rw [abs_of_nonneg h0] at hlt hry
        have : y ∈ Metric.ball r ε₁ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [min_le_left ε₁ ε₂]
        exact hb₁ this hy
      · rw [abs_of_neg h0] at hlt hry
        have : y ∈ Metric.ball (-r) ε₂ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [min_le_right ε₁ ε₂]
        exact hb₂ this hy
    obtain ⟨y₀, hy₀⟩ := hx
    have : r + ε ≤ r := le_csInf ⟨|y₀|, y₀, hy₀, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hlow y hy)
    linarith
  rw [nearestPoint]
  split_ifs with h
  · exact h
  · exact key.resolve_right h

/-- 命题 26.1 第二步：`D = ⋃ K_n`，是 Borel 集。 -/
theorem proj_eq_iUnion_nearSet : proj P = ⋃ n : ℕ, nearSet P n := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨n, hn⟩ := exists_nat_ge |y|
    exact ⟨n, y, hy, abs_le.1 hn⟩
  · rintro ⟨n, y, hy, -⟩
    exact ⟨y, hy⟩

/-- 命题 26.1 第三步：`c ≥ 0` 时 `{x ∈ D | r(x) ≤ c} = K_c`。 -/
theorem nearestRadius_le_iff (hP : IsClosed P) {c : ℝ} {x : ℝ} (hx : x ∈ proj P) :
    nearestRadius P x ≤ c ↔ x ∈ nearSet P c := by
  constructor
  · intro hc
    refine ⟨nearestPoint P x, nearestPoint_mem hP hx, ?_⟩
    have hr := nearestRadius_nonneg (P := P) x
    rw [nearestPoint]
    split_ifs <;> constructor <;> linarith
  · rintro ⟨y, hy, hyc⟩
    exact (nearestRadius_le hy).trans (abs_le.2 hyc)

/-- 命题 26.1 第三步：`r` 是 Borel 函数。`a > 0` 时 `{x | r(x) < a}` 是 `D` 的补集与满足
`0 ≤ q < a` 的有理数 `q` 对应的 `K_q` 的并；`a ≤ 0` 时它是空集。开集的原像由此可测，这一步引用
Mathlib 的 `measurable_of_Iio`（Borel 集由半直线 `{y | y < a}` 生成）。 -/
theorem measurable_nearestRadius (hP : IsClosed P) : Measurable (nearestRadius P) := by
  have hD : MeasurableSet (proj P) := by
    rw [proj_eq_iUnion_nearSet]
    exact MeasurableSet.iUnion fun n => (isClosed_nearSet hP n).measurableSet
  refine measurable_of_Iio fun a => ?_
  rcases le_or_gt a 0 with ha | ha
  · have : nearestRadius P ⁻¹' Iio a = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact ha.trans (nearestRadius_nonneg x)
    rw [this]
    exact MeasurableSet.empty
  · have : nearestRadius P ⁻¹' Iio a =
        (proj P)ᶜ ∪ ⋃ q ∈ {q : ℚ | 0 ≤ (q : ℝ) ∧ (q : ℝ) < a}, nearSet P q := by
      ext x
      simp only [mem_preimage, mem_Iio, mem_union, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
        exists_prop]
      constructor
      · intro hxa
        by_cases hx : x ∈ proj P
        · right
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hxa
          exact ⟨q, ⟨(nearestRadius_nonneg x).trans hq1.le, hq2⟩,
            (nearestRadius_le_iff hP hx).1 hq1.le⟩
        · left
          exact hx
      · rintro (hx | ⟨q, ⟨-, hqa⟩, hxq⟩)
        · have : slice P x = ∅ := not_nonempty_iff_eq_empty.1 hx
          rw [nearestRadius, this, image_empty, Real.sInf_empty]
          exact ha
        · obtain ⟨y, hy, hyc⟩ := hxq
          have hx : x ∈ proj P := ⟨y, hy⟩
          exact ((nearestRadius_le_iff hP hx).2 ⟨y, hy, hyc⟩).trans_lt hqa
    rw [this]
    exact hD.compl.union (MeasurableSet.biUnion (to_countable _) fun q _ =>
      (isClosed_nearSet hP q).measurableSet)

/-- 命题 26.1 第四步：`f` 是 Borel 函数。`N = {x | (x, -r(x)) ∈ P}` 是 Borel 集，`f` 在 `N` 上等于
`-r`，在 `N` 之外等于 `r`。 -/
theorem measurable_nearestPoint (hP : IsClosed P) : Measurable (nearestPoint P) := by
  have hr := measurable_nearestRadius hP
  have hN : MeasurableSet {x | -nearestRadius P x ∈ slice P x} :=
    (measurable_id.prodMk hr.neg) hP.measurableSet
  classical
  have : nearestPoint P = fun x =>
      if x ∈ {x | -nearestRadius P x ∈ slice P x} then -nearestRadius P x else nearestRadius P x := by
    ext x
    simp only [nearestPoint, mem_ofPred_eq]
  rw [this]
  exact Measurable.ite hN hr.neg hr

/-- 命题 26.1（闭集的最近点一致化）：设 `P ⊆ ℝ × ℝ` 是闭集，`D` 是它的投影。则 `D` 是 Borel 集，
`x ∈ D` 时 `f(x) ∈ P_x`，并且 `f`（定义在 `D` 上，即图像 `graphOn D f`）是 `P` 的 Borel 一致化。 -/
theorem nearestPoint_isBorelUniformization (hP : IsClosed P) :
    MeasurableSet[borel ℝ] (proj P) ∧ (∀ x ∈ proj P, nearestPoint P x ∈ slice P x) ∧
      IsBorelUniformization P (graphOn (proj P) (nearestPoint P)) := by
  rw [← BorelSpace.measurable_eq (α := ℝ)]
  have hD : MeasurableSet (proj P) := by
    rw [proj_eq_iUnion_nearSet]
    exact MeasurableSet.iUnion fun n => (isClosed_nearSet hP n).measurableSet
  have hmem : ∀ x ∈ proj P, nearestPoint P x ∈ slice P x := fun x hx => nearestPoint_mem hP hx
  refine ⟨hD, hmem, isUniformization_graphOn hmem, ?_, fun U hU => ?_⟩
  · rw [← BorelSpace.measurable_eq (α := ℝ)]
    exact hD
  · rw [← BorelSpace.measurable_eq (α := ℝ), preimg_graphOn]
    exact hD.inter (measurable_nearestPoint hP hU.measurableSet)

end Nearest

end AC.Ch26
