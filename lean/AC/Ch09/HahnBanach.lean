import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Operator.Extend
import AC.Ch09.Compact
import AC.Ch07.Principles

/-!
# Hahn–Banach 定理（第 9 章 9.3 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

实向量空间是 `AddCommGroup L` 加上 `Module ℝ L`。子空间 `N` 连同其上的线性泛函 `g`
写成 Mathlib 的 `LinearPMap`：`g : L →ₗ.[ℝ] ℝ` 的定义域 `g.domain` 是子空间，`g y` 是它在
`y : g.domain` 处的值；`g ≤ h` 说 `h` 的定义域包含 `g` 的定义域，并且 `h` 扩张 `g`。

* 定义 9.2 是 `IsSublinear`。
* 引理 9.4：按正文的证明。`c⁻`、`c⁺` 是 `cMinus`、`cPlus`；实数的上确界 `⨆` 对无上界的集合
  取值 `0`，所以陈述中写出两个集合有界，这就是正文"`c⁻`、`c⁺` 都是实数"的意思。扩张 `h` 是
  Mathlib 的 `LinearPMap.supSpanSingleton`。
* 定理 9.3：命题是第 7 章的 `AC.Ch07.HahnBanach`（定理 7.14 中的命题），引用 Mathlib 的
  证明是第 7 章的 `AC.Ch07.hahnBanach`。`hahnBanach_of_ultrafilterLemma` 以超滤子引理为假设，
  按正文在证明之后说的论证：所求的 `g` 是乘积 `∏_{w ∈ L} [-p(-w), p(w)]` 中的点，它由定理 9.1
  是紧的，各个闭区间的紧性来自定理 0.6.4（`compactSpace_Icc`）。论证写在
  `exists_extension_of_ultrafilterLemma` 中，那里子空间上的泛函写成部分线性映射。
* 推论 9.1：以 Hahn–Banach 定理为假设，按正文的证明；以超滤子引理为假设的形式由定理 9.3
  得到。有界线性泛函是 Mathlib 的 `M →L[ℝ] ℝ`（连续即有界，定理 0.6.8），`‖f‖` 是 Mathlib
  的算子范数。
* 命题 9.2：按正文的证明，沿稠密的序列逐维扩张，每一步由引理 9.4 取 `c = c⁺`；
  稠密子空间上的泛函延拓到全空间，引用 Mathlib 的 `ContinuousLinearMap.extend`。
-/

namespace AC.Ch09

universe u

open Set

variable {L : Type u} [AddCommGroup L] [Module ℝ L]

/-! ### 定义 9.2 与引理 9.4 -/

/-- 定义 9.2：`p` 是实向量空间 `L` 上的次线性泛函。 -/
def IsSublinear (p : L → ℝ) : Prop :=
  (∀ x y, p (x + y) ≤ p x + p y) ∧ ∀ a : ℝ, 0 ≤ a → ∀ x, p (a • x) = a * p x

/-- 定义 9.2 之后：次线性泛函满足 `p 0 = 0`。 -/
theorem IsSublinear.map_zero {p : L → ℝ} (hp : IsSublinear p) : p 0 = 0 := by
  simpa using hp.2 0 le_rfl 0

/-- 定义 9.2 之后：次线性泛函满足 `-p (-x) ≤ p x`，因为 `0 = p 0 ≤ p x + p (-x)`。 -/
theorem IsSublinear.neg_le {p : L → ℝ} (hp : IsSublinear p) (x : L) : -p (-x) ≤ p x := by
  have := hp.1 x (-x)
  rw [add_neg_cancel, hp.map_zero] at this
  linarith

/-- 引理 9.4：`c⁻ = sup_{y ∈ N} (-p(-y - v) - g y)`。 -/
noncomputable def cMinus (p : L → ℝ) (g : L →ₗ.[ℝ] ℝ) (v : L) : ℝ :=
  ⨆ y : g.domain, (-p (-(y : L) - v) - g y)

/-- 引理 9.4：`c⁺ = inf_{y ∈ N} (p(y + v) - g y)`。 -/
noncomputable def cPlus (p : L → ℝ) (g : L →ₗ.[ℝ] ℝ) (v : L) : ℝ :=
  ⨅ y : g.domain, (p ((y : L) + v) - g y)

/-- 引理 9.4 的证明：对 `y, z ∈ N`，`-p(-z - v) - g z ≤ p(y + v) - g y`。 -/
theorem cMinus_term_le_cPlus_term {p : L → ℝ} (hp : IsSublinear p) (g : L →ₗ.[ℝ] ℝ)
    (hg : ∀ y : g.domain, g y ≤ p y) (v : L) (y z : g.domain) :
    -p (-(z : L) - v) - g z ≤ p ((y : L) + v) - g y := by
  -- `g y - g z = g (y - z) ≤ p (y - z) ≤ p (y + v) + p (-z - v)`。
  have h1 : g y - g z ≤ p ((y : L) - z) := by
    rw [← LinearPMap.map_sub]
    exact hg (y - z)
  have h2 : p ((y : L) - z) ≤ p ((y : L) + v) + p (-(z : L) - v) := by
    have := hp.1 ((y : L) + v) (-(z : L) - v)
    rwa [show (y : L) + v + (-(z : L) - v) = (y : L) - z by abel] at this
  linarith

/-- 引理 9.4 的证明：`c⁻ ≤ c ≤ c⁺` 时，`h = g.supSpanSingleton v c hv`，即
`h (y + t v) = g y + t c`，在它的定义域 `N + ℝ v` 上满足 `h ≤ p`。 -/
theorem supSpanSingleton_le (p : L → ℝ) (hp : IsSublinear p) (g : L →ₗ.[ℝ] ℝ)
    (hg : ∀ y : g.domain, g y ≤ p y) (v : L) (hv : v ∉ g.domain) (c : ℝ)
    (hc1 : cMinus p g v ≤ c) (hc2 : c ≤ cPlus p g v) :
    ∀ x : (g.supSpanSingleton v c hv).domain, g.supSpanSingleton v c hv x ≤ p x := by
  have key := cMinus_term_le_cPlus_term hp g hg v
  have hA : BddAbove (range fun z : g.domain => -p (-(z : L) - v) - g z) :=
    ⟨_, by rintro _ ⟨z, rfl⟩; exact key 0 z⟩
  have hB : BddBelow (range fun y : g.domain => p ((y : L) + v) - g y) :=
    ⟨_, by rintro _ ⟨y, rfl⟩; exact key y 0⟩
  -- `h ≤ p`：把 `x` 写成 `y + t v`，分 `t > 0`、`t = 0`、`t < 0` 三种情形。
  rintro ⟨x, hx⟩
  obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hval := LinearPMap.supSpanSingleton_apply_mk g v c hv y hy t
  simp only [RingHom.id_apply, smul_eq_mul] at hval
  show g.supSpanSingleton v c hv ⟨y + t • v, hx⟩ ≤ p (y + t • v)
  rw [hval]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · -- `t < 0`：在 `c⁻` 的定义中取 `z = t⁻¹ y`。
    let z : g.domain := t⁻¹ • ⟨y, hy⟩
    have h1 : -p (-(z : L) - v) - g z ≤ c := (le_ciSup hA z).trans hc1
    have hgz : g z = t⁻¹ * g ⟨y, hy⟩ := by
      rw [LinearPMap.map_smul, smul_eq_mul]
    have hz : (z : L) = t⁻¹ • y := rfl
    have hpz : p (y + t • v) = -t * p (-(z : L) - v) := by
      rw [← hp.2 (-t) (by linarith), hz, smul_sub, smul_neg, smul_smul,
        show -t * t⁻¹ = -1 by rw [neg_mul, mul_inv_cancel₀ ht.ne], neg_smul, one_smul, neg_neg, neg_smul, sub_neg_eq_add]
    rw [hpz]
    rw [hgz] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ -t by linarith)
    have h3 : -t * (t⁻¹ * g ⟨y, hy⟩) = -g ⟨y, hy⟩ := by
      rw [neg_mul, ← mul_assoc, mul_inv_cancel₀ ht.ne, one_mul]
    nlinarith
  · simp only [zero_smul, add_zero, zero_mul]
    exact hg ⟨y, hy⟩
  · -- `t > 0`：在 `c⁺` 的定义中取 `z = t⁻¹ y`。
    let z : g.domain := t⁻¹ • ⟨y, hy⟩
    have h1 : c ≤ p ((z : L) + v) - g z := hc2.trans (ciInf_le hB z)
    have hgz : g z = t⁻¹ * g ⟨y, hy⟩ := by
      rw [LinearPMap.map_smul, smul_eq_mul]
    have hz : (z : L) = t⁻¹ • y := rfl
    have hpz : p (y + t • v) = t * p ((z : L) + v) := by
      rw [← hp.2 t ht.le, hz, smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    rw [hpz]
    rw [hgz] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 ht.le
    have h3 : t * (t⁻¹ * g ⟨y, hy⟩) = g ⟨y, hy⟩ := by
      rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    nlinarith

/-- 引理 9.4（一步扩张）：设 `p` 是次线性泛函，`g` 是子空间 `N` 上的线性泛函，在 `N` 上
`g ≤ p`，`v ∉ N`。则 `c⁻ ≤ c⁺` 都是实数，并且对每个 `c⁻ ≤ c ≤ c⁺`，`h (y + t v) = g y + t c`
是 `N + ℝ v` 上扩张 `g` 的线性泛函，在 `N + ℝ v` 上 `h ≤ p`。 -/
theorem one_step_extension (p : L → ℝ) (hp : IsSublinear p) (g : L →ₗ.[ℝ] ℝ)
    (hg : ∀ y : g.domain, g y ≤ p y) (v : L) (hv : v ∉ g.domain) :
    BddAbove (range fun y : g.domain => -p (-(y : L) - v) - g y) ∧
      BddBelow (range fun y : g.domain => p ((y : L) + v) - g y) ∧
      cMinus p g v ≤ cPlus p g v ∧
      ∀ c, cMinus p g v ≤ c → c ≤ cPlus p g v →
        ∃ h : L →ₗ.[ℝ] ℝ, h.domain = g.domain ⊔ Submodule.span ℝ {v} ∧ g ≤ h ∧
          (∀ (y : g.domain) (t : ℝ) (hyt : (y : L) + t • v ∈ h.domain),
            h ⟨(y : L) + t • v, hyt⟩ = g y + t * c) ∧
          ∀ x : h.domain, h x ≤ p x := by
  have key := cMinus_term_le_cPlus_term hp g hg v
  -- 两个集合有界：`0 ∈ N`。
  have hA : BddAbove (range fun z : g.domain => -p (-(z : L) - v) - g z) :=
    ⟨_, by rintro _ ⟨z, rfl⟩; exact key 0 z⟩
  have hB : BddBelow (range fun y : g.domain => p ((y : L) + v) - g y) :=
    ⟨_, by rintro _ ⟨y, rfl⟩; exact key y 0⟩
  -- 左边对 `z` 取上确界、右边对 `y` 取下确界，得 `c⁻ ≤ c⁺`。
  have hle : cMinus p g v ≤ cPlus p g v := ciSup_le fun z => le_ciInf fun y => key y z
  refine ⟨hA, hB, hle, fun c hc1 hc2 => ⟨g.supSpanSingleton v c hv,
    LinearPMap.domain_supSpanSingleton _ _ _ _, LinearPMap.left_le_sup _ _ _, ?_, ?_⟩⟩
  · -- `h (y + t v) = g y + t c`。
    intro y t hyt
    have := LinearPMap.supSpanSingleton_apply_mk g v c hv y y.2 t
    simpa [smul_eq_mul] using this
  · exact supSpanSingleton_le p hp g hg v hv c hc1 hc2

/-! ### 定理 9.3 -/

/-- 定理 9.3 的证明（只用超滤子引理）：逐维扩张有限多次，把有限多个向量放进定义域，
仍有 `h ≤ p`。每一步由引理 9.4 取 `c = c⁻`。 -/
theorem exists_extension_finset (p : L → ℝ) (hp : IsSublinear p) (f : L →ₗ.[ℝ] ℝ)
    (hf : ∀ x : f.domain, f x ≤ p x) (S : Finset L) :
    ∃ h : L →ₗ.[ℝ] ℝ, f ≤ h ∧ (∀ w ∈ S, w ∈ h.domain) ∧ ∀ x : h.domain, h x ≤ p x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨f, le_rfl, by simp, hf⟩
  | insert w S _ ih =>
    obtain ⟨h, hfh, hS, hh⟩ := ih
    by_cases hw : w ∈ h.domain
    · refine ⟨h, hfh, fun x hx => ?_, hh⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hw
      · exact hS x hx
    · obtain ⟨-, -, hle, hext⟩ := one_step_extension p hp h hh w hw
      obtain ⟨h', hdom, hhh', -, hh'⟩ := hext (cMinus p h w) le_rfl hle
      refine ⟨h', hfh.trans hhh', fun x hx => ?_, hh'⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [hdom]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
      · exact hhh'.1 (hS x hx)

/-- 定理 9.3 的证明（只用超滤子引理）：约束的种类。`add x y` 要求在 `x`、`y`、`x + y` 上可加，
`smul a x` 要求在 `x`、`a x` 上齐次，`agree m` 要求在 `m ∈ M` 上与 `f` 相同。 -/
inductive Constraint (L : Type u) (M : Set L) : Type u
  | add (x y : L)
  | smul (a : ℝ) (x : L)
  | agree (m : M)

/-- 定理 9.3 的证明：设超滤子引理成立，子空间 `f.domain` 上满足 `f ≤ p` 的线性泛函 `f`
（写成部分线性映射）延拓为 `L` 上满足 `g ≤ p` 的线性泛函。按正文在证明之后说的论证：
所求的 `g` 是乘积 `∏_{w ∈ L} [-p(-w), p(w)]` 中的点；每个约束定义一个闭集；由引理 9.4，
任意有限多个闭集有公共点；由定理 9.1，乘积是紧的，全体闭集有公共点。 -/
theorem exists_extension_of_ultrafilterLemma (hUL : UltrafilterLemma.{u}) (p : L → ℝ)
    (hadd : ∀ x y, p (x + y) ≤ p x + p y) (hhom : ∀ a : ℝ, 0 ≤ a → ∀ x, p (a • x) = a * p x)
    (f : L →ₗ.[ℝ] ℝ) (hf : ∀ x : f.domain, f x ≤ p x) :
    ∃ g : L →ₗ[ℝ] ℝ, (∀ x : f.domain, g x = f x) ∧ ∀ x, g x ≤ p x := by
  classical
  have hp : IsSublinear p := ⟨hadd, hhom⟩
  -- 乘积 `Q = ∏_{w ∈ L} [-p(-w), p(w)]`，由定理 9.1 是紧的；各个闭区间的紧性来自定理 0.6.4。
  let K : L → Type := fun w => Icc (-p (-w)) (p w)
  have hQ : CompactSpace (∀ w, K w) :=
    compactSpace_pi_of_ultrafilterLemma hUL L K
      (fun _ => compactSpace_Icc _ _) (fun _ => inferInstance)
  let val : (∀ w, K w) → L → ℝ := fun φ w => (φ w : ℝ)
  have hval : ∀ w, Continuous fun φ : (∀ w, K w) => val φ w :=
    fun w => continuous_subtype_val.comp (continuous_apply w)
  -- 每个约束定义 `Q` 的一个闭集。
  let T : Constraint L f.domain → Set (∀ w, K w) := fun c =>
    match c with
    | .add x y => {φ | val φ (x + y) = val φ x + val φ y}
    | .smul a x => {φ | val φ (a • x) = a * val φ x}
    | .agree m => {φ | val φ m = f m}
  have hT : ∀ c, IsClosed (T c) := by
    rintro (⟨x, y⟩ | ⟨a, x⟩ | m)
    · exact isClosed_eq (hval _) ((hval _).add (hval _))
    · exact isClosed_eq (hval _) (continuous_const.mul (hval _))
    · exact isClosed_eq (hval _) continuous_const
  -- 有限多个约束涉及的向量。
  let vecs : Constraint L f.domain → Finset L := fun c =>
    match c with
    | .add x y => {x, y}
    | .smul _ x => {x}
    | .agree _ => ∅
  -- 任意有限多个闭集有公共点：把涉及的向量放进定义域，其余坐标取 `p w`。
  have hfin : ∀ u : Finset (Constraint L f.domain), (univ ∩ ⋂ c ∈ u, T c).Nonempty := by
    intro u
    obtain ⟨h, hfh, hS, hh⟩ := exists_extension_finset p hp f hf (u.biUnion vecs)
    have hbound : ∀ w (hw : w ∈ h.domain), h ⟨w, hw⟩ ∈ Icc (-p (-w)) (p w) := by
      intro w hw
      refine ⟨?_, hh ⟨w, hw⟩⟩
      have := hh (-⟨w, hw⟩)
      rw [LinearPMap.map_neg] at this
      exact neg_le.1 this
    let φ : ∀ w, K w := fun w =>
      if hw : w ∈ h.domain then ⟨h ⟨w, hw⟩, hbound w hw⟩ else ⟨p w, hp.neg_le w, le_rfl⟩
    have hφ : ∀ w (hw : w ∈ h.domain), val φ w = h ⟨w, hw⟩ := by
      intro w hw
      simp [val, φ, hw]
    have hmem : ∀ c ∈ u, ∀ w ∈ vecs c, w ∈ h.domain :=
      fun c hc w hw => hS w (Finset.mem_biUnion.2 ⟨c, hc, hw⟩)
    refine ⟨φ, mem_univ _, mem_iInter₂.2 fun c hc => ?_⟩
    rcases c with ⟨x, y⟩ | ⟨a, x⟩ | m
    · have hx := hmem _ hc x (by simp [vecs])
      have hy := hmem _ hc y (by simp [vecs])
      show val φ (x + y) = val φ x + val φ y
      rw [hφ _ (h.domain.add_mem hx hy), hφ x hx, hφ y hy, ← LinearPMap.map_add]
      rfl
    · have hx := hmem _ hc x (by simp [vecs])
      show val φ (a • x) = a * val φ x
      rw [hφ _ (h.domain.smul_mem a hx), hφ x hx, ← smul_eq_mul, ← LinearPMap.map_smul]
      rfl
    · show val φ m = f m
      rw [hφ _ (hfh.1 m.2)]
      exact (hfh.2 rfl).symm
  -- 由定理 9.1 给出的紧性，全体闭集有公共点 `φ`。
  obtain ⟨φ, -, hφ⟩ := hQ.isCompact_univ.inter_iInter_nonempty T hT hfin
  have hφ' : ∀ c, φ ∈ T c := mem_iInter.1 hφ
  -- `φ` 给出 `L` 上的线性泛函 `g`。
  refine ⟨{ toFun := val φ
            map_add' := fun x y => hφ' (.add x y)
            map_smul' := fun a x => hφ' (.smul a x) }, fun m => hφ' (.agree m),
    fun w => (φ w).2.2⟩

/-- 定理 9.3（第 7 章定理 7.14）：设超滤子引理成立，则 Hahn–Banach 定理 `AC.Ch07.HahnBanach`
成立。子空间 `M` 上的线性泛函 `f` 看作定义域为 `M` 的部分线性映射，再用上面的论证。 -/
theorem hahnBanach_of_ultrafilterLemma : UltrafilterLemma.{u} → AC.Ch07.HahnBanach.{u} := by
  intro hUL L _ _ p hadd hhom M f hf
  exact exists_extension_of_ultrafilterLemma hUL p hadd hhom ⟨M, f⟩ hf

/-! ### 推论 9.1 -/

/-- 推论 9.1：设 Hahn–Banach 定理成立，`X` 是实赋范空间，`f` 是子空间 `M` 上的有界线性泛函，
则有 `F ∈ X*`，它在 `M` 上与 `f` 相同，并且 `‖F‖ = ‖f‖`。 -/
theorem normExtension_of_hahnBanach (hHB : AC.Ch07.HahnBanach.{u}) {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (M : Submodule ℝ X) (f : M →L[ℝ] ℝ) :
    ∃ F : X →L[ℝ] ℝ, (∀ x : M, F x = f x) ∧ ‖F‖ = ‖f‖ := by
  -- `p x = ‖f‖ ‖x‖` 是次线性泛函，在 `M` 上 `f ≤ p`。
  obtain ⟨g, hgf, hgp⟩ := hHB X (fun x => ‖f‖ * ‖x‖)
    (fun x y => by nlinarith [norm_add_le x y, norm_nonneg f])
    (fun a ha x => by rw [norm_smul, Real.norm_of_nonneg ha]; ring)
    M (f : M →ₗ[ℝ] ℝ) (fun x => (le_abs_self _).trans (f.le_opNorm x))
  -- `-F x = F (-x) ≤ p x`，所以 `|F x| ≤ ‖f‖ ‖x‖`。
  have hbound : ∀ x, ‖g x‖ ≤ ‖f‖ * ‖x‖ := by
    intro x
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, hgp x⟩
    have := hgp (-x)
    rw [map_neg, norm_neg] at this
    linarith
  let F : X →L[ℝ] ℝ := g.mkContinuous ‖f‖ hbound
  have hFf : ∀ x : M, F x = f x := hgf
  refine ⟨F, hFf, le_antisymm (LinearMap.mkContinuous_norm_le g (norm_nonneg f) hbound) ?_⟩
  -- `F` 扩张 `f`，所以 `‖F‖ ≥ ‖f‖`。
  exact f.opNorm_le_bound (norm_nonneg _) fun x => by
    rw [← hFf x]
    exact F.le_opNorm x

/-- 推论 9.1 第二句：设 Hahn–Banach 定理成立，对实赋范空间 `X` 中的每个 `x₀ ≠ 0`，有 `F ∈ X*`
使 `‖F‖ = 1`，`F x₀ = ‖x₀‖`。按正文取 `M = ℝ x₀`，`f (t x₀) = t ‖x₀‖`。 -/
theorem exists_dual_vector_of_hahnBanach (hHB : AC.Ch07.HahnBanach.{u}) {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (x₀ : X) (hx₀ : x₀ ≠ 0) :
    ∃ F : X →L[ℝ] ℝ, ‖F‖ = 1 ∧ F x₀ = ‖x₀‖ := by
  have hn : ‖x₀‖ ≠ 0 := norm_ne_zero_iff.2 hx₀
  -- `M = ℝ x₀` 上的坐标 `t x₀ ↦ t`，它的范数是 `1 / ‖x₀‖`。
  have hhomothety := LinearEquiv.toSpanNonzeroSingleton_homothety ℝ x₀ hx₀
  let coord : Submodule.span ℝ {x₀} →L[ℝ] ℝ :=
    (ContinuousLinearEquiv.ofHomothety _ _ (by positivity) hhomothety).symm
  -- `f = ‖x₀‖ · coord`，即 `f (t x₀) = t ‖x₀‖`。
  obtain ⟨g, hg⟩ := normExtension_of_hahnBanach hHB (Submodule.span ℝ {x₀}) (‖x₀‖ • coord)
  have hval : g x₀ = ‖x₀‖ := by
    have hgx : g x₀ = g (⟨x₀, Submodule.mem_span_singleton_self x₀⟩ : Submodule.span ℝ {x₀}) := rfl
    have hcx : coord ⟨x₀, _⟩ = 1 := LinearEquiv.coord_self ℝ X x₀ hx₀
    rw [hgx, hg.1]
    simp [hcx]
  refine ⟨g, le_antisymm ?_ ?_, hval⟩
  · rw [hg.2]
    -- `|f (y)| = ‖x₀‖ |coord y| ≤ ‖y‖`。
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    have hy := (ContinuousLinearEquiv.homothety_inverse _ (norm_pos_iff.2 hx₀) _ hhomothety y).le
    rw [smul_apply, norm_smul, norm_norm, one_mul]
    calc ‖x₀‖ * ‖coord y‖ ≤ ‖x₀‖ * (‖x₀‖⁻¹ * ‖y‖) := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
      _ = ‖y‖ := by rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  · have hle := g.le_opNorm x₀
    rw [hval, Real.norm_of_nonneg (norm_nonneg _)] at hle
    exact one_le_of_le_mul_right₀ (norm_pos_iff.2 hx₀) (by simpa using hle)

/-- 推论 9.1：设超滤子引理成立，有界线性泛函可以保范扩张。由定理 9.3 得到。 -/
theorem normExtension_of_ultrafilterLemma (hUL : UltrafilterLemma.{u}) {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (M : Submodule ℝ X) (f : M →L[ℝ] ℝ) :
    ∃ F : X →L[ℝ] ℝ, (∀ x : M, F x = f x) ∧ ‖F‖ = ‖f‖ :=
  normExtension_of_hahnBanach (hahnBanach_of_ultrafilterLemma hUL) M f

/-- 推论 9.1 第二句：设超滤子引理成立，对每个 `x₀ ≠ 0`，有 `F ∈ X*` 使 `‖F‖ = 1`，
`F x₀ = ‖x₀‖`。由定理 9.3 得到。 -/
theorem exists_dual_vector_of_ultrafilterLemma (hUL : UltrafilterLemma.{u}) {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (x₀ : X) (hx₀ : x₀ ≠ 0) :
    ∃ F : X →L[ℝ] ℝ, ‖F‖ = 1 ∧ F x₀ = ‖x₀‖ :=
  exists_dual_vector_of_hahnBanach (hahnBanach_of_ultrafilterLemma hUL) x₀ hx₀

/-! ### 命题 9.2 -/

/-- 命题 9.2：`X` 是可分的实赋范空间，`f` 是子空间 `M` 上的线性泛函，`r ≥ 0` 使 `M` 上
`|f x| ≤ r ‖x‖`，则有 `F ∈ X*`，它在 `M` 上与 `f` 相同，`‖F‖ ≤ r`。按正文的证明：沿稠密的
序列 `d` 每次扩张一维，每一步由引理 9.4 取 `c = c⁺`；再把稠密子空间上的泛函连续地延拓到 `X`，
这一步引用 Mathlib 的 `ContinuousLinearMap.extend`。 -/
theorem separable_extension {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] (M : Submodule ℝ X) (f : M →ₗ[ℝ] ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hf : ∀ x : M, |f x| ≤ r * ‖(x : X)‖) :
    ∃ F : X →L[ℝ] ℝ, (∀ x : M, F x = f x) ∧ ‖F‖ ≤ r := by
  classical
  -- 取一个序列 `d`，它的值组成 `X` 的稠密子集。
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  -- `p x = r ‖x‖` 是次线性泛函。
  let p : X → ℝ := fun x => r * ‖x‖
  have hp : IsSublinear p := ⟨fun x y => by
    simp only [p]
    nlinarith [norm_add_le x y], fun a ha x => by
    simp only [p]
    rw [norm_smul, Real.norm_of_nonneg ha]
    ring⟩
  -- 递归地定义 `g n`：`d n` 已在定义域中时不变，否则由引理 9.4 取 `c = c⁺` 扩张一维。
  let next : (X →ₗ.[ℝ] ℝ) → ℕ → (X →ₗ.[ℝ] ℝ) := fun g n =>
    if h : d n ∈ g.domain then g else g.supSpanSingleton (d n) (cPlus p g (d n)) h
  let g : ℕ → (X →ₗ.[ℝ] ℝ) := fun n => Nat.rec ⟨M, f⟩ (fun n g => next g n) n
  have hg_succ : ∀ n, g (n + 1) = next (g n) n := fun n => rfl
  -- 每一步：`g n ≤ g (n + 1)`，`d n` 在 `g (n + 1)` 的定义域中，`g (n + 1) ≤ p`。
  have hstep : ∀ n, (∀ x : (g n).domain, g n x ≤ p x) →
      g n ≤ g (n + 1) ∧ d n ∈ (g (n + 1)).domain ∧
        ∀ x : (g (n + 1)).domain, g (n + 1) x ≤ p x := by
    intro n hn
    rw [hg_succ]
    by_cases h : d n ∈ (g n).domain
    · have e1 : next (g n) n = g n := dite_eq_left h
      rw [e1]
      exact ⟨le_rfl, h, hn⟩
    · have e1 : next (g n) n = (g n).supSpanSingleton (d n) (cPlus p (g n) (d n)) h :=
        dite_eq_right h
      rw [e1]
      obtain ⟨-, -, hle, -⟩ := one_step_extension p hp (g n) hn (d n) h
      refine ⟨LinearPMap.left_le_sup _ _ _, ?_, supSpanSingleton_le p hp (g n) hn (d n) h _ hle le_rfl⟩
      rw [LinearPMap.domain_supSpanSingleton]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hgp : ∀ n, ∀ x : (g n).domain, g n x ≤ p x := by
    intro n
    induction n with
    | zero => exact fun x => (le_abs_self _).trans (hf x)
    | succ n ih => exact (hstep n ih).2.2
  have hmono : Monotone g := monotone_nat_of_le_succ fun n => (hstep n (hgp n)).1
  have hdir : DirectedOn (· ≤ ·) (range g) := directedOn_range.2 hmono.directed_le
  -- 所有 `g n` 的并集 `g∞` 是 `M∞` 上的线性泛函，`|g∞ x| ≤ r ‖x‖`。
  let G := LinearPMap.sSup (range g) hdir
  have hgG : ∀ n, g n ≤ G := fun n => LinearPMap.le_sSup hdir ⟨n, rfl⟩
  have hGabs : ∀ x : G.domain, ‖G x‖ ≤ r * ‖x‖ := by
    rintro ⟨x, hx⟩
    obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := (LinearPMap.mem_domain_sSup_iff (range_nonempty g) hdir).1 hx
    have hGx : G ⟨x, hx⟩ = g n ⟨x, hxn⟩ := LinearPMap.sSup_apply hdir ⟨n, rfl⟩ ⟨x, hxn⟩
    rw [hGx, Real.norm_eq_abs, abs_le]
    refine ⟨?_, hgp n ⟨x, hxn⟩⟩
    have := hgp n (-⟨x, hxn⟩)
    rw [LinearPMap.map_neg] at this
    have hn : p (-x) = r * ‖x‖ := by simp [p]
    change -(g n) ⟨x, hxn⟩ ≤ p (-x) at this
    show -(r * ‖x‖) ≤ g n ⟨x, hxn⟩
    linarith
  -- `M∞` 包含每个 `d n`，所以在 `X` 中稠密。
  have hdense : Dense (G.domain : Set X) :=
    hd.mono (range_subset_iff.2 fun n => (hgG (n + 1)).1 (hstep n (hgp n)).2.1)
  -- `g∞` 是 `M∞` 上的有界线性泛函，把它连续地延拓到 `X`。
  let G' : G.domain →L[ℝ] ℝ := G.toFun.mkContinuous r hGabs
  let e : G.domain →L[ℝ] X := G.domain.subtypeL
  have he_dense : DenseRange e := by
    rw [DenseRange, Submodule.coe_subtypeL, Submodule.coe_subtype, Subtype.range_coe]
    exact hdense
  have he_unif : IsUniformInducing e := isUniformEmbedding_subtype_val.isUniformInducing
  refine ⟨G'.extend e, fun x => ?_, ?_⟩
  · -- `F` 扩张 `g∞`，从而扩张 `f`。
    have hxG : (x : X) ∈ G.domain := (hgG 0).1 x.2
    have h1 : G'.extend e (e ⟨x, hxG⟩) = G' ⟨x, hxG⟩ :=
      ContinuousLinearMap.extend_eq G' he_dense he_unif _
    have h2 : G ⟨x, hxG⟩ = g 0 x := LinearPMap.sSup_apply hdir ⟨0, rfl⟩ x
    rw [show (x : X) = e ⟨x, hxG⟩ from rfl, h1]
    exact h2
  · -- `‖F‖ ≤ ‖g∞‖ ≤ r`。
    have := ContinuousLinearMap.opNorm_extend_le G' (N := 1) he_dense fun x => by simp [e]
    rw [NNReal.coe_one, one_mul] at this
    exact this.trans (LinearMap.mkContinuous_norm_le _ hr _)

end AC.Ch09
