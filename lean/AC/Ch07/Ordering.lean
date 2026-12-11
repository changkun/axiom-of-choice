import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order
import AC.Defs
import AC.Ch07.Principles
import AC.Ch07.PrimeIdeal

/-!
# 超滤子引理推出线序原理（定理 7.17 第二句）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。超滤子引理是显式假设。

正文由定理 7.11 和定理 7.17 第一句得到第二句；定理 7.11 在 Lean 中只有陈述，所以这里
用另一个证明，它只用超滤子引理，与定理 7.10 的证明思路是同一类论证：

* 由定理 7.13 正方向，`{0,1}^{X × X}` 是紧的。它的点 `h` 是 `X` 上的关系：`x ≺ y`
  当且仅当 `h (x, y) = 1`。
* 对 `X` 的有限子集 `s`，`C s` 是限制在 `s` 上为严格线序的关系。`s` 与某个自然数之间
  有双射，按数的大小排序就得到 `C s` 中的点，与定理 7.17 的证明中有限子集的模型相同。
* `C s` 是闭集，`C (s ∪ t) ⊆ C s ∩ C t`。所有 `C s` 的公共点在每三个点上都是严格线序，
  所以是 `X` 上的严格线序。
-/

namespace AC.Ch07

universe u

/-- 定理 7.17 第二句：在 ZF 中，超滤子引理推出线序原理。 -/
theorem ordering_of_ultrafilter : UltrafilterLemma.{u} → OrderingPrinciple.{u} := by
  intro hUF X
  classical
  -- 超滤子引理只用在这一步：由定理 7.13 正方向，`{0,1}^{X × X}` 是紧的。
  let two := ULift.{u} Bool
  have hcpt : CompactSpace (X × X → two) :=
    compactT2Tychonoff_of_ultrafilter hUF (X × X) (fun _ => two) (fun _ => compactSpace_two)
      (fun _ => inferInstance)
  -- `P h x y z`：关系 `h` 在 `x, y, z` 上满足严格线序的三条公理。
  let P : (X × X → two) → X → X → X → Prop := fun h x y z =>
    (h (x, x)).down = false ∧
      ((h (x, y)).down = true → (h (y, z)).down = true → (h (x, z)).down = true) ∧
      ((h (x, y)).down = true ∨ x = y ∨ (h (y, x)).down = true)
  -- `C s`：限制在 `s` 上是严格线序的关系。
  let C : Finset X → Set (X × X → two) := fun s => {h | ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, P h x y z}
  -- `C s` 只限制有限多个坐标，是闭集。
  have hCclosed : ∀ s, IsClosed (C s) := by
    intro s
    have hP : ∀ x y z, IsClosed {h : X × X → two | P h x y z} := by
      intro x y z
      let φ : (X × X → two) → two × two × two × two × two := fun h =>
        (h (x, x), h (x, y), h (y, z), h (x, z), h (y, x))
      have hφ : Continuous φ :=
        (continuous_apply _).prodMk ((continuous_apply _).prodMk ((continuous_apply _).prodMk
          ((continuous_apply _).prodMk (continuous_apply _))))
      exact (isClosed_discrete
        {t : two × two × two × two × two | t.1.down = false ∧
          (t.2.1.down = true → t.2.2.1.down = true → t.2.2.2.1.down = true) ∧
          (t.2.1.down = true ∨ x = y ∨ t.2.2.2.2.down = true)}).preimage hφ
    have hCeq : C s = ⋂ x ∈ s, ⋂ y ∈ s, ⋂ z ∈ s, {h | P h x y z} := by
      ext h
      simp [C]
    rw [hCeq]
    exact isClosed_biInter fun x _ => isClosed_biInter fun y _ => isClosed_biInter fun z _ =>
      hP x y z
  -- `C s` 非空：`s` 与 `Fin n` 之间有双射 `e`，令 `x ≺ y` 当且仅当 `e x < e y`。
  have hCne : ∀ s, (C s).Nonempty := by
    intro s
    let e := s.equivFin
    refine ⟨fun p => ⟨decide (∃ (hx : p.1 ∈ s) (hy : p.2 ∈ s), e ⟨p.1, hx⟩ < e ⟨p.2, hy⟩)⟩,
      fun x hx y hy z hz => ⟨?_, ?_, ?_⟩⟩
    · simp
    · simp only [decide_eq_true_eq]
      intro h₁ h₂
      obtain ⟨_, _, hxy⟩ := h₁
      obtain ⟨_, _, hyz⟩ := h₂
      exact ⟨hx, hz, lt_trans hxy hyz⟩
    · simp only [decide_eq_true_eq]
      rcases lt_trichotomy (e ⟨x, hx⟩) (e ⟨y, hy⟩) with h | h | h
      · exact Or.inl ⟨hx, hy, h⟩
      · exact Or.inr (Or.inl (congrArg Subtype.val (e.injective h)))
      · exact Or.inr (Or.inr ⟨hy, hx, h⟩)
  -- `C (s ∪ t) ⊆ C s ∩ C t`，所以任意有限多个 `C s` 的交非空。
  have hCmono : ∀ s t : Finset X, s ⊆ t → C t ⊆ C s := fun s t hst h hh x hx y hy z hz =>
    hh x (hst hx) y (hst hy) z (hst hz)
  have hfip : ∀ u : Finset (Finset X), (⋂ s ∈ u, C s).Nonempty := by
    intro u
    obtain ⟨h, hh⟩ := hCne (u.sup id)
    exact ⟨h, Set.mem_iInter₂.2 fun s hs => hCmono s _ (Finset.le_sup (f := id) hs) hh⟩
  -- 所有 `C s` 有公共点 `h`，它在每三个点上满足严格线序的公理。
  obtain ⟨h, hh⟩ := CompactSpace.iInter_nonempty hCclosed hfip
  have hP : ∀ x y z, P h x y z := fun x y z =>
    Set.mem_iInter.1 hh {x, y, z} x (by simp) y (by simp) z (by simp)
  -- `x ≤ y` 当且仅当 `h (x, y) = 1` 或 `x = y`，这是 `X` 上的线序。
  refine ⟨fun x y => (h (x, y)).down = true ∨ x = y, ?_⟩
  exact
    { refl := fun x => Or.inr rfl
      trans := by
        rintro x y z (hxy | rfl) (hyz | rfl)
        · exact Or.inl ((hP x y z).2.1 hxy hyz)
        · exact Or.inl hxy
        · exact Or.inl hyz
        · exact Or.inr rfl
      antisymm := by
        rintro x y (hxy | rfl) (hyx | hyx)
        · have hxx := (hP x y x).2.1 hxy hyx
          rw [(hP x y x).1] at hxx
          exact absurd hxx Bool.false_ne_true
        · exact hyx.symm
        · rfl
        · rfl
      total := by
        intro x y
        rcases (hP x y y).2.2 with h' | h' | h'
        · exact Or.inl (Or.inl h')
        · exact Or.inl (Or.inr h')
        · exact Or.inr (Or.inl h') }

end AC.Ch07
