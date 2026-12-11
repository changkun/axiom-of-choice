import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.DenseEmbedding
import AC.Ch09.Compact

/-!
# Stone–Čech 紧化的存在（定理 9.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

超滤子引理是显式假设。证明按正文：`C` 是从 `X` 到 `[0, 1]` 的全体连续映射 `C(X, I)`，
`Q = ∏_{f ∈ C} [0, 1]` 是函数类型 `C(X, I) → I`，它的紧性来自定理 9.1
（`compactSpace_pi_of_ultrafilterLemma`），各个因子 `[0, 1]` 的紧性来自定理 0.6.4
（`compactSpace_Icc`），不引用 Mathlib 的 Tychonoff 定理，也不用 Mathlib
现成的 Stone–Čech 紧化 `StoneCech`。`βX` 是 `e[X]` 在 `Q` 中的闭包，写成子类型。
`[0, 1]` 是 Mathlib 的 `unitInterval`，即实数的子集 `Set.Icc 0 1` 带子空间拓扑。
唯一性引用 Mathlib 的 `DenseRange.equalizer`：取值在 Hausdorff 空间中的两个连续映射
在稠密子集上相同，则处处相同，这就是正文的论证。
-/

namespace AC.Ch09

universe u

open Set Topology

/-- 定理 9.2：设超滤子引理成立，`X` 是拓扑空间。则存在紧 Hausdorff 空间 `βX` 和连续映射
`e : X → βX`，`e[X]` 在 `βX` 中稠密，并且对每个连续映射 `f : X → [0, 1]`，恰有一个连续映射
`F : βX → [0, 1]` 满足 `F ∘ e = f`。 -/
theorem stoneCech_of_ultrafilterLemma (hUL : UltrafilterLemma.{u}) (X : Type u)
    [TopologicalSpace X] :
    ∃ (βX : Type u) (_ : TopologicalSpace βX), CompactSpace βX ∧ T2Space βX ∧
      ∃ e : X → βX, Continuous e ∧ DenseRange e ∧
        ∀ f : X → unitInterval, Continuous f →
          ∃! F : βX → unitInterval, Continuous F ∧ F ∘ e = f := by
  -- `Q = ∏_{f ∈ C} [0, 1]`。由定理 9.1，`Q` 是紧的；它是 Hausdorff 空间。
  let Q := C(X, unitInterval) → unitInterval
  have hQ : CompactSpace Q :=
    compactSpace_pi_of_ultrafilterLemma hUL C(X, unitInterval) (fun _ => unitInterval)
      (fun _ => compactSpace_Icc 0 1) (fun _ => inferInstance)
  -- `e x` 在坐标 `f` 处取值 `f x`，`e` 连续。
  let e : X → Q := fun x f => f x
  have he : Continuous e := continuous_pi fun f => f.continuous
  -- `βX` 是 `e[X]` 的闭包，它是紧空间的闭子集，所以是紧的。
  let βX := closure (range e)
  have hK : IsCompact βX := hQ.isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)
  let e' : X → βX := fun x => ⟨e x, subset_closure (mem_range_self x)⟩
  -- `e[X]` 在 `βX` 中稠密。
  have hdense : DenseRange e' := by
    rw [DenseRange, dense_iff_closure_eq, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      ← range_comp]
    exact preimage_eq_univ_iff.2 fun q hq => by
      obtain ⟨q, rfl⟩ := hq
      exact q.2
  refine ⟨βX, inferInstance, isCompact_iff_compactSpace.1 hK, inferInstance, e',
    he.subtype_mk _, hdense, fun f hf => ?_⟩
  -- 存在：`F` 是投影 `π_f` 在 `βX` 上的限制。
  refine ⟨fun q => q.1 ⟨f, hf⟩, ⟨(continuous_apply _).comp continuous_subtype_val, rfl⟩, ?_⟩
  -- 唯一：两个连续延拓在稠密的 `e[X]` 上相同，取值在 Hausdorff 空间中，所以处处相同。
  rintro G ⟨hG, hGe⟩
  exact hdense.equalizer hG ((continuous_apply _).comp continuous_subtype_val) hGe

end AC.Ch09
