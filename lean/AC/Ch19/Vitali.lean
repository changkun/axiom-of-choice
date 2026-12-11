import AC.Ch10.Vitali
import AC.Ch14.Hats
import AC.Ch38.WellOrder

/-!
# 有理差等价类的截面（命题 19.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* `x ∼ y` 当且仅当 `x - y ∈ ℚ` 是 `RatDiff x y`；`x` 的等价类就是第 10 章的 `ratClass x`
  （`ratDiff_iff_mem_ratClass`）。`ℝ/∼` 的截面是第 14 章的 `IsTransversal RatDiff T`：`T` 与每个等价类
  恰有一个公共元素。Vitali 集是第 10 章的 `IsVitali`。
* 两个方向都照正文，并且写出所给的对象：Vitali 集本身就是截面（`isTransversal_of_isVitali`）；截面 `T` 给出
  Vitali 集 `{t - ⌊t⌋ : t ∈ T}`，即 `Int.fract '' T`（`isVitali_fract_of_isTransversal`），`t - ⌊t⌋` 与 `t`
  属于同一个等价类是第 38 章的 `AC.Ch38.fract_mem_ratClass`。在 Lean 中截面和 Vitali 集都存在，
  所以只陈述"有截面当且仅当有 Vitali 集"说明不了什么，这两个声明说明一个怎样由另一个得到。
-/

namespace AC.Ch19

open Set AC.Ch10

/-- 命题 19.2：有理差关系，`x ∼ y` 当且仅当 `x - y ∈ ℚ`。 -/
def RatDiff (x y : ℝ) : Prop := ∃ q : ℚ, x - y = q

/-- 命题 19.2：`x ∼ y` 当且仅当 `y` 属于 `x` 的等价类 `x + ℚ`（第 10 章的 `ratClass x`）。 -/
theorem ratDiff_iff_mem_ratClass {x y : ℝ} : RatDiff x y ↔ y ∈ ratClass x := by
  rw [mem_ratClass]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨-q, by push_cast; linarith⟩
  · rintro ⟨q, hq⟩
    exact ⟨-q, by push_cast; linarith⟩

/-- 命题 19.2：Vitali 集 `V` 与每个等价类恰有一个公共元素（定义 10.2），它就是 `ℝ/∼` 的截面。 -/
theorem isTransversal_of_isVitali {V : Set ℝ} (hV : IsVitali V) : Ch14.IsTransversal RatDiff V := by
  intro x
  obtain ⟨v, hv, huniq⟩ := hV.2 x
  exact ⟨v, ⟨hv.1, ratDiff_iff_mem_ratClass.2 hv.2⟩,
    fun w hw => huniq w ⟨hw.1, ratDiff_iff_mem_ratClass.1 hw.2⟩⟩

/-- 命题 19.2 反方向：设 `T` 是 `ℝ/∼` 的截面。则 `V = {t - ⌊t⌋ : t ∈ T}` 是 Vitali 集。`t - ⌊t⌋ ∈ [0, 1)`，
与 `t` 属于同一个等价类；`T` 中不同的元素属于不同的等价类。 -/
theorem isVitali_fract_of_isTransversal {T : Set ℝ} (hT : Ch14.IsTransversal RatDiff T) :
    IsVitali (Int.fract '' T) := by
  refine ⟨?_, fun x => ?_⟩
  · rintro _ ⟨t, -, rfl⟩
    exact ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  obtain ⟨t, ⟨htT, htx⟩, huniq⟩ := hT x
  have ht : t ∈ ratClass x := ratDiff_iff_mem_ratClass.1 htx
  have hfx : Int.fract t ∈ ratClass x := by
    rw [← ratClass_eq_of_mem ht]
    exact Ch38.fract_mem_ratClass t
  refine ⟨Int.fract t, ⟨⟨t, htT, rfl⟩, hfx⟩, ?_⟩
  rintro _ ⟨⟨s, hsT, rfl⟩, hsx⟩
  -- `s - ⌊s⌋ ∈ x + ℚ` 推出 `s ∈ x + ℚ`，所以 `s = t`。
  have hs : s ∈ ratClass x := by
    rw [← ratClass_eq_of_mem hsx, ratClass_eq_of_mem (Ch38.fract_mem_ratClass s)]
    exact self_mem_ratClass s
  rw [huniq s ⟨hsT, ratDiff_iff_mem_ratClass.2 hs⟩]

/-- 命题 19.2：`ℝ/∼` 有截面，当且仅当存在 Vitali 集。 -/
theorem exists_transversal_iff_exists_vitali :
    (∃ T : Set ℝ, Ch14.IsTransversal RatDiff T) ↔ ∃ V : Set ℝ, IsVitali V :=
  ⟨fun ⟨_, hT⟩ => ⟨_, isVitali_fract_of_isTransversal hT⟩,
    fun ⟨V, hV⟩ => ⟨V, isTransversal_of_isVitali hV⟩⟩

end AC.Ch19
