import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# Scott 技巧给出的基数（定义 5.11 第 2 条，定理 5.17 第 1、2 条）

定义 5.11 的两种情形写在 Mathlib 的 `ZFSet` 中，它是 Mathlib 在 Lean 中造出的一个 ZFC 的模型。集合 `x`
的元素组成的类型是 `{y // y ∈ x}`；`x` 可以良序化，指这个类型上有一个良序；两个集合等势，指它们的
元素组成的类型之间有双射。`V_ α` 和 `rank` 是 Mathlib 的累积层级和秩（见 `AC.Ch05.Hierarchy`），
序数按 Mathlib 的 `Ordinal.toZFSet` 对应到 von Neumann 序数，序数性是 Mathlib 的 `ZFSet.IsOrdinal`，
由 Mathlib 的 `ZFSet.isOrdinal_iff_isWellOrder`，它就是定义 5.4。

定理 5.17 第 1、2 条的互推按正文的论证。Lean 内置选择公理，`ZFSet` 的每个集合都可以良序化，所以在
Lean 中 `scottCard` 总由第 1 种情形给出；两个蕴含的意义在于它们照正文的论证写出，用到了假设。

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean 没有
检查选择公理的使用。
-/

namespace AC.Ch05

universe u

open ZFSet

/-- 定义 5.11 用到：`ZFSet` 中的集合 `x` 可以良序化，即 `x` 的元素组成的类型上有一个良序。 -/
def ZFWellOrderable (x : ZFSet.{u}) : Prop :=
  ∃ r : {y // y ∈ x} → {y // y ∈ x} → Prop, IsWellOrder _ r

/-- 定义 5.11 用到：`ZFSet` 中的集合 `x` 与 `y` 等势，即两者的元素组成的类型之间有双射。 -/
def ZFEquiv (x y : ZFSet.{u}) : Prop :=
  Nonempty ({z // z ∈ x} ≃ {z // z ∈ y})

/-- 定义 5.11：`x` 可以良序化时，`|x|` 是与 `x` 等势的最小序数（对应到 von Neumann 序数）；否则设 `ρ` 是与 `x` 等势的集合的秩中最小的一个，`|x| = {y ∈ V_{ρ+1} : y ≈ x}`（Scott 技巧）。 -/
noncomputable def scottCard (x : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if ZFWellOrderable x then
      (sInf {o : Ordinal.{u} | ZFEquiv x o.toZFSet}).toZFSet
    else
      ZFSet.sep (fun y => ZFEquiv y x)
        (V_ (Order.succ (sInf {α : Ordinal.{u} | ∃ y : ZFSet.{u}, rank y = α ∧ ZFEquiv y x})))

/-- 定理 5.17 第 1 条推出第 2 条：如果 `ZFSet` 的每个集合都可以良序化，那么每个集合的基数都是序数。 -/
theorem scottCard_isOrdinal_of_wellOrderable :
    (∀ x : ZFSet.{u}, ZFWellOrderable x) → ∀ x : ZFSet.{u}, (scottCard x).IsOrdinal := by
  -- 由第 1 条，基数按定义 5.11 第 1 条给出，是序数。
  intro h x
  simp only [scottCard, h x, ↓reduceIte]
  exact isOrdinal_toZFSet _

/-- 定理 5.17 第 2 条推出第 1 条：如果 `ZFSet` 的每个集合的基数都是序数，那么每个集合都可以良序化。 -/
theorem wellOrderable_of_scottCard_isOrdinal :
    (∀ x : ZFSet.{u}, (scottCard x).IsOrdinal) → ∀ x : ZFSet.{u}, ZFWellOrderable x := by
  intro h x
  by_contra hx
  -- `|x|` 按第 2 条给出。它非空：与 `x` 等势、秩最小的集合 `y` 属于它。
  have hne : {α : Ordinal.{u} | ∃ y : ZFSet.{u}, rank y = α ∧ ZFEquiv y x}.Nonempty :=
    ⟨rank x, x, rfl, ⟨Equiv.refl _⟩⟩
  obtain ⟨y, hy, ⟨e⟩⟩ := csInf_mem hne
  have hyV : y ∈ V_ (Order.succ (sInf {α : Ordinal.{u} | ∃ y : ZFSet.{u}, rank y = α ∧
      ZFEquiv y x})) := by
    rw [mem_vonNeumann, hy]
    exact Order.lt_succ _
  have hmem : y ∈ scottCard x := by
    simp only [scottCard, hx, ↓reduceIte]
    exact mem_sep.2 ⟨hyV, ⟨e⟩⟩
  -- `|x|` 是序数，它的元素 `y` 由属于关系良序化，沿双射把良序搬到 `x` 上，与假设矛盾。
  have hy' : y.IsOrdinal := (h x).mem hmem
  have := hy'.isWellOrder
  exact hx ⟨_, (RelIso.preimage e.symm (Subrel (· ∈ ·) (· ∈ y))).toRelEmbedding.isWellOrder⟩

end AC.Ch05
