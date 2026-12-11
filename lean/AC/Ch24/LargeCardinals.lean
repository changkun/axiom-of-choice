import AC.Ch14.Games
import AC.Ch23.Universe

/-!
# 大基数推出 L(ℝ) 中的决定性（定理 24.9）

本文件中定理 24.9 只写陈述，关于它所用的编码 `seqCode` 的引理有证明。本文件建立在 Mathlib 和
Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean 没有检查选择公理的使用。

与第 23 章的陈述一样，定理 24.9 在 Mathlib 的 `ZFSet` 中写出，说的是 Lean 中造出的这一个集合论
模型，不是 ZFC 中的可证性。Woodin 基数、可测基数和内模型是第 23 章的 `AC.Ch23.IsWoodin`、
`AC.Ch23.IsMeasurable` 和 `AC.Ch23.IsInnerModel`。

* 自然数 `n` 写成 von Neumann 序数 `natCode n`；`x ∈ ℕ^ℕ` 照 24.6 节写成有序对 `(n, x(n))` 组成的集合
  `seqCode x`，有序对是 Mathlib 的 Kuratowski 有序对 `ZFSet.pair`；`A ⊆ ℕ^ℕ` 写成它的元素的这种
  集合组成的集合 `setCode A`。`seqCode_bijective_funs` 证明 `seqCode` 是从 `ℕ → ℕ` 到 `ZFSet` 中从 `ω` 到
  `ω` 的函数组成的集合 `ZFSet.funs ZFSet.omega ZFSet.omega` 的一一对应。
* `InLR z` 说 `z` 属于每个包含 `ℕ^ℕ` 的全体元素的内模型。正文说 `L(ℝ)` 是包含全体实数的最小的
  传递内模型，按这个刻画，`InLR` 就是属于 `L(ℝ)`；这里没有在 Lean 中证明这个刻画。
-/

namespace AC.Ch24

/-- 定理 24.9 所用：自然数 `n` 作为集合，即 von Neumann 序数 `n`。 -/
noncomputable def natCode (n : ℕ) : ZFSet.{0} := (n : Ordinal.{0}).toZFSet

/-- 定理 24.9 所用（24.6 节）：`x ∈ ℕ^ℕ` 作为集合，即有序对 `(n, x(n))` 组成的集合。 -/
noncomputable def seqCode (x : ℕ → ℕ) : ZFSet.{0} :=
  ZFSet.range fun n : ℕ => ZFSet.pair (natCode n) (natCode (x n))

/-- 定理 24.9 所用：`A ⊆ ℕ^ℕ` 作为集合，即它的元素作为集合组成的集合。 -/
noncomputable def setCode (A : Set (ℕ → ℕ)) : ZFSet.{0} :=
  ZFSet.range fun x : A => seqCode x.1

/-- 定理 24.9 所用：不同的自然数作为集合不同。 -/
theorem natCode_injective : Function.Injective natCode := by
  intro m n h
  have := Ordinal.toZFSet_injective h
  exact_mod_cast this

/-- 定理 24.9 所用：`natCode n` 就是 Mathlib 构造 `ω` 时用的第 `n` 个自然数 `PSet.ofNat n`：两者都从空集出发，
每一步把 `k` 换成 `k ∪ {k}`。 -/
theorem natCode_eq_mk (n : ℕ) : natCode n = ZFSet.mk (PSet.ofNat n) := by
  induction n with
  | zero => simp [natCode, Ordinal.toZFSet_zero]; rfl
  | succ n ih =>
    rw [natCode, Nat.cast_succ, Ordinal.toZFSet_add_one, ← natCode, ih]
    rfl

/-- 定理 24.9 所用：`ω` 的元素恰好是各个 `natCode n`。 -/
theorem mem_omega_iff_natCode {z : ZFSet.{0}} : z ∈ ZFSet.omega ↔ ∃ n, z = natCode n := by
  constructor
  · induction z using Quotient.inductionOn with
    | h x =>
      intro hx
      rw [ZFSet.mk_eq, ZFSet.omega, ZFSet.mk_mem_iff, PSet.mem_def] at hx
      obtain ⟨⟨n⟩, h⟩ := hx
      exact ⟨n, by rw [natCode_eq_mk, ZFSet.mk_eq]; exact ZFSet.sound h⟩
  · rintro ⟨n, rfl⟩
    rw [natCode_eq_mk]
    exact ZFSet.mk_mem_iff.2 (PSet.mem_def.2 ⟨⟨n⟩, PSet.Equiv.refl _⟩)

/-- 定理 24.9 所用：`seqCode` 是单射。`(n, x(n))` 属于 `seqCode y` 时，由有序对的性质它是某个 `(m, y(m))`，
`m = n`，`x(n) = y(n)`。 -/
theorem seqCode_injective : Function.Injective seqCode := by
  intro x y h
  funext n
  have hx : ZFSet.pair (natCode n) (natCode (x n)) ∈ seqCode y := by
    rw [← h]; exact ZFSet.mem_range.2 ⟨n, rfl⟩
  obtain ⟨m, hm⟩ := ZFSet.mem_range.1 hx
  obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 hm
  obtain rfl := natCode_injective h1
  exact (natCode_injective h2).symm

/-- 定理 24.9 所用：`seqCode x` 是从 `ω` 到 `ω` 的函数：它包含于 `ω × ω`，每个 `natCode n` 恰有一个值
`natCode (x n)`。 -/
theorem seqCode_mem_funs (x : ℕ → ℕ) : seqCode x ∈ ZFSet.funs ZFSet.omega ZFSet.omega := by
  rw [ZFSet.mem_funs]
  refine ⟨fun p hp => ?_, fun z hz => ?_⟩
  · obtain ⟨n, rfl⟩ := ZFSet.mem_range.1 hp
    exact ZFSet.pair_mem_prod.2 ⟨mem_omega_iff_natCode.2 ⟨n, rfl⟩, mem_omega_iff_natCode.2 ⟨x n, rfl⟩⟩
  · obtain ⟨n, rfl⟩ := mem_omega_iff_natCode.1 hz
    refine ⟨natCode (x n), ZFSet.mem_range.2 ⟨n, rfl⟩, fun w hw => ?_⟩
    obtain ⟨m, hm⟩ := ZFSet.mem_range.1 hw
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 hm
    obtain rfl := natCode_injective h1
    exact h2.symm

/-- 定理 24.9 所用：`ZFSet` 中每个从 `ω` 到 `ω` 的函数 `f` 都是某个 `seqCode x`：`x(n)` 取 `f` 在 `natCode n`
处的值所对应的自然数。 -/
theorem exists_seqCode_eq {f : ZFSet.{0}} (hf : f ∈ ZFSet.funs ZFSet.omega ZFSet.omega) :
    ∃ x, seqCode x = f := by
  rw [ZFSet.mem_funs] at hf
  obtain ⟨hsub, hfun⟩ := hf
  choose w hw hwu using fun n => hfun (natCode n) (mem_omega_iff_natCode.2 ⟨n, rfl⟩)
  -- `f` 在 `natCode n` 处的值 `w n` 属于 `ω`，所以是某个 `natCode (k n)`。
  have hwo : ∀ n, ∃ k, w n = natCode k := fun n => by
    obtain ⟨a, ha, b, hb, hab⟩ := ZFSet.mem_prod.1 (hsub (hw n))
    obtain ⟨_, rfl⟩ := ZFSet.pair_inj.1 hab
    exact mem_omega_iff_natCode.1 hb
  choose k hk using hwo
  refine ⟨k, ZFSet.ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · obtain ⟨n, rfl⟩ := ZFSet.mem_range.1 hp
    rw [← hk]; exact hw n
  · obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.1 (hsub hp)
    obtain ⟨n, rfl⟩ := mem_omega_iff_natCode.1 ha
    have := hwu n b hp
    exact ZFSet.mem_range.2 ⟨n, by rw [← hk, this]⟩

/-- 定理 24.9 所用：`seqCode` 把 `ℕ → ℕ` 一一对应到 `ZFSet` 中从 `ω` 到 `ω` 的函数组成的集合
`ZFSet.funs ZFSet.omega ZFSet.omega`：它是单射，值都在这个集合中，这个集合的每个元素都是某个 `seqCode x`。 -/
theorem seqCode_bijective_funs :
    Function.Injective seqCode ∧ (∀ x, seqCode x ∈ ZFSet.funs ZFSet.omega ZFSet.omega) ∧
      ∀ f ∈ ZFSet.funs ZFSet.omega ZFSet.omega, ∃ x, seqCode x = f :=
  ⟨seqCode_injective, seqCode_mem_funs, fun _ hf => exists_seqCode_eq hf⟩

/-- 定理 24.9 所用（24.6 节）：`z` 属于 `L(ℝ)`，写成 `z` 属于每个包含 `ℕ^ℕ` 的全体元素的内模型
（定义 15.7，第 23 章的 `AC.Ch23.IsInnerModel`）。 -/
def InLR (z : ZFSet.{0}) : Prop :=
  ∀ M : Set ZFSet.{0}, AC.Ch23.IsInnerModel M → (∀ x : ℕ → ℕ, seqCode x ∈ M) → z ∈ M

/-- 定理 24.9 的假设：有 `ω` 个 Woodin 基数 `δ 0 < δ 1 < ⋯`（定义 23.5），并且有一个可测基数 `κ`
（定义 23.2）大于它们全体。 -/
def OmegaWoodinsBelowMeasurable : Prop :=
  ∃ δ : ℕ → Cardinal.{0}, StrictMono δ ∧ (∀ n, AC.Ch23.IsWoodin (δ n)) ∧
    ∃ κ : Cardinal.{0}, AC.Ch23.IsMeasurable κ ∧ ∀ n, δ n < κ

/-- 定理 24.9（Martin、Steel、Woodin）的陈述：设存在 `ω` 个 Woodin 基数，并且有一个可测基数大于
它们全体。则 `ℕ^ℕ` 的每个属于 `L(ℝ)` 的子集都是决定的。 -/
def LargeCardinalsDeterminacyLR : Prop :=
  OmegaWoodinsBelowMeasurable → ∀ A : Set (ℕ → ℕ), InLR (setCode A) → AC.Ch14.IsDetermined A

end AC.Ch24
