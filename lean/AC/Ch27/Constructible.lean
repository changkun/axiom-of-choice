import AC.Ch16.InnerModel
import AC.Ch24.LargeCardinals
import AC.Ch27.Conservativity
import AC.Sec05
import Foundation.SecondOrder.Tarski.Basic
import Foundation.FirstOrder.Arithmetic.Basic.Model
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Data.ZMod.Basic

/-!
# 可构造宇宙在 Lean 的模型中（定理 27.2、27.4、27.6 第 1 条、27.7 第 3 条，定理 16.8 第 2 条）

第 16 章在 Mathlib 的 `ZFSet` 中定义了可构造宇宙 `𝐋`（`AC.Ch16.Constructible`）和可构造性公理 `𝐕 = 𝐋`
（`AC.Ch16.VEqL`，关于 `ZFSet` 的命题）。本文件用它们写出本章几个定理在 Lean 中造出的这一个集合论模型
`ZFSet` 中的读法，与第 16 章一样，这不是 ZF 或 ZFC 中的可证性。

* 定理 27.2：`ConstructibleArithAbsolute`，模型 `M` 取 `ZFSet` 的特殊情形，`𝐋^M` 是 `Constructible`。
  与定理 27.3 的陈述 `ConservativeArithmetic` 一样对任意有界公式 `ψ` 陈述 `arithSentence ψ`。
* 定理 27.4：`ShoenfieldAbsoluteness`。解析层级的公式是 Foundation 的二阶算术公式（`FFL.SecondOrder`），
  `Σ¹₂` 公式是 `IsSigma12`（定义 27.2）。`φ` 在 `ZFSet` 中的真值读作数量词取遍 `ℕ`、集合量词取遍
  `ℕ` 的全部子集的真值；`φ^𝐋` 的集合量词取遍可构造的自然数集合，自然数集合 `X` 在 `ZFSet.{0}` 中是
  `natSetCode X`。`natSetCode_bijective` 证明 `natSetCode` 把 `Set ℕ` 一一对应到 `ZFSet.{0}` 中 `ω` 的子集。
* 定理 16.8 第 2 条：`LtLSigma12OfVEqL`，前提是 `AC.Ch16.VEqL`。它要用第 24 章的 `seqCode` 和本章的
  `IsSigma12`，所以写在这里。函数 `f : ℕ → ℕ` 在公式中是它的图像在例 0.5.2 的
  配对函数 `J` 下的自然数集合 `graphSet f`。
* 定理 27.6 第 1 条：`WhiteheadFreeOfVEqL`，前提是 `AC.Ch16.VEqL`；Whitehead 群是 `IsWhitehead`
  （定义 27.4），例 27.7 的两个例子是 `isWhitehead_int` 和 `not_isWhitehead_zmod_two`。
* 定理 27.7 第 3 条关于 CH 的一句：`consistent_ch_of_relativeConsistencyGCH`，以推论 27.2 的陈述
  `AC.Ch16.RelativeConsistencyGCH` 为假设，由第 16 章的 `AC.Ch16.zf_proves_gch_imp_ch` 得到。

前提说的是 `ZFSet`，结论说的是 Lean 的类型（`ℕ` 的子集，`Type u` 中的群），与第 25、26 章相同。自然数集合
的对应由 `natSetCode_bijective` 证明；把公式在 `ZFSet` 中的真值读作 Lean 中的真值，以及 `ZFSet.{u}` 中的群
恰好对应 `Type u` 中的群，Lean 中没有证明。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Cardinal

namespace AC.Ch27

universe u

/-! ### 定理 27.2 -/

/-- 定理 27.2 在 `ZFSet` 中的特殊情形：模型 `M` 取 Lean 的模型 `ZFSet`，`𝐋^M` 是第 16 章的 `Constructible`。
对每个有界公式 `ψ`，句子 `arithSentence ψ` 在 `ZFSet` 中成立当且仅当它在 `(𝐋, ∈)` 中成立。
只有陈述，没有证明。 -/
def ConstructibleArithAbsolute : Prop :=
  ∀ ψ : SetTheorySemisentence 3, ℬ[∈, ℒₛₑₜ].Closure ψ →
    (ZFSet.{u}↓[ℒₛₑₜ] ⊧ arithSentence ψ ↔ AC.Ch16.Constructible.{u}↓[ℒₛₑₜ] ⊧ arithSentence ψ)

/-! ### 定义 27.2 和定理 27.4 -/

/-- 定理 27.4 所用：自然数集合 `X ⊆ ℕ` 在 `ZFSet.{0}` 中写成 von Neumann 自然数 `natCode n`（`n ∈ X`）组成的
集合，它是 `ω` 的子集。 -/
noncomputable def natSetCode (X : Set ℕ) : ZFSet.{0} :=
  ZFSet.range fun n : X => AC.Ch24.natCode n

/-- 定理 27.4 所用：`natSetCode X` 的元素恰是 `n ∈ X` 的 `natCode n`。 -/
theorem mem_natSetCode {X : Set ℕ} {z : ZFSet.{0}} :
    z ∈ natSetCode X ↔ ∃ n ∈ X, z = AC.Ch24.natCode n := by
  simp only [natSetCode, ZFSet.mem_range, Subtype.exists]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, hn, rfl⟩

/-- 定理 27.4 所用：`natCode n ∈ natSetCode X` 当且仅当 `n ∈ X`。 -/
theorem natCode_mem_natSetCode {X : Set ℕ} {n : ℕ} :
    AC.Ch24.natCode n ∈ natSetCode X ↔ n ∈ X := by
  rw [mem_natSetCode]
  constructor
  · rintro ⟨m, hm, h⟩
    rwa [AC.Ch24.natCode_injective h]
  · exact fun h => ⟨n, h, rfl⟩

/-- 定理 27.4 所用的编码：`natSetCode` 是从 `Set ℕ` 到 `ZFSet.{0}` 中 `ω` 的子集的双射：它是单射，
值都是 `ω` 的子集，`ω` 的每个子集都是某个 `natSetCode X`。 -/
theorem natSetCode_bijective :
    Function.Injective natSetCode ∧ (∀ X, natSetCode X ⊆ ZFSet.omega) ∧
      ∀ z : ZFSet.{0}, z ⊆ ZFSet.omega → ∃ X, natSetCode X = z := by
  refine ⟨fun X Y h => Set.ext fun n => ?_, fun X z hz => ?_, fun z hz => ?_⟩
  · rw [← natCode_mem_natSetCode, h, natCode_mem_natSetCode]
  · obtain ⟨n, -, rfl⟩ := mem_natSetCode.1 hz
    exact AC.Ch24.mem_omega_iff_natCode.2 ⟨n, rfl⟩
  · refine ⟨{n | AC.Ch24.natCode n ∈ z}, ZFSet.ext fun w => ?_⟩
    rw [mem_natSetCode]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact hn
    · intro hw
      obtain ⟨n, rfl⟩ := AC.Ch24.mem_omega_iff_natCode.1 (hz hw)
      exact ⟨n, hw, rfl⟩

/-- 定义 27.2：`Π¹₁` 公式，即若干个全称集合量词之后接一个算术公式（不含集合量词的公式）；
没有集合量词时它就是算术公式。 -/
inductive IsPi11 : {N n : ℕ} → SecondOrder.Semiformula ℒₒᵣ Empty Empty N n → Prop
  | arith {N n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Empty Empty N n} :
      φ.IsSecondOrderQuantifierFree → IsPi11 φ
  | all {N n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Empty Empty (N + 1) n} :
      IsPi11 φ → IsPi11 (∀² φ)

/-- 定义 27.2：`Σ¹₂` 公式，即若干个存在集合量词之后接一个 `Π¹₁` 公式。`Π¹₂` 公式是否定为 `Σ¹₂` 公式的
公式（Foundation 的否定 `∼` 把否定推到原子公式上，交换 `∀²` 和 `∃²`）。 -/
inductive IsSigma12 : {N n : ℕ} → SecondOrder.Semiformula ℒₒᵣ Empty Empty N n → Prop
  | pi {N n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Empty Empty N n} : IsPi11 φ → IsSigma12 φ
  | exs {N n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Empty Empty (N + 1) n} :
      IsSigma12 φ → IsSigma12 (∃² φ)

/-- 定理 27.4（Shoenfield 绝对性定理）在 `ZFSet` 中的读法：设 `φ(X₁, …, Xₖ)` 是 `Σ¹₂` 或 `Π¹₂` 公式，
`X₁, …, Xₖ ⊆ ℕ` 可构造。则 `φ(X₁, …, Xₖ)` 成立（集合量词取遍 `ℕ` 的全部子集）当且仅当 `φ^𝐋(X₁, …, Xₖ)`
成立（集合量词取遍可构造的自然数集合）；数量词都取遍 `ℕ`。`k = 0` 是关于句子的"特别地"一句。
只有陈述，没有证明。 -/
def ShoenfieldAbsoluteness : Prop :=
  ∀ (k : ℕ) (φ : SecondOrder.Semiformula ℒₒᵣ Empty Empty k 0), (IsSigma12 φ ∨ IsSigma12 (∼φ)) →
    ∀ X : Fin k → Set ℕ, (∀ i, natSetCode (X i) ∈ AC.Ch16.Constructible.{0}) →
      (SecondOrder.Semiformula.Eval Set.univ Empty.elim Empty.elim X ![] φ ↔
        SecondOrder.Semiformula.Eval {Y : Set ℕ | natSetCode Y ∈ AC.Ch16.Constructible.{0}}
          Empty.elim Empty.elim X ![] φ)

/-- 定理 16.8 第 2 条所用：函数 `f : ℕ → ℕ` 的图像在例 0.5.2 的配对函数 `J` 下对应的自然数集合
`{J(n, f(n)) : n ∈ ℕ}`（27.2 节：函数用它的图像在编码下对应的自然数集合代表）。 -/
def graphSet (f : ℕ → ℕ) : Set ℕ := {m | ∃ n, m = AC.Sec05.J n (f n)}

/-- 定理 16.8 第 2 条在 `ZFSet` 中的读法：设每个集合都可构造（`AC.Ch16.VEqL`）。则 `ℕ^ℕ` 上的关系
`x <_𝐋 y`（第 16 章的 `ltL`，实数 `x` 在 `ZFSet` 中是第 24 章的 `seqCode x`）可以用一个不带参数的 `Σ¹₂`
公式定义，它的补集也可以：有两个只以两个集合变元为参数的 `Σ¹₂` 公式 `φ`、`ψ`，对每对 `f`、`g`，
`f <_𝐋 g` 当且仅当 `φ` 对 `f`、`g` 的图像成立，`f <_𝐋 g` 不成立当且仅当 `ψ` 对它们成立。只有陈述，没有证明。 -/
def LtLSigma12OfVEqL : Prop :=
  AC.Ch16.VEqL.{0} → ∃ φ ψ : SecondOrder.Semiformula ℒₒᵣ Empty Empty 2 0,
    IsSigma12 φ ∧ IsSigma12 ψ ∧ ∀ f g : ℕ → ℕ,
      (AC.Ch16.ltL (AC.Ch24.seqCode f) (AC.Ch24.seqCode g) ↔
        SecondOrder.Semiformula.Eval Set.univ Empty.elim Empty.elim ![graphSet f, graphSet g] ![] φ) ∧
      (¬ AC.Ch16.ltL (AC.Ch24.seqCode f) (AC.Ch24.seqCode g) ↔
        SecondOrder.Semiformula.Eval Set.univ Empty.elim Empty.elim ![graphSet f, graphSet g] ![] ψ)

/-! ### 定义 27.4 和定理 27.6 第 1 条 -/

/-- 定义 27.4：阿贝尔群 `A` 是 Whitehead 群：对每个阿贝尔群 `G` 和每个满同态 `π : G → A`，只要 `π` 的核
与 `ℤ` 同构，就有同态 `s : A → G` 使 `π ∘ s = id`。`G` 取在 `A` 所在的 `Type u` 中。 -/
def IsWhitehead (A : Type u) [AddCommGroup A] : Prop :=
  ∀ (G : Type u) [AddCommGroup G] (π : G →+ A), Function.Surjective π →
    Nonempty (π.ker ≃+ ℤ) → ∃ s : A →+ G, π.comp s = AddMonoidHom.id A

/-- 例 27.7：`ℤ` 是 Whitehead 群：取 `g` 使 `π(g) = 1`，令 `s(n) = n g`。 -/
theorem isWhitehead_int : IsWhitehead ℤ := by
  intro G _ π hπ _
  obtain ⟨g, hg⟩ := hπ 1
  refine ⟨zmultiplesHom G g, ?_⟩
  ext
  simp [hg]

/-- 例 27.7：`ℤ/2` 不是 Whitehead 群：模 2 约化 `ℤ → ℤ/2` 是满同态，它的核 `2ℤ` 与 `ℤ` 同构；如果 `s` 是右逆，
那么 `2 s(1) = s(1 + 1) = s(0) = 0`，所以 `s(1) = 0`，与 `π(s(1)) = 1` 矛盾。 -/
theorem not_isWhitehead_zmod_two : ¬ IsWhitehead (ZMod 2) := by
  intro h
  let π : ℤ →+ ZMod 2 := Int.castAddHom (ZMod 2)
  have hmem : ∀ n : ℤ, n ∈ π.ker ↔ (2 : ℤ) ∣ n := fun n => by
    rw [AddMonoidHom.mem_ker]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd n 2
  let f : ℤ →+ π.ker := zmultiplesHom π.ker ⟨2, (hmem 2).2 dvd_rfl⟩
  have hf : ∀ m : ℤ, (f m : ℤ) = m * 2 := fun m => by simp [f]
  have hbij : Function.Bijective f := by
    refine ⟨fun m m' hm => ?_, fun y => ?_⟩
    · have := congrArg Subtype.val hm
      rw [hf, hf] at this
      omega
    · obtain ⟨c, hc⟩ := (hmem y).1 y.2
      exact ⟨c, Subtype.ext (by rw [hf, hc]; ring)⟩
  obtain ⟨s, hs⟩ := h ℤ π ZMod.intCast_surjective ⟨(AddEquiv.ofBijective f hbij).symm⟩
  have h1 : π (s 1) = 1 := DFunLike.congr_fun hs 1
  have h2 : s 1 + s 1 = 0 := by
    rw [← map_add]
    have : (1 : ZMod 2) + 1 = 0 := by decide
    rw [this, map_zero]
  have h3 : s 1 = 0 := by omega
  rw [h3, map_zero] at h1
  exact zero_ne_one h1

/-- 定理 27.6 第 1 条在 `ZFSet` 中的读法：设每个集合都可构造（`AC.Ch16.VEqL`）。则每个基数为 `ℵ₁` 的
Whitehead 群都是自由阿贝尔群（Mathlib 的 `Module.Free ℤ A`：`A` 作为 `ℤ` 模有基）。只有陈述，没有证明。 -/
def WhiteheadFreeOfVEqL : Prop :=
  AC.Ch16.VEqL.{u} → ∀ (A : Type u) [AddCommGroup A], #A = ℵ₁ → IsWhitehead A → Module.Free ℤ A

/-! ### 定理 27.7 第 3 条关于 CH 的一句 -/

/-- 定理 27.7 第 3 条关于 CH 的一句，以推论 27.2 的陈述为假设：如果 `𝗭𝗙𝗖` 相容，那么 `𝗭𝗙𝗖` 加上 `ch`
相容。`𝗭𝗙𝗖` 相容推出 `𝗭𝗙` 相容，由假设 `𝗭𝗙𝗖` 加 `gch` 相容；`𝗭𝗙` 证明 `gch` 推出 `ch`
（`AC.Ch16.zf_proves_gch_imp_ch`），所以 `𝗭𝗙𝗖` 加 `ch` 推出的矛盾也是 `𝗭𝗙𝗖` 加 `gch` 推出的矛盾。 -/
theorem consistent_ch_of_relativeConsistencyGCH (h : AC.Ch16.RelativeConsistencyGCH)
    (hZFC : Entailment.Consistent 𝗭𝗙𝗖) : Entailment.Consistent (insert AC.Ch16.ch 𝗭𝗙𝗖) := by
  have hZF : Entailment.Consistent 𝗭𝗙 := hZFC.of_subset Set.subset_union_left
  have hG := h hZF
  rw [← Entailment.not_inconsistent_iff_consistent] at hG ⊢
  intro hin
  apply hG
  have hbot : insert AC.Ch16.ch 𝗭𝗙𝗖 ⊢ ⊥ := Entailment.inconsistent_iff_provable_bot.1 hin
  have h1 : 𝗭𝗙𝗖 ⊢ AC.Ch16.ch 🡒 ⊥ := Entailment.deduction_iff.1 hbot
  have h2 : 𝗭𝗙𝗖 ⊢ gch 🡒 AC.Ch16.ch :=
    Entailment.Axiomatized.weakening Set.subset_union_left AC.Ch16.zf_proves_gch_imp_ch
  have h3 : insert gch 𝗭𝗙𝗖 ⊢ gch := Entailment.by_axm (Set.mem_insert _ _)
  have h4 : insert gch 𝗭𝗙𝗖 ⊢ ⊥ :=
    (Entailment.Axiomatized.weakening (Set.subset_insert _ _) h1) ⨀
      ((Entailment.Axiomatized.weakening (Set.subset_insert _ _) h2) ⨀ h3)
  exact Entailment.inconsistent_iff_provable_bot.2 h4

end AC.Ch27
