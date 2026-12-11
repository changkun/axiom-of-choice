import Foundation.FirstOrder.SetTheory.ZF.ZF
import Foundation.FirstOrder.SetTheory.NaturalNumberRec
import Foundation.FirstOrder.SetTheory.Universe
import Mathlib.Basic.Denumerable
import AC.Sec04

/-!
# 第 4 章 Zermelo–Fraenkel 公理系统

定理 4.1 至 4.4 说的是一个理论能证明什么，陈述建立在数理逻辑库 Foundation 上，写法与第 0.2、0.4 节
相同：`𝗭𝗙 ⊢ σ` 说 Foundation 的理论 `𝗭𝗙` 证明集合论语言 `ℒₛₑₜ` 中的句子 `σ`，`T ⊬ σ` 说 `T` 不能证明
`σ`。`ℕ` 写成"每个是最小归纳集的 `N`"（`AC.Sec04.IsLeastInductive.dfn`），`S(n)`、`𝒫(x)`、有序对、
定义域和值域写成 Foundation 的公式 `succ.dfn`、`power.dfn`、`kpair.dfn`、`domain.dfn`、`range.dfn`，
"`f` 是函数"写成 `IsFunction.dfn`。

* 定理 4.1：`𝗭𝗙` 证明幂集的迭代存在。正文证明的前两步（近似存在并且彼此一致）是 Foundation 的
  `NaturalNumberRec`，它在 `𝗭` 的模型中给出每个 `n` 处的值；第三步用替换模式 `replacement_exists`。
  `zf_proves_powerClosedSet` 是定理 4.1 的第二句，句子与定理 4.2 的是同一个 `powerClosedSet`。
* 定理 4.2：Foundation 的 `𝗭` 是 `𝗕𝗦𝗧 ∪ 𝗦𝗘𝗣`，`𝗕𝗦𝗧` 含有正则公理，所以 `𝗭` 就是正文的
  "Zermelo 集合论加上正则公理"，不是定义 4.1 的理论。按正文的证明，在 Foundation 的集合论模型
  `Universe` 中取 `A_0 = ℕ`、`A_{n+1} = 𝒫(A_n)`，它们的并 `M` 是 `𝗭` 的模型，句子在其中不成立；
  由可靠性定理（`unprovable_of_countermodel`），`𝗭` 不能证明它。
* 定理 4.3：理论是等号公理、空集公理和替换模式的并，不含分离模式。Foundation 的替换模式要求每个
  集合都恰好对应一个 `y`，正文的证明用的公式本来就是这样。
* 定理 4.4：在 `𝗭𝗙` 的模型中按正文的证明，用正则公理 `foundation`。
* 定理 4.5：说的是普通的数学对象，建立在 Mathlib 上，按正文的论证，最后引用 Cantor 定理
  `Function.cantor_surjective`。
* `Exercises`：习题 4.8 的解答。

Foundation 和 Mathlib 的证明到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean 没有检查
选择公理的使用。定理 4.1、4.3、4.4 的陈述本身说的是在不含选择公理的理论中的可证性。
-/

namespace AC.Ch04

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open AC.Sec04

universe u

/-! ### `𝗭𝗙` 的模型中的共同引理 -/

section model

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- 定理 4.1 和定理 4.4 用到：最小的归纳集就是 Foundation 的 `ω`（定理 0.4.1）。 -/
private lemma leastInductive_eq_ω {N : V} (hN : IsLeastInductive N) : N = ω :=
  subset_antisymm (hN.2 _ ω_isInductive) hN.1.ω_subset

end model

/-! ### 定理 4.1 -/

/-- 定理 4.1 的证明用到：起始值为 `ℕ`、每一步取前一个值的幂集的递归，写成公式。 -/
def powBlueprint : NaturalNumberRec.Blueprint 0 where
  zero := “z. !isω z”
  succ := “u z i. !power.dfn u z”

/-- 定理 4.1 的证明用到：`powBlueprint` 在 `𝗭` 的模型中给出的起始值 `ω` 和每一步的函数 `z ↦ 𝒫(z)`。 -/
noncomputable def powConstruction {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] :
    NaturalNumberRec.Construction V powBlueprint where
  zero _ := ω
  succ _ _ z := ℘ z
  zero_defined := ⟨fun v => by simp [powBlueprint]⟩
  succ_defined := ⟨fun v => by simp [powBlueprint]⟩

section model

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- 定理 4.1 的证明第三步的 `F(n)`：`ℕ` 的第 `n` 次幂集，即长度 `S(n)` 的近似在 `n` 处的值。 -/
private noncomputable abbrev iterPow (n : V) : V := (powConstruction (V := V)).result ![] n

/-- 定理 4.1 的证明用到：`F(0) = ℕ`。 -/
private lemma iterPow_zero : iterPow (∅ : V) = ω := by
  simp [iterPow, powConstruction, ← zero_def]

/-- 定理 4.1 的证明用到：`F(S(n)) = 𝒫(F(n))`。 -/
private lemma iterPow_succ {n : V} (hn : n ∈ (ω : V)) : iterPow (succ n) = ℘ iterPow n := by
  simp [iterPow, powConstruction, hn]

/-- 定理 4.1 的证明第三步用到：`F` 由公式定义，可以用于替换模式。 -/
private instance iterPow_definable : ℒₛₑₜ-function₁ (iterPow (V := V)) :=
  Language.Definable.of_iff (powConstruction (V := V)).result_definable fun w => by
    have h : (fun i : Fin 0 => w i.succ.succ) = ![] := funext fun i => i.elim0
    simp only [iterPow, h]

/-- 定理 4.1 在模型中：第三步由替换模式得到 `f = {(n, F(n)) : n ∈ ℕ}`，它是定义域为 `ℕ` 的函数，
`f(0) = ℕ`，`f(S(n)) = 𝒫(f(n))`；`ran f` 含有 `ℕ`，并且对幂集封闭。 -/
private lemma iterated_power' :
    ∃ f : V, IsFunction f ∧ domain f = ω ∧ ⟨∅, ω⟩ₖ ∈ f ∧
      (∀ n ∈ (ω : V), ∀ y, ⟨n, y⟩ₖ ∈ f → ⟨succ n, ℘ y⟩ₖ ∈ f) ∧
      ω ∈ range f ∧ ∀ x ∈ range f, ℘ x ∈ range f := by
  obtain ⟨f, hf⟩ := replacement_exists (ω : V) (fun n => ⟨n, iterPow n⟩ₖ) (by definability)
  have hmem : ∀ n y, ⟨n, y⟩ₖ ∈ f ↔ n ∈ (ω : V) ∧ y = iterPow n := by
    intro n y
    rw [hf]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨rfl, rfl⟩ := kpair_iff.1 h
      exact ⟨hx, rfl⟩
    · rintro ⟨hn, rfl⟩
      exact ⟨n, hn, rfl⟩
  -- `f` 是从 `ℕ` 到 `ran f` 的函数。
  have hfun : f ∈ range f ^ (ω : V) := by
    refine mem_function.intro (fun p hp => ?_) (fun n hn => ⟨iterPow n, (hmem n _).2 ⟨hn, rfl⟩,
      fun y hy => ((hmem n y).1 hy).2⟩)
    obtain ⟨n, hn, rfl⟩ := (hf p).1 hp
    exact kpair_mem_iff.2 ⟨hn, mem_range_of_kpair_mem ((hmem n _).2 ⟨hn, rfl⟩)⟩
  have h0 : ⟨∅, ω⟩ₖ ∈ f := (hmem _ _).2 ⟨empty_mem_ω, iterPow_zero.symm⟩
  have hs : ∀ n ∈ (ω : V), ∀ y, ⟨n, y⟩ₖ ∈ f → ⟨succ n, ℘ y⟩ₖ ∈ f := by
    intro n hn y hy
    obtain ⟨-, rfl⟩ := (hmem n y).1 hy
    exact (hmem _ _).2 ⟨ω_succ_closed hn, (iterPow_succ hn).symm⟩
  refine ⟨f, IsFunction.of_mem hfun, domain_eq_of_mem_function hfun, h0, hs,
    mem_range_of_kpair_mem h0, fun x hx => ?_⟩
  -- `x = f(n)`，于是 `𝒫(x) = f(S(n)) ∈ ran f`。
  obtain ⟨n, hn⟩ := mem_range_iff.1 hx
  exact mem_range_of_kpair_mem (hs n ((hmem n x).1 hn).1 x hn)

end model

/-- 定理 4.1：`𝗭𝗙` 证明存在定义域为 `ℕ` 的函数 `f`，`f(0) = ℕ`，并且对每个自然数 `n` 有
`f(S(n)) = 𝒫(f(n))`；集合 `X = ran f` 含有 `ℕ`，并且 `X` 的每个元素的幂集也属于 `X`。 -/
theorem exists_iterated_power :
    𝗭𝗙 ⊢ (“∀ N, !IsLeastInductive.dfn N → ∃ f, !IsFunction.dfn f ∧ !domain.dfn N f ∧
      (∀ e, !isEmpty e → ∃ p, !kpair.dfn p e N ∧ p ∈ f) ∧
      (∀ n ∈ N, ∀ n', !succ.dfn n' n → ∀ y, (∃ p, !kpair.dfn p n y ∧ p ∈ f) →
        ∀ q, !power.dfn q y → ∃ r, !kpair.dfn r n' q ∧ r ∈ f) ∧
      ∃ X, !range.dfn X f ∧ N ∈ X ∧ ∀ x ∈ X, ∀ p, !power.dfn p x → p ∈ X” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro N hN
  obtain rfl := leastInductive_eq_ω hN
  obtain ⟨f, hfun, hdom, h0, hs, hω, hX⟩ := iterated_power' (V := V)
  exact ⟨f, hfun, hdom.symm, h0, hs, hω, hX⟩

/-- 定理 4.1 和定理 4.2 的句子：存在集合 `X`，使 `ℕ ∈ X`，并且 `X` 的每个元素的幂集也属于 `X`。 -/
def powerClosedSet : SetTheorySentence :=
  “∀ N, !IsLeastInductive.dfn N → ∃ X, N ∈ X ∧ ∀ x ∈ X, ∀ p, !power.dfn p x → p ∈ X”

/-- 定理 4.1 第二句：`𝗭𝗙` 证明定理 4.2 的句子，`X` 取 `ran f`。 -/
theorem zf_proves_powerClosedSet : 𝗭𝗙 ⊢ powerClosedSet := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [powerClosedSet, models_iff, -mem_irrefl]
  intro N hN
  obtain rfl := leastInductive_eq_ω hN
  obtain ⟨f, -, -, -, -, hω, hX⟩ := iterated_power' (V := V)
  exact ⟨range f, hω, hX⟩

/-! ### 定理 4.2 -/

/-- 定理 4.2 的证明中的 `A_n`，取自 Foundation 的集合论模型 `Universe`：`A_0 = ℕ`，`A_{n+1} = 𝒫(A_n)`。 -/
noncomputable def iterPowSet : ℕ → Universe.{0}
  | 0 => Universe.omega
  | n + 1 => (iterPowSet n).powerset

/-- 定理 4.2 的证明中的 `M`：全体 `A_n` 的并。 -/
def zermeloModel : Set Universe.{0} := {x | ∃ n, x ∈ iterPowSet n}

/-- 定理 4.2 的证明用到：`ℕ` 的元素恰好是 Foundation 的 `ofNat k`。 -/
private lemma mem_omega_iff {x : Universe.{0}} :
    x ∈ Universe.omega ↔ ∃ k, Universe.ofNat k = x := by
  simp [Universe.omega]

/-- 定理 4.2 证明的 (1) 用到：自然数的元素都是自然数（定理 0.4.3 第 1 条）。 -/
private lemma mem_omega_of_mem_ofNat :
    ∀ k {z : Universe.{0}}, z ∈ Universe.ofNat k → z ∈ Universe.omega
  | 0, z, hz => by simp [Universe.ofNat] at hz
  | k + 1, z, hz => by
    rcases Universe.mem_insert_iff.1 hz with rfl | hz
    · exact mem_omega_iff.2 ⟨k, rfl⟩
    · exact mem_omega_of_mem_ofNat k hz

/-- 定理 4.2 证明的 (1)：对每个 `n`，`A_n` 的每个元素都是 `A_n` 的子集，并且 `A_n ⊆ A_{n+1}`。 -/
private lemma iterPowSet_spec : ∀ n, (∀ x ∈ iterPowSet n, x ⊆ iterPowSet n) ∧
    iterPowSet n ⊆ iterPowSet (n + 1)
  | 0 => by
    have h : ∀ x ∈ iterPowSet 0, x ⊆ iterPowSet 0 := by
      intro x hx z hz
      obtain ⟨k, rfl⟩ := mem_omega_iff.1 hx
      exact mem_omega_of_mem_ofNat k hz
    exact ⟨h, fun x hx => Universe.mem_powerset.2 (h x hx)⟩
  | n + 1 => by
    obtain ⟨-, h₂⟩ := iterPowSet_spec n
    have h : ∀ x ∈ iterPowSet (n + 1), x ⊆ iterPowSet (n + 1) := fun x hx z hz =>
      h₂ z (Universe.mem_powerset.1 hx z hz)
    exact ⟨h, fun x hx => Universe.mem_powerset.2 (h x hx)⟩

/-- 定理 4.2 证明的 (1)：`m ≤ n` 时 `A_m ⊆ A_n`。 -/
private lemma iterPowSet_mono {m n : ℕ} (h : m ≤ n) : iterPowSet m ⊆ iterPowSet n := by
  induction h with
  | refl => exact fun _ hz => hz
  | step _ ih => exact fun z hz => (iterPowSet_spec _).2 z (ih z hz)

/-- 定理 4.2 证明的 (2)：`M` 的元素的元素仍属于 `M`。 -/
private lemma zermeloModel_trans {x z : Universe.{0}} (hx : x ∈ zermeloModel) (hz : z ∈ x) :
    z ∈ zermeloModel := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, (iterPowSet_spec n).1 x hn z hz⟩

/-- 定理 4.2 证明的 (2)：`M` 的元素的每个子集都属于 `M`。 -/
private lemma zermeloModel_subset {x z : Universe.{0}} (hx : x ∈ zermeloModel) (hz : z ⊆ x) :
    z ∈ zermeloModel := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n + 1, Universe.mem_powerset.2 fun w hw => (iterPowSet_spec n).1 x hn w (hz w hw)⟩

/-- 定理 4.2 证明的 (2)：`M` 的两个元素都属于某个共同的 `A_k`。 -/
private lemma zermeloModel_common {x y : Universe.{0}} (hx : x ∈ zermeloModel)
    (hy : y ∈ zermeloModel) : ∃ k, x ∈ iterPowSet k ∧ y ∈ iterPowSet k := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  exact ⟨max m n, iterPowSet_mono (le_max_left m n) x hm, iterPowSet_mono (le_max_right m n) y hn⟩

/-- 定理 4.2 证明的 (3)：结构 `(M, ∈)` 的论域非空，空集属于 `A_0 = ℕ`。 -/
instance : Nonempty zermeloModel := ⟨⟨Universe.empty, 0, Universe.empty_mem_omega⟩⟩

/-- 定理 4.2 证明的 (3)：`(M, ∈)` 满足 Foundation 的 `𝗕𝗦𝗧`，即外延、空集、配对、并集、幂集、
无穷和正则公理，以及等号公理。`∈` 解释为真正的属于关系。 -/
instance zermeloModel_models_bst : zermeloModel↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧 := ⟨by
    intro φ hφ
    rcases hφ
    case equality h =>
      have : zermeloModel↓[ℒₛₑₜ] ⊧* (𝗘𝗤 _ : SetTheory) := inferInstance
      simpa [models_iff] using models_theory_iff.mp this _ h
    case empty_set =>
      simp only [models_iff]
      simp
      exact ⟨Universe.empty, ⟨0, Universe.empty_mem_omega⟩, fun _ => Universe.mem_empty_iff⟩
    case extensionality =>
      simp [models_iff]
      intro a ha b hb
      refine ⟨by rintro rfl; simp, fun h => Universe.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
      · exact (h z (zermeloModel_trans ha hz)).1 hz
      · exact (h z (zermeloModel_trans hb hz)).2 hz
    case pairing =>
      simp [models_iff]
      intro a ha b hb
      obtain ⟨k, hak, hbk⟩ := zermeloModel_common ha hb
      refine ⟨Universe.mk {a, b}, ⟨k + 1, Universe.mem_powerset.2 fun z hz => ?_⟩,
        fun z _ => by simp⟩
      rcases (by simpa using hz : z = a ∨ z = b) with rfl | rfl
      exacts [hak, hbk]
    case union =>
      simp [models_iff]
      intro a ha
      obtain ⟨n, hn⟩ := ha
      refine ⟨Universe.mk (⋃ i : a, i), ⟨n + 1, Universe.mem_powerset.2 fun z hz => ?_⟩,
        fun z _ => ?_⟩
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (Universe.mem_mk.1 hz)
        exact (iterPowSet_spec n).1 _ ((iterPowSet_spec n).1 a hn i i.2) z hi
      · simp only [Universe.mem_mk, Set.mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨i, ⟨zermeloModel_trans ⟨n, hn⟩ i.2, i.2⟩, hi⟩
        · rintro ⟨e, ⟨-, he⟩, hz⟩
          exact ⟨⟨e, he⟩, hz⟩
    case power_set =>
      simp [models_iff]
      intro a ha
      obtain ⟨n, hn⟩ := ha
      refine ⟨a.powerset, ⟨n + 2, Universe.mem_powerset.2 fun z hz => ?_⟩, fun z hz => ?_⟩
      · exact Universe.mem_powerset.2 fun w hw =>
          (iterPowSet_spec n).1 a hn w (Universe.mem_powerset.1 hz w hw)
      · rw [Universe.mem_powerset]
        exact ⟨fun h w hw => h w.1 hw, fun h w hw => h ⟨w, zermeloModel_trans hz hw⟩ hw⟩
    case infinity =>
      simp [models_iff, val_isSucc_iff]
      refine ⟨Universe.omega, fun e he hemp => ?_, ⟨1, Universe.mem_powerset.2 fun z hz => hz⟩,
        fun x hx hxω x' hx' hsucc => ?_⟩
      · have : e = Universe.empty := Universe.ext fun z =>
          ⟨fun hz => (hemp ⟨z, zermeloModel_trans he hz⟩ hz).elim,
            fun hz => (Universe.mem_empty_iff hz).elim⟩
        rw [this]
        exact Universe.empty_mem_omega
      · have : x' = x.insert x := Universe.ext fun z => by
          rw [Universe.mem_insert_iff]
          constructor
          · intro hz
            exact (hsucc z (zermeloModel_trans hx' hz)).1 hz
          · intro h
            rcases h with h | h
            · exact (hsucc z (h ▸ hx)).2 (Or.inl h)
            · exact (hsucc z (zermeloModel_trans hx h)).2 (Or.inr h)
        rw [this]
        exact Universe.omega_succ hxω
    case foundation =>
      simp [models_iff]
      intro a ha hne
      obtain ⟨w, hw⟩ := hne.nonempty
      obtain ⟨y, hy, hmin⟩ := Universe.minimal_exists_of_isNonempty ⟨⟨w.1, hw⟩⟩
      exact ⟨y, ⟨zermeloModel_trans ha hy, hy⟩, fun w _ hw => hmin w hw⟩⟩

/-- 定理 4.2 证明的 (3)：`(M, ∈)` 满足 Foundation 的 `𝗭`；分离模式的每一条都成立，因为 `M` 中元素的
每个子集都属于 `M`。 -/
instance zermeloModel_models_z : zermeloModel↓[ℒₛₑₜ] ⊧* 𝗭 := ⟨by
    intro φ hφ
    rcases hφ
    case inl =>
      rename_i hφ
      exact Theory.models _ 𝗕𝗦𝗧 hφ
    case inr =>
      rename_i hφ
      rcases hφ
      rename_i φ
      let P (f : ℕ → zermeloModel) (x : zermeloModel) : Prop :=
        φ.Eval (s := standardStructure zermeloModel) ![x] f
      suffices ∀ (f : ℕ → zermeloModel) (x : zermeloModel),
          ∃ y : zermeloModel, ∀ z : zermeloModel, z ∈ y ↔ z ∈ x ∧ P f z by
        simpa [models_iff, Axiom.separationSchema, Matrix.constant_eq_singleton, P]
      intro f x
      refine ⟨⟨Universe.sep x.1 (fun z => ∃ h : z ∈ zermeloModel, P f ⟨z, h⟩),
        zermeloModel_subset x.2 fun z hz => (Universe.mem_spec.1 hz).1⟩, fun z => ?_⟩
      show z.1 ∈ Universe.sep _ _ ↔ z.1 ∈ x.1 ∧ P f z
      rw [Universe.mem_spec]
      exact ⟨fun ⟨hz, _, hP⟩ => ⟨hz, hP⟩, fun ⟨hz, hP⟩ => ⟨hz, z.2, hP⟩⟩⟩

/-- 定理 4.2 的证明用到：在 `𝗭` 的每个模型中，公式 `IsLeastInductive.dfn` 说 `N` 是最小的归纳集。 -/
private lemma leastInductive_defined_z {V : Type*} [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭] :
    ℒₛₑₜ-predicate[V] (fun N => IsInductive N ∧ ∀ I, IsInductive I → N ⊆ I) via
      IsLeastInductive.dfn :=
  ⟨fun v => by simp [IsLeastInductive.dfn]⟩

/-- 定理 4.2 证明的 (3) 用到：`M` 的元素在结构中的元素恰好是它真正的元素，所以结构中的元素与
集合 `s` 的元素相同时，它就是 `s`。 -/
private lemma zermeloModel_val_eq {u : zermeloModel} {s : Universe.{0}}
    (hs : ∀ z ∈ s, z ∈ zermeloModel) (h : ∀ z : zermeloModel, z ∈ u ↔ z.1 ∈ s) : u.1 = s :=
  Universe.ext fun z => ⟨fun hz => (h ⟨z, zermeloModel_trans u.2 hz⟩).1 hz,
    fun hz => (h ⟨z, hs z hz⟩).2 hz⟩

/-- 定理 4.2 证明的 (3)：结构 `(M, ∈)` 中的空集就是空集。 -/
private lemma zermeloModel_empty : ((∅ : zermeloModel) : Universe.{0}) = Universe.empty :=
  zermeloModel_val_eq (fun _ hz => (Universe.mem_empty_iff hz).elim) fun _ =>
    ⟨fun hz => (not_mem_empty hz).elim, fun hz => (Universe.mem_empty_iff hz).elim⟩

/-- 定理 4.2 证明的 (3)：结构 `(M, ∈)` 中 `x` 的后继就是 `x ∪ {x}`。 -/
private lemma zermeloModel_succ (u : zermeloModel) : (succ u).1 = u.1.insert u.1 := by
  refine zermeloModel_val_eq (fun z hz => ?_) fun z => ?_
  · rcases Universe.mem_insert_iff.1 hz with rfl | hz
    exacts [u.2, zermeloModel_trans u.2 hz]
  · rw [mem_succ_iff, Universe.mem_insert_iff, Subtype.ext_iff]
    rfl

/-- 定理 4.2 证明的 (3)：结构 `(M, ∈)` 中 `x` 的幂集就是 `𝒫(x)`。 -/
private lemma zermeloModel_power (u : zermeloModel) : (℘ u).1 = u.1.powerset := by
  refine zermeloModel_val_eq (fun z hz => zermeloModel_subset u.2 (Universe.mem_powerset.1 hz))
    fun z => ?_
  rw [mem_power_iff, Universe.mem_powerset]
  exact ⟨fun h w hw => h ⟨w, zermeloModel_trans z.2 hw⟩ hw, fun h w hw => h w.1 hw⟩

/-- 定理 4.2 证明的 (2)：`ℕ` 属于 `M`。 -/
private lemma omega_mem_zermeloModel : Universe.omega ∈ zermeloModel :=
  ⟨1, Universe.mem_powerset.2 fun _ hz => hz⟩

/-- 定理 4.2 证明的 (3)：`ℕ` 在结构 `(M, ∈)` 中是归纳集，并且包含于结构中的每个归纳集，
所以结构中的 `ℕ` 就是 `ℕ`。 -/
private lemma zermeloModel_leastInductive :
    IsInductive (⟨Universe.omega, omega_mem_zermeloModel⟩ : zermeloModel) ∧
      ∀ I : zermeloModel, IsInductive I → ⟨Universe.omega, omega_mem_zermeloModel⟩ ⊆ I := by
  refine ⟨⟨?_, fun y hy => ?_⟩, fun I hI z hz => ?_⟩
  · show ((∅ : zermeloModel) : Universe.{0}) ∈ Universe.omega
    rw [zermeloModel_empty]
    exact Universe.empty_mem_omega
  · show (succ y).1 ∈ Universe.omega
    rw [zermeloModel_succ]
    exact Universe.omega_succ hy
  · obtain ⟨k, hk⟩ := mem_omega_iff.1 (show z.1 ∈ Universe.omega from hz)
    -- 对 `k` 归纳，每个自然数都属于结构中的归纳集 `I`。
    have : ∀ k (hk : Universe.ofNat k ∈ zermeloModel),
        (⟨Universe.ofNat k, hk⟩ : zermeloModel) ∈ I := by
      intro k
      induction k with
      | zero =>
        intro hk
        have : (⟨Universe.ofNat 0, hk⟩ : zermeloModel) = ∅ :=
          Subtype.ext zermeloModel_empty.symm
        rw [this]
        exact hI.zero
      | succ k ih =>
        intro hk
        have hk' : Universe.ofNat k ∈ zermeloModel := ⟨0, mem_omega_iff.2 ⟨k, rfl⟩⟩
        have : (⟨Universe.ofNat (k + 1), hk⟩ : zermeloModel) = succ ⟨Universe.ofNat k, hk'⟩ :=
          Subtype.ext (zermeloModel_succ ⟨Universe.ofNat k, hk'⟩).symm
        rw [this]
        exact hI.succ (ih hk')
    have hz' : z = ⟨Universe.ofNat k, hk ▸ z.2⟩ := Subtype.ext hk.symm
    rw [hz']
    exact this k _

/-- 定理 4.2：Foundation 的 `𝗭`，即 Zermelo 集合论加上正则公理，不能证明句子 `powerClosedSet`：
存在集合 `X`，使 `ℕ ∈ X`，并且 `X` 的每个元素的幂集也属于 `X`。按正文的证明，`(M, ∈)` 是 `𝗭` 的
模型，句子在其中不成立，由可靠性定理（Foundation 的 `unprovable_of_countermodel`）得到。 -/
theorem z_not_proves_powerClosedSet : 𝗭 ⊬ powerClosedSet := by
  refine unprovable_of_countermodel 𝗭 (M := zermeloModel) ?_
  intro h
  have := leastInductive_defined_z (V := zermeloModel)
  simp only [powerClosedSet, models_iff] at h
  simp at h
  -- (4)：设 `X ∈ M`，`ℕ ∈ X`，并且 `X` 的每个元素的幂集都属于 `X`。
  obtain ⟨X, hωX, hXM, hX⟩ := h Universe.omega omega_mem_zermeloModel
    zermeloModel_leastInductive.1 fun I hI hInd => zermeloModel_leastInductive.2 ⟨I, hI⟩ hInd
  -- 对 `n` 归纳，每个 `A_n` 都属于 `X`。
  have hA : ∀ n, iterPowSet n ∈ zermeloModel := fun n =>
    ⟨n + 1, Universe.mem_powerset.2 fun _ hz => hz⟩
  have hmem : ∀ n, iterPowSet n ∈ X := by
    intro n
    induction n with
    | zero => exact hωX
    | succ n ih =>
      have h' : (℘ (⟨iterPowSet n, hA n⟩ : zermeloModel)).1 ∈ X := hX (iterPowSet n) (hA n) ih
      rwa [zermeloModel_power] at h'
  -- 设 `X ∈ A_m`。由 (1)，`X ⊆ A_m`，于是 `A_m ∈ A_m`，与定理 0.2.3 矛盾。
  obtain ⟨m, hm⟩ := hXM
  exact mem_irrefl (iterPowSet m) ((iterPowSet_spec m).1 X hm _ (hmem m))

/-! ### 定理 4.3 -/

/-- 定理 4.3 的理论包含等号公理。 -/
private instance eq_weakerThan_emptyRepl :
    𝗘𝗤 ℒₛₑₜ ⪯ (𝗘𝗤 ℒₛₑₜ ∪ {“∃ e, !isEmpty e”} ∪ 𝗥𝗘𝗣𝗟 : SetTheory) :=
  Entailment.WeakerThan.ofSubset fun _ h => Or.inl (Or.inl h)

/-- 定理 4.3 的理论包含替换模式。 -/
private instance repl_weakerThan_emptyRepl :
    𝗥𝗘𝗣𝗟 ⪯ (𝗘𝗤 ℒₛₑₜ ∪ {“∃ e, !isEmpty e”} ∪ 𝗥𝗘𝗣𝗟 : SetTheory) :=
  Entailment.WeakerThan.ofSubset Set.subset_union_right

section repl

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗥𝗘𝗣𝗟]

/-- 定理 4.3 的证明用到：在满足替换模式的结构中，对带参数的公式 `φ` 用替换模式。
证明与 Foundation 的 `replacement_exists_eval` 相同，只假设替换模式。 -/
private lemma replacement_exists_eval' (φ : SetTheorySemiformula V 2) (X : V)
    (h : ∀ x : V, ∃! y : V, φ.Eval ![x, y] id) :
    ∃ Y : V, ∀ y : V, y ∈ Y ↔ ∃ x ∈ X, φ.Eval ![x, y] id := by
  classical
  let _ : Inhabited V := Classical.inhabited_of_nonempty inferInstance
  let f := φ.enumerateFVar
  let ψ := (Rew.rewriteMap φ.idxOfFVar) ▹ φ
  have whole := by
    simpa [models_iff, Semiformula.eval_univCl, Axiom.replacementSchema]
      using Theory.models V 𝗥𝗘𝗣𝗟 (Replacement.replacement ψ)
  have cond : ∀ x, ∃! y : V, ψ.Eval ![x, y] f := by
    simpa [ψ, f, Semiformula.eval_rewriteMap]
  simpa [ψ, f, Semiformula.eval_rewriteMap, Matrix.constant_eq_singleton] using whole f cond X

/-- 定理 4.3 的证明用到：在满足替换模式的结构中，对可定义的关系 `R` 用替换模式。
证明与 Foundation 的 `replacement_rel_exists` 相同，只假设替换模式。 -/
private lemma replacement_rel_exists' (X : V) (R : V → V → Prop) (h : ∀ x, ∃! y, R x y)
    (hR : ℒₛₑₜ-relation R) : ∃ Y : V, ∀ y, y ∈ Y ↔ ∃ x ∈ X, R x y := by
  rcases hR with ⟨φ, hR⟩
  have hR {x y : V} := by simpa using hR.iff ![x, y]
  have cond : ∀ x : V, ∃! y : V, φ.Eval ![x, y] id := by simpa [← hR] using h
  simpa [hR] using replacement_exists_eval' φ X cond

/-- 定理 4.3 在模型中，按正文的证明：`X` 中没有满足 `P` 的元素时取空集；否则取一个这样的 `a`，
把满足 `P` 的 `x` 换成 `x`，其余的换成 `a`，用替换模式。 -/
private lemma separation_of_replacement' (hempty : ∃ e : V, SetTheory.IsEmpty e) (P : V → Prop)
    [hP : ℒₛₑₜ-predicate P] (X : V) : ∃ Y : V, ∀ z, z ∈ Y ↔ z ∈ X ∧ P z := by
  by_cases hX : ∃ a ∈ X, P a
  · obtain ⟨a, haX, ha⟩ := hX
    -- `ψ(x, y)` 是 `(φ(x) ∧ y = x) ∨ (¬φ(x) ∧ y = a)`，每个 `x` 恰好对应一个 `y`。
    have hR : ∀ x, ∃! y, (P x ∧ y = x) ∨ (¬P x ∧ y = a) := by
      intro x
      by_cases hx : P x
      · exact ⟨x, Or.inl ⟨hx, rfl⟩, fun y hy => hy.elim (fun h => h.2) (fun h => (h.1 hx).elim)⟩
      · exact ⟨a, Or.inr ⟨hx, rfl⟩, fun y hy => hy.elim (fun h => (hx h.1).elim) (fun h => h.2)⟩
    obtain ⟨Y, hY⟩ := replacement_rel_exists' X _ hR (by definability)
    refine ⟨Y, fun z => (hY z).trans ⟨?_, fun hz => ⟨z, hz.1, Or.inl ⟨hz.2, rfl⟩⟩⟩⟩
    rintro ⟨x, hx, (⟨hPx, rfl⟩ | ⟨-, rfl⟩)⟩
    exacts [⟨hx, hPx⟩, ⟨haX, ha⟩]
  · obtain ⟨e, he⟩ := hempty
    exact ⟨e, fun z => ⟨fun hz => (he z hz).elim, fun hz => (hX ⟨z, hz⟩).elim⟩⟩

end repl

/-- 定理 4.3：对每个公式 `φ`，只含等号公理、空集公理和替换模式的理论证明分离模式中 `φ` 给出的
那条公理，`φ` 其余的自由变元是参数，由 `.univCl` 加全称量词。 -/
theorem separation_of_replacement (φ : SetTheorySemiproposition 1) :
    (𝗘𝗤 ℒₛₑₜ ∪ {“∃ e, !isEmpty e”} ∪ 𝗥𝗘𝗣𝗟 : SetTheory) ⊢
      (“∀ x, ∃ y, ∀ z, z ∈ y ↔ z ∈ x ∧ !φ z” : SetTheoryProposition).univCl := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ hT => ?_
  have : V↓[ℒₛₑₜ] ⊧* 𝗥𝗘𝗣𝗟 := models_of_subtheory hT
  have hempty : ∃ e : V, SetTheory.IsEmpty e := by
    simpa [models_iff] using! hT.models_set (φ := “∃ e, !isEmpty e”) (Or.inl (Or.inr rfl))
  simp [models_iff, Semiformula.eval_univCl]
  intro f X
  -- 参数取 `f` 时 `φ` 定义的谓词可以用于替换模式。
  refine separation_of_replacement' hempty (fun z => φ.Eval ![z] f) X
    (hP := ⟨⟨Rew.rewriteMap f ▹ φ, fun w => ?_⟩⟩)
  simp [Semiformula.eval_rewriteMap, ← Matrix.fun_eq_vec_one]

/-! ### 定理 4.4 -/

section model

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- 定理 4.4 在模型中，按正文的证明：`ran f` 非空，正则公理给出它的一个元素 `f(k)`，
它与 `ran f` 没有公共元素；但 `f(S(k))` 是两者的公共元素。 -/
private lemma no_descending' {f : V} (hdom : domain f = ω)
    (h : ∀ n ∈ (ω : V), ∀ y, ⟨n, y⟩ₖ ∈ f → ∀ z, ⟨succ n, z⟩ₖ ∈ f → z ∈ y) : False := by
  obtain ⟨y₀, hy₀⟩ := mem_domain_iff.1 (hdom ▸ empty_mem_ω : (∅ : V) ∈ domain f)
  have : IsNonempty (range f) := ⟨⟨y₀, mem_range_of_kpair_mem hy₀⟩⟩
  obtain ⟨y, hy, hmin⟩ := foundation (range f)
  obtain ⟨k, hk⟩ := mem_range_iff.1 hy
  have hkω : k ∈ (ω : V) := hdom ▸ mem_domain_of_kpair_mem hk
  obtain ⟨z, hz⟩ := mem_domain_iff.1 (hdom ▸ ω_succ_closed hkω : succ k ∈ domain f)
  exact hmin z (mem_range_of_kpair_mem hz) (h k hkω y hk z hz)

end model

/-- 定理 4.4：`𝗭𝗙` 证明不存在定义域为 `ℕ` 的函数 `f`，使得对每个自然数 `n` 都有 `f(S(n)) ∈ f(n)`。 -/
theorem no_descending_mem_seq :
    𝗭𝗙 ⊢ (“∀ N, !IsLeastInductive.dfn N → ¬∃ f, !IsFunction.dfn f ∧ !domain.dfn N f ∧
      ∀ n ∈ N, ∀ n', !succ.dfn n' n → ∀ y z, (∃ p, !kpair.dfn p n y ∧ p ∈ f) →
        (∃ q, !kpair.dfn q n' z ∧ q ∈ f) → z ∈ y” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff, -mem_irrefl]
  intro N hN f
  obtain rfl := leastInductive_eq_ω hN
  by_contra h
  push Not at h
  exact no_descending' h.2.1.symm h.2.2

/-! ### 定理 4.5 -/

/-- 定理 4.5：设 `(M, E)` 是集合论语言的结构，二阶分离在其中成立：对每个 `a` 和 `M` 的每个子集 `Q`，
有 `c` 使 `c_E = a_E ∩ Q`。如果 `M` 可数，那么每个 `a_E` 是有限集。按正文的论证，最后引用 Cantor
定理 `Function.cantor_surjective`。 -/
theorem finite_of_secondOrderSeparation {M : Type u} [Countable M] (E : M → M → Prop)
    (hsep : ∀ (a : M) (Q : Set M), ∃ c, {b | E b c} = {b | E b a} ∩ Q) (a : M) :
    {b | E b a}.Finite := by
  by_contra hinf
  set A : Set M := {b | E b a}
  -- `a_E` 是 `M` 的子集，所以可数；它又是无穷集，所以与 `ℕ` 等势。
  have : Infinite A := Set.infinite_coe_iff.mpr hinf
  obtain ⟨b⟩ : Nonempty (A ≃ ℕ) := nonempty_equiv_of_countable
  -- `M` 可数并且非空，有满射 `e : ℕ → M`。
  have : Nonempty M := ⟨a⟩
  obtain ⟨e, he⟩ := exists_surjective_nat M
  -- 记 `c = e(n)`：如果 `c_E ⊆ a_E`，令 `g(n) = c_E`，否则令 `g(n) = ∅`。
  classical
  let g : ℕ → Set A := fun n =>
    if {x | E x (e n)} ⊆ A then {x : A | E x.1 (e n)} else ∅
  -- 由二阶分离，`g` 是从 `ℕ` 到 `a_E` 的幂集的满射。
  have hg : Function.Surjective g := by
    intro Q
    obtain ⟨c, hc⟩ := hsep a (Subtype.val '' Q)
    obtain ⟨n, rfl⟩ := he c
    have hsub : {x | E x (e n)} ⊆ A := by
      rw [hc]
      exact Set.inter_subset_left
    refine ⟨n, ?_⟩
    ext x
    simp only [g, hsub, ↓reduceIte]
    change x.1 ∈ {x | E x (e n)} ↔ x ∈ Q
    rw [hc]
    simp [x.2]
  -- `g ∘ b` 是从 `a_E` 到它的幂集的满射，与 Cantor 定理矛盾。
  exact Function.cantor_surjective (g ∘ b) (hg.comp b.surjective)

namespace Exercises

/-- 习题 4.8（定理 4.4 的类比）：关系 `r` 代替属于关系，`reg` 代替正则公理：每个非空的 `S` 有一个元素 `y`，
`S` 中没有元素与 `y` 有关系 `r`。那么不存在序列 `f` 使对每个 `n` 都有 `r (f (n + 1)) (f n)`。 -/
theorem no_descending {α : Type u} (r : α → α → Prop)
    (reg : ∀ S : α → Prop, (∃ x, S x) → ∃ y, S y ∧ ∀ z, S z → ¬r z y)
    (f : Nat → α) : ¬∀ n, r (f (n + 1)) (f n) := by
  intro h
  -- 把 `reg` 用于 `f` 的值组成的谓词，得到 `f k`，没有值与它有关系 `r`。
  obtain ⟨y, ⟨k, rfl⟩, hy⟩ := reg (fun x => ∃ n, f n = x) ⟨f 0, 0, rfl⟩
  exact hy (f (k + 1)) ⟨k + 1, rfl⟩ (h k)

/-- info: 'AC.Ch04.Exercises.no_descending' does not depend on any axioms -/
#guard_msgs in #print axioms no_descending

end Exercises

end AC.Ch04
