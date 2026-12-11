import Foundation.FirstOrder.SetTheory.NaturalNumberRec
import AC.Ch36

/-!
# 选择原理不改变算术定理（定理 39.4）

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。理论 `𝗭𝗙` 和 `𝗭𝗙𝗖` 的公理是 Foundation 的，`𝗭𝗙` 中没有选择公理；
`𝗭𝗙𝗖` 是 `𝗭𝗙` 加上定理 1.4 形式的选择公理（见第 27 章）。

* 依赖选择公理（定义 7.2）写成 `ℒₛₑₜ` 的句子 `dc`：对每个非空集合 `X` 和集合 `R`，若每个 `x ∈ X` 都有
  `y ∈ X` 使 `(x, y) ∈ R`，则有函数 `f : ω → X`，对每个 `n ∈ ω`，`(f(n), f(n + 1)) ∈ R`。
  `models_dc_iff` 说明这个句子在 `𝗭𝗙` 的模型中说的就是这件事。"ZF 加依赖选择公理"是 `insert dc 𝗭𝗙`。
* `zfc_proves_dc`：`𝗭𝗙𝗖 ⊢ dc`，这是定理 7.3 在形式理论中的说法。照定理 7.3 的证明在 `𝗭𝗙𝗖` 的任意模型中
  验证，再由 Foundation 的完备性定理 `SetTheory.complete` 得到可证：各个 `{x} × R[x]` 组成的集合族的成员
  两两不相交，由选择公理有截面，截面给出函数 `g : X → X`，`(x, g(x)) ∈ R`；再由 Foundation 的自然数递归
  `NaturalNumberRec` 得到 `f(0) = x₀`，`f(n + 1) = g(f(n))`。
* 定理 39.4 对算术句子写成 `arith_zf_iff_zfdc_iff_zfc`：算术句子是第 27 章的 `arithSentence ψ`，`ψ` 是有界公式。
  两个容易的方向对每个句子成立（`zfdc_of_zf`、`zfc_of_zfdc`）；由 ZFC 回到 ZF 的方向是第 27 章只有陈述的
  `AC.Ch27.ConservativeArithmetic`，作为假设，经过第 36 章的 `AC.Ch36.zfc_conservative_of_conservativeArithmetic`。
* 定理 39.4 对 `Σ¹₂`、`Π¹₂` 句子写成 `sigma12_zf_iff_zfdc_iff_zfc`：句子是第 27 章的 `sigma12Sentence k m ψ`
  和 `pi12Sentence k m ψ`；由 ZFC 回到 ZF 的方向是第 27 章只有陈述的 `AC.Ch27.ConservativeSigma12`（定理 27.5
  的第 2 句），作为假设。
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace AC.Ch39

/-- 定理 39.4 所用：依赖选择公理（定义 7.2）写成 `ℒₛₑₜ` 的句子：`X` 非空、每个 `x ∈ X` 都有 `y ∈ X`
使 `(x, y) ∈ R` 时，有 `f ∈ X^ω`，对每个 `n ∈ ω` 有 `(f(n), f(n + 1)) ∈ R`。 -/
def dc : SetTheorySentence :=
  “∀ X R, (∃ x, x ∈ X) → (∀ x ∈ X, ∃ y ∈ X, ∃ p, !kpair.dfn p x y ∧ p ∈ R) →
    ∃ w f, !isω w ∧ (∃ F, !function.dfn F X w ∧ f ∈ F) ∧
      ∀ n ∈ w, ∃ m a b p q r, !isSucc m n ∧ !kpair.dfn p n a ∧ p ∈ f ∧ !kpair.dfn q m b ∧ q ∈ f ∧
        !kpair.dfn r a b ∧ r ∈ R”

/-- 定理 39.4 所用：句子 `dc` 在 `𝗭𝗙` 的模型中成立，当且仅当模型中依赖选择公理成立。 -/
lemma models_dc_iff {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    V↓[ℒₛₑₜ] ⊧ dc ↔ ∀ X R : V, (∃ x, x ∈ X) → (∀ x ∈ X, ∃ y ∈ X, ⟨x, y⟩ₖ ∈ R) →
      ∃ f ∈ X ^ (ω : V), ∀ n ∈ (ω : V), ∃ a b, ⟨n, a⟩ₖ ∈ f ∧ ⟨succ n, b⟩ₖ ∈ f ∧ ⟨a, b⟩ₖ ∈ R := by
  simp [dc, models_iff]

/-- 定理 39.4 的证明所用（定理 7.3）：递归的蓝图，参数是有序对 `c = (x₀, g)`，起始值 `x₀`，每一步取 `g` 的值。 -/
def dcBP : NaturalNumberRec.Blueprint 1 where
  zero := “z c. !kpair.π₁.dfn z c”
  succ := “u z i c. ∃ g, !kpair.π₂.dfn g c ∧ !value.dfn u g z”

/-- 定理 39.4 的证明所用：`z = f(n)` 写成公式，即上面的递归在 `n` 处的值。 -/
def dcSeq.dfn : SetTheorySemisentence 3 := “z c n. !dcBP.resultDef z n c”

section zfc

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]

/-- 定理 39.4 的证明所用：`𝗭𝗙𝗖` 的模型中定理 1.4 形式的选择公理成立。 -/
lemma choice_model : ∀ 𝓧 : V, (∀ X ∈ 𝓧, IsNonempty X) →
    (∀ X ∈ 𝓧, ∀ Y ∈ 𝓧, (∃ x ∈ X, x ∈ Y) → X = Y) →
      ∃ C : V, ∀ X ∈ 𝓧, ∃! x : V, x ∈ C ∧ x ∈ X := by
  simpa [models_iff, Axiom.choice] using Theory.models V 𝗔𝗖 (Set.mem_singleton Axiom.choice)

/-- 定理 39.4 的证明所用：`f ∈ Y^X`，`(x, y) ∈ f`，则 `f` 在 `x` 处的值是 `y`。 -/
lemma value_eq_of_mem {f X Y x y : V} (hf : f ∈ Y ^ X) (hxy : ⟨x, y⟩ₖ ∈ f) : f ‘ x = y := by
  have hx : x ∈ X := (mem_of_mem_functions hf hxy).1
  have hu := (mem_function_iff.1 hf).2 x hx
  ext z
  simp only [value, mem_sep_iff, mem_sUnion_iff, mem_range_iff]
  constructor
  · rintro ⟨_, y', hzy', hxy'⟩
    rwa [hu.unique hxy' hxy] at hzy'
  · intro hz
    exact ⟨⟨y, ⟨x, hxy⟩, hz⟩, y, hz, hxy⟩

/-- 定理 39.4 的证明所用：蓝图 `dcBP` 在模型中的解释。 -/
noncomputable def dcC : NaturalNumberRec.Construction V dcBP where
  zero v := kpair.π₁ (v 0)
  succ v _ z := value (kpair.π₂ (v 0)) z
  zero_defined := ⟨fun v => by simp [dcBP]⟩
  succ_defined := ⟨fun v => by simp [dcBP]⟩

/-- 定理 39.4 的证明所用：递归给出的序列在 `n` 处的值，参数 `c = (x₀, g)`。 -/
noncomputable def dcSeq (c n : V) : V := dcC.result ![c] n

/-- 定理 39.4 的证明所用：公式 `dcSeq.dfn` 在模型中定义 `dcSeq`。 -/
instance dcSeq.defined : ℒₛₑₜ-function₂[V] dcSeq via dcSeq.dfn := ⟨fun v => by
  have h := (dcC (V := V)).result_defined.iff ![v 0, v 2, v 1]
  have h1 : (![v 1] : Fin 1 → V) = fun _ => v 1 := by
    funext i; simp
  simp [dcSeq.dfn, dcSeq, h1] at h ⊢
  exact h⟩

/-- 定理 39.4 的证明所用：`dcSeq` 可定义。 -/
instance dcSeq.definable : ℒₛₑₜ-function₂[V] dcSeq := dcSeq.defined.to_definable

/-- 定理 39.4 的证明所用：`f(0) = x₀`。 -/
lemma dcSeq_zero (a g : V) : dcSeq ⟨a, g⟩ₖ 0 = a := by
  rw [dcSeq, NaturalNumberRec.Construction.result_zero]
  simp [dcC]

/-- 定理 39.4 的证明所用：`f(n + 1) = g(f(n))`。 -/
lemma dcSeq_succ (a g : V) {n : V} (hn : n ∈ (ω : V)) :
    dcSeq ⟨a, g⟩ₖ (succ n) = g ‘ (dcSeq ⟨a, g⟩ₖ n) := by
  rw [dcSeq, NaturalNumberRec.Construction.result_succ _ _ hn]
  simp [dcC, dcSeq]

/-- 定理 39.4 的证明所用：`f(n) ∈ X` 是可定义的性质。 -/
lemma dcSeq_mem_definable (c X : V) : ℒₛₑₜ-predicate (fun n => dcSeq c n ∈ X) := by
  definability

/-- 定理 39.4 的证明所用：`p = (n, f(n))` 是可定义的性质。 -/
lemma dcSeq_graph_definable (c : V) : ℒₛₑₜ-predicate (fun p => ∃ n, p = ⟨n, dcSeq c n⟩ₖ) := by
  definability

/-- 定理 39.4 的证明所用（定理 7.3）：`𝗭𝗙𝗖` 的每个模型中依赖选择公理成立。截面给出 `g : X → X`，
`(x, g(x)) ∈ R`；递归给出 `f(0) = x₀`，`f(n + 1) = g(f(n))`。 -/
lemma models_dc : V↓[ℒₛₑₜ] ⊧ dc := by
  rw [models_dc_iff]
  rintro X R ⟨x₀, hx₀⟩ htot
  -- `Z_x = {x} × R[x]`，即 `R` 中第一个分量为 `x` 的有序对。
  have hsec : ∀ x ∈ X, ∃ Z : V, ∀ p, p ∈ Z ↔ ∃ y ∈ X, p = ⟨x, y⟩ₖ ∧ ⟨x, y⟩ₖ ∈ R := by
    intro x hx
    obtain ⟨Z, hZ⟩ := separation_exists (X ×ˢ X)
      (fun p => ∃ y ∈ X, p = ⟨x, y⟩ₖ ∧ ⟨x, y⟩ₖ ∈ R) (by definability)
    refine ⟨Z, fun p => (hZ p).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
    obtain ⟨y, hy, rfl, -⟩ := h
    simp [hx, hy]
  -- 这些 `Z_x` 组成的集合族 `𝓧`。
  obtain ⟨𝓧, h𝓧⟩ := separation_exists (℘ (X ×ˢ X))
    (fun Z => ∃ x ∈ X, ∀ p, p ∈ Z ↔ ∃ y ∈ X, p = ⟨x, y⟩ₖ ∧ ⟨x, y⟩ₖ ∈ R) (by definability)
  have hmem𝓧 : ∀ x ∈ X, ∀ Z : V, (∀ p, p ∈ Z ↔ ∃ y ∈ X, p = ⟨x, y⟩ₖ ∧ ⟨x, y⟩ₖ ∈ R) → Z ∈ 𝓧 := by
    intro x hx Z hZ
    refine (h𝓧 Z).2 ⟨?_, x, hx, hZ⟩
    rw [mem_power_iff]
    intro p hp
    obtain ⟨y, hy, rfl, -⟩ := (hZ p).1 hp
    simp [hx, hy]
  -- 成员非空、两两不相交，由选择公理有截面 `C`。这是证明中唯一用到选择公理的一步。
  obtain ⟨C, hC⟩ := choice_model 𝓧 (fun Z hZ => by
      obtain ⟨-, x, hx, hZx⟩ := (h𝓧 Z).1 hZ
      obtain ⟨y, hy, hxy⟩ := htot x hx
      exact ⟨⟨_, (hZx _).2 ⟨y, hy, rfl, hxy⟩⟩⟩)
    (fun Z hZ Z' hZ' ⟨p, hpZ, hpZ'⟩ => by
      obtain ⟨-, x, hx, hZx⟩ := (h𝓧 Z).1 hZ
      obtain ⟨-, x', hx', hZx'⟩ := (h𝓧 Z').1 hZ'
      obtain ⟨y, hy, rfl, -⟩ := (hZx _).1 hpZ
      obtain ⟨y', hy', hp', -⟩ := (hZx' _).1 hpZ'
      obtain ⟨rfl, -⟩ := kpair_inj hp'
      ext q
      rw [hZx, hZx'])
  -- `g = C ∩ R ∩ (X × X)` 是从 `X` 到 `X` 的函数，`(x, g(x)) ∈ R`。
  obtain ⟨g, hg⟩ := separation_exists (X ×ˢ X) (fun p => p ∈ C ∧ p ∈ R) (by definability)
  have hgX : ∀ x ∈ X, ∃ y ∈ X, ⟨x, y⟩ₖ ∈ g ∧ ⟨x, y⟩ₖ ∈ R ∧
      ∀ y', ⟨x, y'⟩ₖ ∈ g → y' = y := by
    intro x hx
    obtain ⟨Z, hZ⟩ := hsec x hx
    obtain ⟨z, ⟨hzC, hzZ⟩, hzu⟩ := hC Z (hmem𝓧 x hx Z hZ)
    obtain ⟨y, hy, rfl, hxyR⟩ := (hZ z).1 hzZ
    refine ⟨y, hy, (hg _).2 ⟨by simp [hx, hy], hzC, hxyR⟩, hxyR, fun y' hy' => ?_⟩
    obtain ⟨hy'X, hy'C, hy'R⟩ := (hg _).1 hy'
    have := hzu _ ⟨hy'C, (hZ _).2 ⟨y', (by simpa using hy'X : x ∈ X ∧ y' ∈ X).2, rfl, hy'R⟩⟩
    exact (kpair_inj this).2
  have hgfun : g ∈ X ^ X := by
    rw [mem_function_iff]
    refine ⟨fun p hp => ((hg p).1 hp).1, fun x hx => ?_⟩
    obtain ⟨y, -, hxy, -, hu⟩ := hgX x hx
    exact ⟨y, hxy, hu⟩
  have hgval : ∀ x ∈ X, g ‘ x ∈ X ∧ ⟨x, g ‘ x⟩ₖ ∈ R := by
    intro x hx
    obtain ⟨y, hy, hxy, hxyR, -⟩ := hgX x hx
    rw [value_eq_of_mem hgfun hxy]
    exact ⟨hy, hxyR⟩
  -- 递归：`f(0) = x₀`，`f(n + 1) = g(f(n))`，每个 `f(n)` 属于 `X`。
  have hsX : ∀ n ∈ (ω : V), dcSeq ⟨x₀, g⟩ₖ n ∈ X := by
    refine naturalNumber_induction (fun n => dcSeq ⟨x₀, g⟩ₖ n ∈ X) (dcSeq_mem_definable _ _) ?_ ?_
    · show dcSeq ⟨x₀, g⟩ₖ 0 ∈ X
      rw [dcSeq_zero]; exact hx₀
    · intro n hn ih
      rw [dcSeq_succ x₀ g hn]
      exact (hgval _ ih).1
  -- `f` 的图像是集合。
  obtain ⟨F, hF⟩ := separation_exists ((ω : V) ×ˢ X)
    (fun p => ∃ n, p = ⟨n, dcSeq ⟨x₀, g⟩ₖ n⟩ₖ) (dcSeq_graph_definable _)
  have hFmem : ∀ n ∈ (ω : V), ⟨n, dcSeq ⟨x₀, g⟩ₖ n⟩ₖ ∈ F := fun n hn =>
    (hF _).2 ⟨kpair_mem_iff.2 ⟨hn, hsX n hn⟩, n, rfl⟩
  refine ⟨F, ?_, fun n hn => ⟨_, _, hFmem n hn, hFmem _ (ω_succ_closed hn), ?_⟩⟩
  · rw [mem_function_iff]
    refine ⟨fun p hp => ((hF p).1 hp).1, fun n hn => ⟨_, hFmem n hn, fun y hy => ?_⟩⟩
    obtain ⟨-, n', hn'⟩ := (hF _).1 hy
    obtain ⟨rfl, rfl⟩ := kpair_inj hn'
    rfl
  · rw [dcSeq_succ x₀ g hn]
    exact (hgval _ (hsX n hn)).2

end zfc

/-- 定理 39.4 的证明所用（定理 7.3）：`𝗭𝗙𝗖` 证明依赖选择公理。由完备性定理，只需在 `𝗭𝗙𝗖` 的每个模型中验证。 -/
theorem zfc_proves_dc : 𝗭𝗙𝗖 ⊢ dc :=
  SetTheory.complete _ _ fun (V : Type) _ _ _ => models_dc (V := V)

/-- 定理 39.4 的证明所用：ZF 证明的句子，ZF 加依赖选择公理也证明（公理更多）。 -/
theorem zfdc_of_zf {φ : SetTheorySentence} (h : 𝗭𝗙 ⊢ φ) : insert dc 𝗭𝗙 ⊢ φ :=
  Entailment.Axiomatized.weakening (Set.subset_insert _ _) h

/-- 定理 39.4 的证明所用：ZF 加依赖选择公理证明的句子，ZFC 也证明。`𝗭𝗙𝗖` 的模型满足 `𝗭𝗙` 和 `dc`
（`models_dc`），由可靠性定理满足这个句子，再由完备性定理。 -/
theorem zfc_of_zfdc {φ : SetTheorySentence} (h : insert dc 𝗭𝗙 ⊢ φ) : 𝗭𝗙𝗖 ⊢ φ :=
  SetTheory.complete _ _ fun (V : Type) _ _ _ => by
    refine models_of_provable ⟨fun ψ hψ => ?_⟩ h
    rcases hψ with rfl | hψ
    · exact models_dc
    · exact Theory.models V 𝗭𝗙 hψ

/-- 定理 39.4（算术句子）：设第 27 章的保守性 `AC.Ch27.ConservativeArithmetic` 成立。对每个有界公式 `ψ`，
句子 `arithSentence ψ` 在 ZF、ZF 加依赖选择公理、ZFC 中可证是三条等价的命题。 -/
theorem arith_zf_iff_zfdc_iff_zfc (hC : Ch27.ConservativeArithmetic)
    (ψ : SetTheorySemisentence 3) (hψ : ℬ[∈, ℒₛₑₜ].Closure ψ) :
    (𝗭𝗙 ⊢ Ch27.arithSentence ψ ↔ insert dc 𝗭𝗙 ⊢ Ch27.arithSentence ψ) ∧
      (insert dc 𝗭𝗙 ⊢ Ch27.arithSentence ψ ↔ 𝗭𝗙𝗖 ⊢ Ch27.arithSentence ψ) := by
  have h3 := Ch36.zfc_conservative_of_conservativeArithmetic hC ψ hψ
  exact ⟨⟨zfdc_of_zf, fun h => h3 (zfc_of_zfdc h)⟩, ⟨zfc_of_zfdc, fun h => zfdc_of_zf (h3 h)⟩⟩

/-- 定理 39.4（`Σ¹₂`、`Π¹₂` 句子）：设第 27 章的保守性 `AC.Ch27.ConservativeSigma12` 成立。对每个有界公式 `ψ`，
句子 `sigma12Sentence k m ψ` 和 `pi12Sentence k m ψ` 各自在 ZF、ZF 加依赖选择公理、ZFC 中可证是三条等价的
命题。由 ZFC 回到 ZF：ZFC 证明的句子 ZFC 加 `gch` 也证明，再用假设。 -/
theorem sigma12_zf_iff_zfdc_iff_zfc (hC : Ch27.ConservativeSigma12) (k m : ℕ)
    (ψ : SetTheorySemisentence (3 + k + m)) (hψ : ℬ[∈, ℒₛₑₜ].Closure ψ) :
    ∀ σ ∈ ({Ch27.sigma12Sentence k m ψ, Ch27.pi12Sentence k m ψ} : Set SetTheorySentence),
      (𝗭𝗙 ⊢ σ ↔ insert dc 𝗭𝗙 ⊢ σ) ∧ (insert dc 𝗭𝗙 ⊢ σ ↔ 𝗭𝗙𝗖 ⊢ σ) := by
  intro σ hσ
  have hs : Ch27.IsSigma12OrPi12Sentence σ := by
    rcases hσ with rfl | rfl
    · exact ⟨k, m, ψ, hψ, Or.inl rfl⟩
    · exact ⟨k, m, ψ, hψ, Or.inr rfl⟩
  have h3 : 𝗭𝗙𝗖 ⊢ σ → 𝗭𝗙 ⊢ σ := fun h =>
    hC σ hs (Entailment.Axiomatized.weakening (Set.subset_insert _ _) h)
  exact ⟨⟨zfdc_of_zf, fun h => h3 (zfc_of_zfdc h)⟩, ⟨zfc_of_zfdc, fun h => zfdc_of_zf (h3 h)⟩⟩

end AC.Ch39
