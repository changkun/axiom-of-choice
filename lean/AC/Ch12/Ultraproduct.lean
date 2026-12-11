import Mathlib.ModelTheory.Ultraproducts
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.Order.Filter.Finite
import AC.Defs

/-!
# 超积与 Łoś 定理（第 12 章 12.2、12.3 节）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

一阶逻辑用 Mathlib 的 `FirstOrder.Language`：语言 `L` 的 `n` 元函数符号和关系符号是
`L.Functions n`、`L.Relations n`，常元是 `0` 元函数符号；`L.Structure M` 给出解释；
`L.Formula β` 是自由变元以 `β` 为下标的公式，`φ.Realize v` 是 `M ⊨ φ[v]`。等号是逻辑符号，
总解释为相等。

* 定义 12.2：超积是 Mathlib 的 `(𝓤 : Filter I).Product M`，即乘积 `∀ i, M i` 按
  `f ∼ g ⟺ {i | f i = g i} ∈ 𝓤` 作商；`relMap_ultraproduct`、`funMap_ultraproduct` 说明符号的
  解释与定义 12.2 相同。
* 命题 12.1：照正文证明。
* 定理 12.3、12.4、推论 12.1：Łoś 定理先在条件 `WitnessProperty 𝓤 M` 之下证明：
  `boundedFormula_realize_of_witness` 对公式的构造归纳，`realize_formula_of_witness` 是它对公式的情形。这个条件就是正文证明中存在量词一步所作的选取：
  `W i` 在 `𝓤` 的一个成员上非空时，有 `g ∈ ∏ M i` 使 `{i | g i ∈ W i} ∈ 𝓤`。
  它由选择公理得到（`witnessProperty_of_ac`），指标集是 `ℕ` 时由可数选择公理得到
  （`witnessProperty_of_countableChoice`）。Mathlib 的公式以 `⊥`、等式、关系、`→`、`∀` 为基本
  构造，所以选取出现在 `∀` 的一步：为使公式不成立的指标取反例，这与正文 `∃` 的一步对偶。
  证明的其余部分与 Mathlib 的 `FirstOrder.Language.Ultraproduct.boundedFormula_realize_cast`
  相同，那里的反例用 `Classical.epsilon` 取出，这里换成条件给出的 `g`。
-/

namespace AC.Ch12

universe u v w x

open Filter FirstOrder FirstOrder.Language Structure

section Ultraproduct

variable {L : Language.{v, w}} {I : Type u} (𝓤 : Ultrafilter I) {M : I → Type x}
  [∀ i, L.Structure (M i)]

/-! ### 定义 12.2 与命题 12.1 -/

/-- 定义 12.2：超积中关系符号 `R` 的解释：`R([f₁], …, [fₙ])` 当且仅当
`{i | (f₁ i, …, fₙ i) ∈ R^{M i}} ∈ 𝓤`。 -/
theorem relMap_ultraproduct {n : ℕ} (R : L.Relations n) (f : Fin n → ∀ i, M i) :
    RelMap R (fun k => (f k : (𝓤 : Filter I).Product M)) ↔
      {i | RelMap R (fun k => f k i)} ∈ 𝓤 :=
  relMap_quotient_mk' (s := (𝓤 : Filter I).productSetoid M) R f

/-- 定义 12.2：超积中函数符号 `F` 的解释：`F([f₁], …, [fₙ]) = [g]`，
`g i = F^{M i}(f₁ i, …, fₙ i)`。引用 Mathlib 的 `Ultraproduct.funMap_cast`。 -/
theorem funMap_ultraproduct {n : ℕ} (F : L.Functions n) (f : Fin n → ∀ i, M i) :
    funMap F (fun k => (f k : (𝓤 : Filter I).Product M)) =
      ((fun i => funMap F fun k => f k i : ∀ i, M i) : (𝓤 : Filter I).Product M) :=
  Ultraproduct.funMap_cast F f

omit [∀ i, L.Structure (M i)] in
/-- 命题 12.1 前半：`f ∼ g ⟺ {i | f i = g i} ∈ 𝓤` 是乘积上的等价关系。 -/
theorem equivalence_ultraproduct :
    Equivalence (fun f g : ∀ i, M i => {i | f i = g i} ∈ 𝓤) := by
  refine ⟨fun f => ?_, fun {f g} h => ?_, fun {f g h} h₁ h₂ => ?_⟩
  · -- `{i | f i = f i} = I ∈ 𝓤`。
    exact univ_mem' fun i => rfl
  · -- 对称性由定义直接看出。
    exact mem_of_superset h fun i hi => (show f i = g i from hi).symm
  · -- `{i | f i = h i}` 包含 `{i | f i = g i} ∩ {i | g i = h i}`。
    exact mem_of_superset (inter_mem h₁ h₂) fun i hi => hi.1.trans hi.2

omit [∀ i, L.Structure (M i)] in
/-- 命题 12.1 的证明：`fₖ ∼ gₖ`（`k = 1, …, n`）时，`D = ⋂ₖ {i | fₖ i = gₖ i} ∈ 𝓤`。 -/
theorem iInter_eq_mem {n : ℕ} {f g : Fin n → ∀ i, M i}
    (hfg : ∀ k, {i | f k i = g k i} ∈ 𝓤) : {i | ∀ k, f k i = g k i} ∈ 𝓤 := by
  have : {i | ∀ k, f k i = g k i} = ⋂ k, {i | f k i = g k i} := by
    ext i
    simp
  rw [this]
  exact iInter_mem.2 hfg

/-- 命题 12.1 后半：超积中关系和函数的解释与等价类中代表元的取法无关。 -/
theorem ultraproduct_wellDefined {n : ℕ} (f g : Fin n → ∀ i, M i)
    (hfg : ∀ k, {i | f k i = g k i} ∈ 𝓤) :
    (∀ R : L.Relations n,
        {i | RelMap R (fun k => f k i)} ∈ 𝓤 ↔ {i | RelMap R (fun k => g k i)} ∈ 𝓤) ∧
      ∀ F : L.Functions n,
        {i | funMap F (fun k => f k i) = funMap F (fun k => g k i)} ∈ 𝓤 := by
  -- 在 `D` 中的每个指标处两组值相同。
  have hD := iInter_eq_mem 𝓤 hfg
  have hval : ∀ i ∈ {i | ∀ k, f k i = g k i}, (fun k => f k i) = fun k => g k i :=
    fun i hi => funext hi
  refine ⟨fun R => ⟨fun hA => ?_, fun hB => ?_⟩, fun F => ?_⟩
  · -- `B` 包含 `A ∩ D ∈ 𝓤`。
    refine mem_of_superset (inter_mem hA hD) fun i hi => ?_
    show RelMap R (fun k => g k i)
    rw [← hval i hi.2]
    exact hi.1
  · -- 反过来也一样。
    refine mem_of_superset (inter_mem hB hD) fun i hi => ?_
    show RelMap R (fun k => f k i)
    rw [hval i hi.2]
    exact hi.1
  · -- 两个函数在 `D` 上取值相同。
    exact mem_of_superset hD fun i hi => by
      show funMap F (fun k => f k i) = funMap F (fun k => g k i)
      rw [hval i hi]

/-! ### Łoś 定理 -/

/-- 定理 12.3 的证明中唯一用到选择的一步：对每一族 `W i ⊆ M i`，如果使 `W i` 非空的 `i`
组成 `𝓤` 的成员，那么有 `g ∈ ∏ M i` 使 `{i | g i ∈ W i} ∈ 𝓤`。 -/
def WitnessProperty (𝓤 : Ultrafilter I) (M : I → Type x) : Prop :=
  ∀ W : ∀ i, Set (M i), {i | (W i).Nonempty} ∈ 𝓤 → ∃ g : ∀ i, M i, {i | g i ∈ W i} ∈ 𝓤

variable {𝓤}

/-- 定理 12.3 的证明：在条件 `WitnessProperty 𝓤 M` 之下对公式的构造归纳。公式可以有约束变元
`v` 和自由变元 `x`。 -/
theorem boundedFormula_realize_of_witness (hW : WitnessProperty 𝓤 M) {β : Type*} {n : ℕ}
    (φ : L.BoundedFormula β n) (x : β → ∀ i, M i) (v : Fin n → ∀ i, M i) :
    φ.Realize (fun b : β => (x b : (𝓤 : Filter I).Product M))
        (fun k => (v k : (𝓤 : Filter I).Product M)) ↔
      ∀ᶠ i : I in (𝓤 : Filter I), φ.Realize (fun b : β => x b i) fun k => v k i := by
  induction φ with
  | falsum => simp only [BoundedFormula.Realize, eventually_const]
  | equal =>
    -- 原子公式 `t₁ = t₂`：项的值逐项计算（Mathlib 的 `Ultraproduct.term_realize_cast`），
    -- 两个等价类相等当且仅当代表元在 `𝓤` 的一个成员上相同。
    have h2 : ∀ a : I, (Sum.elim (fun b : β => x b a) fun k => v k a) =
        fun k => Sum.elim x v k a :=
      fun a => funext fun k => Sum.casesOn k (fun _ => rfl) fun _ => rfl
    simp only [BoundedFormula.Realize, h2]
    erw [(Sum.comp_elim ((↑) : (∀ a, M a) → (𝓤 : Filter I).Product M) x v).symm,
      Ultraproduct.term_realize_cast, Ultraproduct.term_realize_cast]
    exact Quotient.eq''
  | rel =>
    -- 原子公式 `R(t₁, …, tₘ)`：由定义 12.2 中 `R` 的解释。
    have h2 : ∀ a : I, (Sum.elim (fun b : β => x b a) fun k => v k a) =
        fun k => Sum.elim x v k a :=
      fun a => funext fun k => Sum.casesOn k (fun _ => rfl) fun _ => rfl
    simp only [BoundedFormula.Realize, h2]
    erw [(Sum.comp_elim ((↑) : (∀ a, M a) → (𝓤 : Filter I).Product M) x v).symm]
    conv_lhs => enter [2, i]; erw [Ultraproduct.term_realize_cast]
    apply relMap_quotient_mk'
  | imp _ _ ih ih' =>
    -- `φ → ψ`：超滤子中 `{i | φ → ψ} ∈ 𝓤` 当且仅当 `S_φ ∈ 𝓤` 推出 `S_ψ ∈ 𝓤`。
    simp only [BoundedFormula.Realize, ih v, ih' v]
    rw [Ultrafilter.eventually_imp]
  | @all k φ ih =>
    -- `∀ y φ`：等价类取遍超积的元素，代表元 `m` 取遍乘积。
    simp only [BoundedFormula.Realize]
    apply Iff.trans (b := ∀ m : ∀ a : I, M a,
      φ.Realize (fun b : β => (x b : (𝓤 : Filter I).Product M))
        (Fin.snoc (((↑) : (∀ a, M a) → (𝓤 : Filter I).Product M) ∘ v)
          (m : (𝓤 : Filter I).Product M)))
    · exact Quotient.forall
    have h' : ∀ (m : ∀ a, M a) (a : I),
        (fun i : Fin (k + 1) => (Fin.snoc v m : _ → ∀ a, M a) i a) =
          Fin.snoc (fun i : Fin k => v i a) (m a) := by
      refine fun m a => funext (Fin.reverseInduction ?_ fun i _ => ?_)
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
    simp only [← Fin.comp_snoc]
    simp only [Function.comp_def, ih, h']
    refine ⟨fun h => ?_, fun h m => ?_⟩
    · -- 设对每个 `m`，`{i | M i ⊨ φ[m i]} ∈ 𝓤`，而 `{i | M i ⊨ ∀ y φ}` 不属于 `𝓤`。
      -- 则使 `φ` 有反例的 `i` 组成 `𝓤` 的成员，`W i` 是 `M i` 中的反例。
      by_contra hn
      have hB : {i | ({c : M i | ¬ φ.Realize (fun b : β => x b i)
          (Fin.snoc (fun j : Fin k => v j i) c)} : Set (M i)).Nonempty} ∈ 𝓤 := by
        refine mem_of_superset (Ultrafilter.compl_mem_iff_notMem.2 hn) fun i hi => ?_
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hi
        exact hi
      -- 由条件，有 `g` 在 `𝓤` 的一个成员上处处取反例。这是唯一用到选择的一步。
      obtain ⟨g, hg⟩ := hW _ hB
      -- 而 `{i | M i ⊨ φ[g i]} ∈ 𝓤`，两个成员不交，矛盾。
      have h₀ := inter_mem (h g) hg
      exact Ultrafilter.empty_notMem
        (mem_of_superset h₀ fun i hi => absurd hi.1 hi.2)
    · -- 反方向：`{i | M i ⊨ ∀ y φ}` 包含于每个 `{i | M i ⊨ φ[m i]}`。
      rw [Filter.eventually_iff] at *
      exact Filter.mem_of_superset h fun a ha => ha (m a)

/-- 定理 12.3 的证明：在条件 `WitnessProperty 𝓤 M` 之下的 Łoś 定理，公式的自由变元以 `β` 为下标。 -/
theorem realize_formula_of_witness (hW : WitnessProperty 𝓤 M) {β : Type*} (φ : L.Formula β)
    (x : β → ∀ i, M i) :
    (φ.Realize fun b => (x b : (𝓤 : Filter I).Product M)) ↔
      ∀ᶠ i : I in (𝓤 : Filter I), φ.Realize fun b => x b i := by
  simp_rw [Formula.Realize, ← boundedFormula_realize_of_witness hW φ x, iff_eq_eq]
  exact congr rfl (Subsingleton.elim _ _)

/-- 定理 12.3 的证明：在条件 `WitnessProperty 𝓤 M` 之下，句子在超积中成立当且仅当
使它成立的指标组成 `𝓤` 的成员。 -/
theorem sentence_realize_of_witness (hW : WitnessProperty 𝓤 M) (φ : L.Sentence) :
    (𝓤 : Filter I).Product M ⊨ φ ↔ {i | M i ⊨ φ} ∈ 𝓤 := by
  change _ ↔ ∀ᶠ i in (𝓤 : Filter I), M i ⊨ φ
  simp_rw [Sentence.Realize]
  rw [← realize_formula_of_witness hW φ, iff_eq_eq]
  exact congr rfl (Subsingleton.elim _ _)

end Ultraproduct

/-! ### 选取：由选择公理和可数选择公理得到 `WitnessProperty` -/

/-- 定理 12.3、12.4 的证明：`Σ i, M i` 中形如 `(i, c)` 的元素 `p`，第二个分量回到 `M i` 就是 `c`。 -/
theorem cast_snd_eq {I : Type x} {M : I → Type u} {i : I} {c : M i} {p : Σ j, M j}
    (hp : (⟨i, c⟩ : Σ j, M j) = p) (h : p.1 = i) : cast (congrArg M h) p.2 = c := by
  subst hp
  rfl

/-- 定理 12.3、12.4 的证明：从 `Σ i, M i` 中的选择函数得到 `WitnessProperty`。`f i` 是
`(i, c)` 的形式，`c` 在 `i ∈ B` 时属于 `W i`；令 `g i = c`。 -/
theorem witness_of_sigma {I : Type x} {M : I → Type u} (W : ∀ i, Set (M i)) (B : Set I)
    (f : I → Σ j, M j) (hf : ∀ i, f i ∈ Sigma.mk i '' {c | i ∈ B → c ∈ W i}) :
    ∃ g : ∀ i, M i, ∀ i ∈ B, g i ∈ W i := by
  have hfst : ∀ i, (f i).1 = i := fun i => by
    obtain ⟨c, -, hc⟩ := hf i
    rw [← hc]
  refine ⟨fun i => cast (congrArg M (hfst i)) (f i).2, fun i hi => ?_⟩
  obtain ⟨c, hc, hci⟩ := hf i
  show cast (congrArg M (hfst i)) (f i).2 ∈ W i
  rw [cast_snd_eq hci (hfst i)]
  exact hc hi

/-- 定理 12.3 的证明：由选择公理，乘积非空时 `WitnessProperty 𝓤 M` 成立。`W i` 放进同一个类型
`Σ i, M i`；`B` 之外的指标处取整个 `M i`，它由乘积非空而非空。 -/
theorem witnessProperty_of_ac (hAC : AxiomOfChoice.{u}) {I : Type u} (𝓤 : Ultrafilter I)
    (M : I → Type u) (hP : Nonempty (∀ i, M i)) : WitnessProperty 𝓤 M := by
  intro W hB
  obtain ⟨h⟩ := hP
  set B := {i | (W i).Nonempty}
  -- `S i = {(i, c) | i ∈ B → c ∈ W i}` 非空：`i ∈ B` 时取 `W i` 的元素，否则取 `h i`。
  have hS : ∀ i, (Sigma.mk i '' {c : M i | i ∈ B → c ∈ W i}).Nonempty := by
    intro i
    by_cases hi : i ∈ B
    · obtain ⟨c, hc⟩ := hi
      exact ⟨⟨i, c⟩, c, fun _ => hc, rfl⟩
    · exact ⟨⟨i, h i⟩, h i, fun h' => absurd h' hi, rfl⟩
  -- 由选择公理，`(S i)` 有选择函数。这是唯一用到假设的一步。
  obtain ⟨f, hf⟩ := hAC _ hS
  obtain ⟨g, hg⟩ := witness_of_sigma W B f hf
  exact ⟨g, mem_of_superset hB fun i hi => hg i hi⟩

/-- 定理 12.4 的证明：由可数选择公理，指标集是 `ℕ` 并且乘积非空时 `WitnessProperty 𝓤 M` 成立。 -/
theorem witnessProperty_of_countableChoice (hCC : CountableChoice.{u}) (𝓤 : Ultrafilter ℕ)
    (M : ℕ → Type u) (hP : Nonempty (∀ n, M n)) : WitnessProperty 𝓤 M := by
  intro W hB
  obtain ⟨h⟩ := hP
  set B := {n | (W n).Nonempty}
  have hS : ∀ n, (Sigma.mk n '' {c : M n | n ∈ B → c ∈ W n}).Nonempty := by
    intro n
    by_cases hn : n ∈ B
    · obtain ⟨c, hc⟩ := hn
      exact ⟨⟨n, c⟩, c, fun _ => hc, rfl⟩
    · exact ⟨⟨n, h n⟩, h n, fun h' => absurd h' hn, rfl⟩
  -- 由可数选择公理，这一列非空集合有选择函数。这是唯一用到假设的一步。
  obtain ⟨f, hf⟩ := hCC _ hS
  obtain ⟨g, hg⟩ := witness_of_sigma W B f hf
  exact ⟨g, mem_of_superset hB fun n hn => hg n hn⟩

/-! ### 定理 12.3、定理 12.4 与推论 12.1 -/

/-- 定理 12.3（Łoś 定理）：设 `𝓤` 是 `I` 上的超滤子，`(M i)` 是一族 `L` 结构，乘积非空。
则对公式 `φ(x₁, …, xₙ)` 和 `f₁, …, fₙ ∈ ∏ M i`，`N ⊨ φ[[f₁], …, [fₙ]]` 当且仅当
`{i | M i ⊨ φ[f₁ i, …, fₙ i]} ∈ 𝓤`。选择公理是显式假设。 -/
theorem los (hAC : AxiomOfChoice.{u}) {L : Language.{v, w}} {I : Type u} (𝓤 : Ultrafilter I)
    (M : I → Type u) [∀ i, L.Structure (M i)] (hP : Nonempty (∀ i, M i)) {n : ℕ}
    (φ : L.Formula (Fin n)) (f : Fin n → ∀ i, M i) :
    (φ.Realize fun k => (f k : (𝓤 : Filter I).Product M)) ↔
      {i | φ.Realize fun k => f k i} ∈ 𝓤 :=
  realize_formula_of_witness (witnessProperty_of_ac hAC 𝓤 M hP) φ f

/-- 定理 12.3 的"特别地"：一个句子在超积中成立，当且仅当使它在 `M i` 中成立的 `i` 组成
`𝓤` 的成员。 -/
theorem los_sentence (hAC : AxiomOfChoice.{u}) {L : Language.{v, w}} {I : Type u}
    (𝓤 : Ultrafilter I) (M : I → Type u) [∀ i, L.Structure (M i)] (hP : Nonempty (∀ i, M i))
    (φ : L.Sentence) : (𝓤 : Filter I).Product M ⊨ φ ↔ {i | M i ⊨ φ} ∈ 𝓤 :=
  sentence_realize_of_witness (witnessProperty_of_ac hAC 𝓤 M hP) φ

/-- 定理 12.4（Łoś 定理，可数指标集）：指标集是 `ℕ` 时，可数选择公理推出 Łoś 定理。 -/
theorem los_nat (hCC : CountableChoice.{u}) {L : Language.{v, w}} (𝓤 : Ultrafilter ℕ)
    (M : ℕ → Type u) [∀ n, L.Structure (M n)] (hP : Nonempty (∀ n, M n)) {k : ℕ}
    (φ : L.Formula (Fin k)) (f : Fin k → ∀ n, M n) :
    (φ.Realize fun j => (f j : (𝓤 : Filter ℕ).Product M)) ↔
      {n | φ.Realize fun j => f j n} ∈ 𝓤 :=
  realize_formula_of_witness (witnessProperty_of_countableChoice hCC 𝓤 M hP) φ f

/-- 推论 12.1 的证明：在条件 `WitnessProperty` 之下，对角映射 `a ↦ [c_a]` 是初等嵌入。 -/
theorem diagonal_of_witness {L : Language.{v, w}} {I : Type u} {𝓤 : Ultrafilter I} {M : Type x}
    [L.Structure M] (hW : WitnessProperty 𝓤 fun _ : I => M) :
    ∃ j : M ↪ₑ[L] (𝓤 : Filter I).Product (fun _ : I => M),
      (∀ a, j a = ((fun _ : I => a : I → M) : (𝓤 : Filter I).Product fun _ : I => M)) ∧
      L.ElementarilyEquivalent M ((𝓤 : Filter I).Product fun _ : I => M) := by
  -- `{i | M ⊨ φ[a₁, …, aₙ]}` 在 `M ⊨ φ[a₁, …, aₙ]` 时是 `I`，否则是 `∅`；由 Łoś 定理即得。
  let j : M ↪ₑ[L] (𝓤 : Filter I).Product (fun _ : I => M) :=
    ⟨fun a => ((fun _ : I => a : I → M) : (𝓤 : Filter I).Product fun _ : I => M),
      fun n φ a => by
        have := realize_formula_of_witness hW φ (fun k (_ : I) => a k)
        exact this.trans eventually_const⟩
  exact ⟨j, fun _ => rfl, j.elementarilyEquivalent⟩

/-- 推论 12.1：设 `M` 是 `L` 结构，`𝓤` 是 `I` 上的超滤子。则对角映射 `a ↦ [c_a]` 是从 `M` 到
超幂 `M^I/𝓤` 的初等嵌入；特别地，`M ≡ M^I/𝓤`。选择公理是显式假设。 -/
theorem diagonal_elementary (hAC : AxiomOfChoice.{u}) {L : Language.{v, w}} {I : Type u}
    (𝓤 : Ultrafilter I) (M : Type u) [L.Structure M] [Nonempty M] :
    ∃ j : M ↪ₑ[L] (𝓤 : Filter I).Product (fun _ : I => M),
      (∀ a, j a = ((fun _ : I => a : I → M) : (𝓤 : Filter I).Product fun _ : I => M)) ∧
      L.ElementarilyEquivalent M ((𝓤 : Filter I).Product fun _ : I => M) := by
  -- 超幂的乘积非空：常函数属于它。
  obtain ⟨a⟩ := ‹Nonempty M›
  exact diagonal_of_witness (witnessProperty_of_ac hAC 𝓤 _ ⟨fun _ => a⟩)

/-- 推论 12.1 之后：`I = ℕ` 时，同样的证明用定理 12.4，只需要可数选择公理。 -/
theorem diagonal_elementary_nat (hCC : CountableChoice.{u}) {L : Language.{v, w}}
    (𝓤 : Ultrafilter ℕ) (M : Type u) [L.Structure M] [Nonempty M] :
    ∃ j : M ↪ₑ[L] (𝓤 : Filter ℕ).Product (fun _ : ℕ => M),
      (∀ a, j a = ((fun _ : ℕ => a : ℕ → M) : (𝓤 : Filter ℕ).Product fun _ : ℕ => M)) ∧
      L.ElementarilyEquivalent M ((𝓤 : Filter ℕ).Product fun _ : ℕ => M) := by
  obtain ⟨a⟩ := ‹Nonempty M›
  exact diagonal_of_witness (witnessProperty_of_countableChoice hCC 𝓤 _ ⟨fun _ => a⟩)

end AC.Ch12
