import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Embedding.Set
import AC.Ch21.Formulations

/-!
# 广义连续统假设推出选择公理（引理 21.2、21.3，定理 21.4、21.5）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，所以这里 Lean
没有检查选择公理的使用。

写法与 `AC.Ch21.Formulations` 相同。`{0,1}` 写成 `Fin 2`；`A × {0} ∪ B × {1}` 写成不交并 `A ⊕ B`。
Hartogs 数 `ℵ(N)` 是第 5 章的 `AC.Ch05.hartogs N`，作为集合写成 `Set.Iio (hartogs N)`；与 `N` 同在
一层的集合 `H` 写成 `(hartogs N).ToType`。

* `NoIntermediate X`：`X` 与 `𝒫(X)` 之间没有中间大小的集合。`GCH` 对每个无穷集要求这一点。
* 引理 21.2、引理 21.3、定理 21.4、定理 21.5：按正文的论证。`exists_embedding_of_noIntermediate`
  是定理 21.5 证明的第三步，定理 21.4 的证明也是这一步。
-/

namespace AC.Ch21

open Ordinal AC.Sec05

universe u v

/-! ## 广义连续统假设 -/

/-- 21.4 节：`X` 与 `𝒫(X)` 之间没有中间大小的集合，即不存在集合 `Y` 使 `|X| < |Y| < |𝒫(X)|`。 -/
def NoIntermediate (X : Type u) : Prop :=
  ¬ ∃ Y : Type u, (Nonempty (X ↪ Y) ∧ ¬ Nonempty (X ≃ Y)) ∧
    (Nonempty (Y ↪ Set X) ∧ ¬ Nonempty (Y ≃ Set X))

/-- 21.4 节：广义连续统假设 `GCH`，对每个无穷集 `X`，不存在集合 `Y` 使 `|X| < |Y| < |𝒫(X)|`。 -/
def GCH : Prop := ∀ X : Type u, Infinite X → NoIntermediate X

/-! ## 引理 21.2 -/

/-- 引理 21.2 的证明：`(S, T) ↦ S × {0} ∪ T × {1}` 是从 `𝒫(A) × 𝒫(A)` 到 `𝒫(A × {0,1})` 的双射。 -/
def setProdEquiv (A : Type u) : Set A × Set A ≃ Set (A × Fin 2) where
  toFun p := {q | (q.2 = 0 ∧ q.1 ∈ p.1) ∨ (q.2 = 1 ∧ q.1 ∈ p.2)}
  invFun U := ({a | (a, 0) ∈ U}, {a | (a, 1) ∈ U})
  left_inv p := by ext a <;> simp
  right_inv U := by
    ext ⟨a, i⟩
    fin_cases i <;> simp

/-- 引理 21.2 第 1 条：设 `A` 非空，`A × {0,1} ≈ A`。则 `𝒫(A) × 𝒫(A) ≈ 𝒫(A)`，
`𝒫(A) × {0,1} ≈ 𝒫(A)`。 -/
theorem set_prod_equiv {A : Type u} [Nonempty A] (h : Nonempty (A × Fin 2 ≃ A)) :
    Nonempty (Set A × Set A ≃ Set A) ∧ Nonempty (Set A × Fin 2 ≃ Set A) := by
  obtain ⟨e⟩ := h
  -- 双射 `e : A × {0,1} → A` 给出双射 `U ↦ e[U]`。
  let e2 : Set A × Set A ≃ Set A := (setProdEquiv A).trans (Equiv.setCongr e)
  refine ⟨⟨e2⟩, ?_⟩
  -- `(S, i) ↦ (S, ∅)` 或 `(S, A)`：`A` 非空，所以 `∅ ≠ A`，这是单射。
  have hne : (∅ : Set A) ≠ Set.univ := Set.empty_ne_univ
  let j : Set A × Fin 2 ↪ Set A × Set A :=
    ⟨fun p => (p.1, if p.2 = 0 then ∅ else Set.univ), by
      rintro ⟨S, i⟩ ⟨T, k⟩ hST
      simp only [Prod.mk.injEq] at hST
      obtain ⟨rfl, hik⟩ := hST
      fin_cases i <;> fin_cases k <;> simp_all⟩
  -- 由定理 0.5.8（Cantor–Bernstein）得第二个等势。
  exact Function.Embedding.antisymm (j.trans e2.toEmbedding)
    ⟨fun S => (S, 0), fun S T h => congrArg Prod.fst h⟩

/-- 引理 21.2 第 2 条：设 `A × {0,1} ≈ A`，`A × {0} ∪ B × {1} ≈ 𝒫(A)`。则 `|𝒫(A)| ≤ |B|`。
正文假设 `A` 非空，证明没有用到这一点，这里不写这个假设。 -/
theorem set_embedding_of_sum_equiv {A : Type u} {B : Type v} (h : Nonempty (A × Fin 2 ≃ A))
    (hB : Nonempty (A ⊕ B ≃ Set A)) : Nonempty (Set A ↪ B) := by
  obtain ⟨e⟩ := h
  obtain ⟨g⟩ := hB
  -- `P₀ = A × {0}`，`P₁ = A × {1}`，`Q = B × {2}`；`P₀ ∪ Q` 写成 `A ⊕ B`，`inl a` 是 `(a, 0)`。
  -- 双射 `f : P₀ ∪ Q → 𝒫(P₀ ∪ P₁)`。
  let f : A ⊕ B ≃ Set (A × Fin 2) := g.trans (Equiv.setCongr e.symm)
  -- 对角线集合 `D` 和 `R_E = D ∪ E`。
  let D : Set A := {a | (a, 0) ∉ f (Sum.inl a)}
  let R : Set A → Set (A × Fin 2) := fun E => {q | (q.2 = 0 ∧ q.1 ∈ D) ∨ (q.2 = 1 ∧ q.1 ∈ E)}
  -- 对 `p ∈ P₀`，`p ∈ R_E` 当且仅当 `p ∉ f(p)`，所以 `R_E ≠ f(p)`。
  have hR : ∀ E (p : A), f (Sum.inl p) ≠ R E := by
    intro E p hp
    have key : (p, (0 : Fin 2)) ∈ R E ↔ (p, (0 : Fin 2)) ∉ f (Sum.inl p) := by
      simp [R, D]
    rw [hp] at key
    exact (iff_not_self key).elim
  -- 于是 `R_E` 在 `f` 下的原像属于 `Q`。
  have hright : ∀ E, (f.symm (R E)).isRight := by
    intro E
    cases hc : f.symm (R E) with
    | inl p =>
      exact absurd (by rw [← hc, Equiv.apply_symm_apply]) (hR E p)
    | inr b => rfl
  -- `R_E ∩ P₁ = E`，所以 `E ↦ f⁻¹(R_E)` 是从 `𝒫(P₁)` 到 `Q` 的单射。
  refine ⟨⟨fun E => (f.symm (R E)).getRight (hright E), fun E E' hEE' => ?_⟩⟩
  have h1 : f.symm (R E) = f.symm (R E') := by
    rw [← Sum.inr_getRight (f.symm (R E)) (hright E),
      ← Sum.inr_getRight (f.symm (R E')) (hright E')]
    exact congrArg Sum.inr hEE'
  have h2 : R E = R E' := f.symm.injective h1
  ext a
  have := congrArg (fun U => (a, (1 : Fin 2)) ∈ U) h2
  simpa [R] using this

/-! ## 定理 21.5 证明的第三步 -/

/-- 定理 21.5 证明的第三步（定理 21.4 的证明也是这一步）：设 `A` 非空，`A × {0,1} ≈ A`，`A` 与 `𝒫(A)`
之间没有中间大小的集合，`|H| ≤ |𝒫(A)|`。则 `|𝒫(A)| ≤ |H|`，或者 `|H| ≤ |A|`。 -/
theorem exists_embedding_of_noIntermediate {A H : Type u} [Nonempty A]
    (h2 : Nonempty (A × Fin 2 ≃ A)) (hgap : NoIntermediate A) (hH : Nonempty (H ↪ Set A)) :
    Nonempty (Set A ↪ H) ∨ Nonempty (H ↪ A) := by
  obtain ⟨g⟩ := hH
  obtain ⟨e⟩ := (set_prod_equiv h2).2
  -- `Y = A × {0} ∪ H × {1}`，写成 `A ⊕ H`。`A` 单射进 `Y`。
  have hAY : Nonempty (A ↪ A ⊕ H) := ⟨Function.Embedding.inl⟩
  -- `A` 和 `H` 都单射进 `𝒫(A)`，所以 `Y` 单射进 `𝒫(A) × {0,1} ≈ 𝒫(A)`（引理 21.2 第 1 条）。
  have hYP : Nonempty (A ⊕ H ↪ Set A) := by
    refine ⟨⟨fun y => e (Sum.elim (fun a => (({a} : Set A), (0 : Fin 2))) (fun x => (g x, 1)) y),
      ?_⟩⟩
    rintro (a | x) (b | z) hyz <;> simp only [Sum.elim_inl, Sum.elim_inr, EmbeddingLike.apply_eq_iff_eq,
      Prod.mk.injEq, Set.singleton_eq_singleton_iff] at hyz
    · rw [hyz.1]
    · exact absurd hyz.2 (by decide)
    · exact absurd hyz.2 (by decide)
    · rw [hyz.1]
  -- 由假设，`Y ≈ A` 或 `Y ≈ 𝒫(A)`。
  have hcase : Nonempty (A ≃ A ⊕ H) ∨ Nonempty (A ⊕ H ≃ Set A) := by
    by_contra hne
    rcases not_or.1 hne with ⟨h3, h4⟩
    exact hgap ⟨A ⊕ H, ⟨hAY, h3⟩, ⟨hYP, h4⟩⟩
  rcases hcase with ⟨⟨eY⟩⟩ | hY
  · -- `Y ≈ A`：`|H| ≤ |A|`。
    exact Or.inr ⟨Function.Embedding.inr.trans eY.symm.toEmbedding⟩
  · -- `Y ≈ 𝒫(A)`：由引理 21.2 第 2 条（`B = H`），`|𝒫(A)| ≤ |H|`。
    exact Or.inl (set_embedding_of_sum_equiv h2 hY)

/-! ## 引理 21.3 -/

/-- 引理 21.3 的证明：`R ⊆ N × N` 是它的定义域 `{a : (a, a) ∈ R}` 上序型为 `α` 的良序。良序按第 0.3 节
写成自反的形式：`R` 只联系定义域中的元素，并且有从定义域到 `α` 的双射 `e`，使 `(x, y) ∈ R` 当且仅当
`e x ≤ e y`。 -/
def IsWellOrderOfType {N : Type u} (R : Set (N × N)) (α : Ordinal.{u}) : Prop :=
  (∀ a b, (a, b) ∈ R → (a, a) ∈ R ∧ (b, b) ∈ R) ∧
    ∃ e : {a // (a, a) ∈ R} ≃ Set.Iio α, ∀ x y, (x.1, y.1) ∈ R ↔ e x ≤ e y

/-- 引理 21.3 的证明：一个良序集只与一个序数序同构，所以 `R` 的序型唯一。 -/
theorem IsWellOrderOfType.eq {N : Type u} {R : Set (N × N)} {α β : Ordinal.{u}}
    (hα : IsWellOrderOfType R α) (hβ : IsWellOrderOfType R β) : α = β := by
  obtain ⟨-, e, he⟩ := hα
  obtain ⟨-, e', he'⟩ := hβ
  -- `e' ∘ e⁻¹` 是从 `α` 到 `β` 的序同构。
  let f : Set.Iio α ≃o Set.Iio β :=
    { toEquiv := e.symm.trans e'
      map_rel_iff' := fun {x y} => by
        simp only [Equiv.trans_apply]
        rw [← he', he, Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
  have := f.toRelIsoLT.ordinalType_congr
  rw [type_lt_Iio, type_lt_Iio] at this
  exact Ordinal.lift_inj.1 this

/-- 引理 21.3 的证明：`α < ℵ(N)` 时有单射 `g : α → N`，`{(g(β), g(γ)) : β ≤ γ < α}` 是 `g[α]` 上序型为
`α` 的良序。 -/
theorem exists_isWellOrderOfType {N : Type u} {α : Ordinal.{u}} (g : Set.Iio α ↪ N) :
    ∃ R : Set (N × N), IsWellOrderOfType R α := by
  let R : Set (N × N) := {p | ∃ β γ : Set.Iio α, β ≤ γ ∧ g β = p.1 ∧ g γ = p.2}
  -- `β ↦ g(β)` 是从 `α` 到 `R` 的定义域的双射。
  let k : Set.Iio α → {a // (a, a) ∈ R} := fun β => ⟨g β, β, β, le_rfl, rfl, rfl⟩
  have hk : Function.Bijective k := by
    refine ⟨fun β γ h => g.injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨x, β, γ, -, hβ, -⟩
    exact ⟨β, Subtype.ext hβ⟩
  have hR : ∀ β γ : Set.Iio α, (g β, g γ) ∈ R ↔ β ≤ γ := by
    intro β γ
    constructor
    · rintro ⟨β', γ', h, h1, h2⟩
      rwa [← g.injective h1, ← g.injective h2]
    · intro h
      exact ⟨β, γ, h, rfl, rfl⟩
  refine ⟨R, ?_, (Equiv.ofBijective k hk).symm, ?_⟩
  · rintro a b ⟨β, γ, -, hβ, hγ⟩
    exact ⟨⟨β, β, le_rfl, hβ, hβ⟩, ⟨γ, γ, le_rfl, hγ, hγ⟩⟩
  · intro x y
    obtain ⟨β, rfl⟩ := hk.2 x
    obtain ⟨γ, rfl⟩ := hk.2 y
    rw [Equiv.ofBijective_symm_apply_apply, Equiv.ofBijective_symm_apply_apply]
    exact hR β γ

/-- 引理 21.3：对每个集合 `N`，`|ℵ(N)| ≤ |𝒫(𝒫(N × N))|`。单射把 `α < ℵ(N)` 送到 `W_α`，即 `N` 的子集上
序型为 `α` 的全体良序组成的集合。 -/
theorem hartogs_embedding (N : Type u) :
    Nonempty (Set.Iio (AC.Ch05.hartogs N) ↪ Set (Set (N × N))) := by
  refine ⟨⟨fun α => {R | IsWellOrderOfType R α.1}, ?_⟩⟩
  intro α β hαβ
  -- 由 Hartogs 数的定义（定理 5.12），有单射 `g : α → N`，所以 `W_α` 非空。
  obtain ⟨g⟩ := ((AC.Ch05.hartogs_spec N).1 α.1).1 α.2
  obtain ⟨R, hRα⟩ := exists_isWellOrderOfType g
  have hRβ : R ∈ (fun α : Set.Iio (AC.Ch05.hartogs N) => {R | IsWellOrderOfType R α.1}) α := hRα
  rw [hαβ] at hRβ
  -- `α ≠ β` 时 `W_α ∩ W_β = ∅`。
  exact Subtype.ext (hRα.eq hRβ)

/-- 引理 21.3 的另一种写法，供定理 21.4、21.5 使用：`ℵ(N)` 换成与 `N` 同在一层的 `(hartogs N).ToType`。 -/
theorem hartogs_toType_embedding (N : Type u) :
    Nonempty ((AC.Ch05.hartogs N).ToType ↪ Set (Set (N × N))) := by
  obtain ⟨w⟩ := hartogs_embedding N
  exact ⟨ToType.mk.symm.toEquiv.toEmbedding.trans w⟩

/-! ## 定理 21.4 -/

/-- 定理 21.4 和 21.5 的证明所用：`a ↦ {a}` 是从 `X` 到 `𝒫(X)` 的单射。 -/
def singletonEmbedding (X : Type u) : X ↪ Set X := ⟨fun a => {a}, Set.singleton_injective⟩

/-- 定理 21.4 的证明：由例 21.1，`ℝ × {0,1}` 单射进 `ℝ × ℝ ≈ ℝ`，由定理 0.5.8，`ℝ × {0,1} ≈ ℝ`。 -/
theorem real_prod_fin_two_equiv : Nonempty (ℝ × Fin 2 ≃ ℝ) := by
  obtain ⟨p⟩ := real_prod_equiv
  exact Function.Embedding.antisymm
    ((Function.Embedding.prodMap (Function.Embedding.refl ℝ)
      ⟨fun i : Fin 2 => (i : ℝ), fun i k h => Fin.ext (by simpa using h)⟩).trans p.toEmbedding)
    ⟨fun x => (x, 0), fun x y h => congrArg Prod.fst h⟩

/-- 定理 21.4：设 `CH` 成立，并且不存在集合 `Y` 使 `|ℝ| < |Y| < |𝒫(ℝ)|`。则 `ℝ ≈ ω₁`。 -/
theorem realEquivOmegaOne_of_noIntermediate (hCH : ContinuumHypothesis)
    (hR : NoIntermediate ℝ) : RealEquivOmegaOne := by
  -- `ℕ × ℕ ≈ ℕ`，`𝒫(ℕ) ≈ ℝ`，所以 `𝒫(𝒫(ℕ × ℕ)) ≈ 𝒫(ℝ)`。
  obtain ⟨eR⟩ := real_equiv_set_nat
  let eP : Set (Set (ℕ × ℕ)) ≃ Set ℝ := Equiv.setCongr ((Equiv.setCongr Nat.pairEquiv).trans eR.symm)
  -- 由引理 21.3，`|ω₁| ≤ |𝒫(ℝ)|`；`ω₁ = ℵ(ℕ)` 取同一层的 `ω₁.ToType`。
  obtain ⟨w⟩ := hartogs_toType_embedding ℕ
  rw [hartogs_nat] at w
  -- `ℝ × {0,1} ≈ ℝ`。
  have h2 := real_prod_fin_two_equiv
  -- `Y = ℝ × {0} ∪ ω₁ × {1}`：`Y ≈ ℝ` 或 `Y ≈ 𝒫(ℝ)`。
  rcases exists_embedding_of_noIntermediate h2 hR ⟨w.trans eP.toEmbedding⟩ with ⟨⟨k⟩⟩ | ⟨⟨k⟩⟩
  · -- `|𝒫(ℝ)| ≤ |ω₁|`，于是 `|ℝ| ≤ |ω₁|`，由定理 21.2 第 2 条，`ℝ ≈ ω₁`。
    exact realEquivOmegaOne_of_embedding
      ⟨(singletonEmbedding ℝ).trans (k.trans omegaOneToType.symm.toEmbedding)⟩
  · -- `|ω₁| ≤ |ℝ|`，由 `CH` 和定理 21.2 第 4 条，`ℝ ≈ ω₁`。
    exact realEquivOmegaOne_of_ch_of_embedding hCH ⟨omegaOneToType.toEmbedding.trans k⟩

/-! ## 定理 21.5 -/

/-- 定理 21.5 的证明：`X` 单射进良序集 `H`，就沿单射继承一个良序。 -/
theorem wellOrderable_of_embedding {X : Type u} {o : Ordinal.{u}} (f : X ↪ o.ToType) :
    ∃ r : X → X → Prop, IsWellOrder X r :=
  have : IsWellOrder o.ToType (· < ·) := isWellOrder_lt
  ⟨_, AC.Ch03.isWellOrder_of_injective (· < ·) f f.injective⟩

/-- 定理 21.5 的证明：对给定的集合 `X`，令 `M = X × ℕ`。只要 `M`、`𝒫(M)`、`𝒫(𝒫(M))` 三处没有
中间大小的集合，`X` 就可以良序化。这是正文在证明之后所说的局部形式。 -/
theorem wellOrderable_of_noIntermediate (X : Type u)
    (h0 : NoIntermediate (X × ℕ)) (h1 : NoIntermediate (Set (X × ℕ)))
    (h2 : NoIntermediate (Set (Set (X × ℕ)))) : ∃ r : X → X → Prop, IsWellOrder X r := by
  -- `X = ∅` 时显然。
  rcases isEmpty_or_nonempty X with hX | hX
  · exact AC.Ch03.wellOrderable_of_finite
  have ⟨x⟩ := hX
  -- `M₀ = M`，`M₁ = 𝒫(M₀)`，`M₂ = 𝒫(M₁)`，`M₃ = 𝒫(M₂)`，`H = ℵ(M)`。
  let H := (AC.Ch05.hartogs (X × ℕ)).ToType
  -- `ℵ(M)` 不能单射进 `M`（引理 6.3，定理 5.12）。
  have hHM : IsEmpty (H ↪ X × ℕ) :=
    ⟨fun f => (AC.Ch05.hartogs_spec (X × ℕ)).2.1.false (ToType.mk.toEquiv.toEmbedding.trans f)⟩
  -- 第一步：`((x, n), i) ↦ (x, 2n + i)` 是从 `M × {0,1}` 到 `M` 的双射；由引理 21.2 第 1 条，
  -- `M₁`、`M₂` 也满足这个条件。
  have e0 : Nonempty ((X × ℕ) × Fin 2 ≃ X × ℕ) :=
    ⟨(Equiv.prodAssoc X ℕ (Fin 2)).trans (Equiv.prodCongr (Equiv.refl X)
      ((Equiv.prodComm ℕ (Fin 2)).trans
        ((finTwoEquiv.prodCongr (Equiv.refl ℕ)).trans Equiv.boolProdNatEquivNat)))⟩
  have e1 := (set_prod_equiv e0).2
  have e2 := (set_prod_equiv e1).2
  -- 第二步：`|H| ≤ |M₃|`。由引理 21.2 第 1 条，`M₁ × M₁ ≈ M₁`，所以 `(a, b) ↦ ({a}, {b})` 给出
  -- 从 `M × M` 到 `M₁` 的单射；它诱导幂集之间的单射，再由引理 21.3。
  obtain ⟨sq⟩ := (set_prod_equiv e0).1
  let k : (X × ℕ) × (X × ℕ) ↪ Set (X × ℕ) :=
    (Function.Embedding.prodMap (singletonEmbedding _) (singletonEmbedding _)).trans sq.toEmbedding
  obtain ⟨w⟩ := hartogs_toType_embedding (X × ℕ)
  have hH3 : Nonempty (H ↪ Set (Set (Set (X × ℕ)))) := ⟨w.trans k.image.image⟩
  -- `M₀`、`M₁`、`M₂` 依次单射进下一层，`X` 单射进 `M`。
  let iX : X ↪ X × ℕ := ⟨fun y => (y, 0), fun y z h => congrArg Prod.fst h⟩
  let i1 := singletonEmbedding (X × ℕ)
  let i2 := singletonEmbedding (Set (X × ℕ))
  let i3 := singletonEmbedding (Set (Set (X × ℕ)))
  -- 第三步，依次对 `k = 2, 1, 0` 下降。
  rcases exists_embedding_of_noIntermediate e2 h2 hH3 with ⟨⟨f⟩⟩ | hH2
  · exact wellOrderable_of_embedding (iX.trans (i1.trans (i2.trans (i3.trans f))))
  rcases exists_embedding_of_noIntermediate e1 h1 hH2 with ⟨⟨f⟩⟩ | hH1
  · exact wellOrderable_of_embedding (iX.trans (i1.trans (i2.trans f)))
  rcases exists_embedding_of_noIntermediate e0 h0 hH1 with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact wellOrderable_of_embedding (iX.trans (i1.trans f))
  · -- `|H| ≤ |M₀|`，即 `ℵ(M)` 单射进 `M`，与引理 6.3 矛盾。
    exact (hHM.false f).elim

/-- 定理 21.5：设 `GCH` 成立，则每个集合都可以良序化。 -/
theorem wellOrdering_of_gch : GCH.{u} → AC.WellOrderingTheorem.{u} := by
  intro hG X
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · -- `X = ∅` 时显然。
    exact AC.Ch03.wellOrderable_of_finite
  · -- `M`、`M₁`、`M₂` 都是无穷集，因为 `M` 包含 `{x} × ℕ`。
    have hM : Infinite (X × ℕ) := Infinite.of_injective (fun n => (x, n)) fun m n h =>
      congrArg Prod.snd h
    have hM1 : Infinite (Set (X × ℕ)) :=
      Infinite.of_injective _ (singletonEmbedding (X × ℕ)).injective
    have hM2 : Infinite (Set (Set (X × ℕ))) :=
      Infinite.of_injective _ (singletonEmbedding (Set (X × ℕ))).injective
    exact wellOrderable_of_noIntermediate X (hG _ hM) (hG _ hM1) (hG _ hM2)

/-- 定理 21.5：广义连续统假设推出选择公理。由上面的良序定理，按定理 6.1 反方向的论证，在每个 `S i`
中取最小元。 -/
theorem ac_of_gch : GCH.{u} → AC.AxiomOfChoice.{u} := by
  intro hG I α S hS
  obtain ⟨r, hr⟩ := wellOrdering_of_gch hG α
  exact ⟨fun i => hr.wf.min (S i) (hS i), fun i => hr.wf.min_mem (S i) (hS i)⟩

end AC.Ch21
