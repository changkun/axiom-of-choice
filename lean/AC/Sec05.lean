import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Order.OrderIsoNat
import Mathlib.Analysis.Real.Cardinality

/-!
# 第 0.5 节 集合的大小

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。本节的定理都在 ZF 中证明；Cantor 定理和
Cantor–Bernstein 定理的严格检查在库 `ACStrict` 中，见 `ACStrict.cantor`、
`ACStrict.cantor_lt` 和 `ACStrict.cantor_bernstein`。

集合写成类型，`X ≈ Y` 写成 `Nonempty (X ≃ Y)`，`|X| ≤ |Y|` 写成 `Nonempty (X ↪ Y)`。
自然数 `n = {0, …, n-1}` 写成 `Fin n`。有限集用 Mathlib 的 `Finite`，它的定义就是
定义 0.5.2：与某个 `Fin n` 等势。

* 定理 0.5.1、0.5.2、0.5.3、0.5.5、0.5.6：按书中的论证。
* 定理 0.5.4：引用 Mathlib 的 `Nat.Subtype.orderIsoOfNat`，它的构造与书中相同。
* 定理 0.5.9：引用 Mathlib 的 `Cardinal.mk_real`。
-/

namespace AC.Sec05

universe u v w

/-- 定义 0.5.3（可数集）：`X` 有限，或者与 `ℕ` 等势。 -/
def IsCountable (X : Type u) : Prop := Finite X ∨ Nonempty (X ≃ ℕ)

/-- 定义 0.5.4（连续统假设）：不存在集合 `X` 使 `|ℕ| < |X| < |ℝ|`。 -/
def ContinuumHypothesis : Prop :=
  ¬ ∃ X : Type, (Nonempty (ℕ ↪ X) ∧ ¬ Nonempty (ℕ ≃ X)) ∧
    (Nonempty (X ↪ ℝ) ∧ ¬ Nonempty (X ≃ ℝ))

/-! ## 等势 -/

/-- 定理 0.5.1 第 1 条：`X ≈ X`；`X ≈ Y` 推出 `Y ≈ X`；`X ≈ Y` 和 `Y ≈ Z` 推出 `X ≈ Z`。
恒等映射、逆映射和复合分别是 Mathlib 的 `Equiv.refl`、`Equiv.symm`、`Equiv.trans`。 -/
theorem equinumerous_refl_symm_trans (X : Type u) (Y : Type v) (Z : Type w) :
    Nonempty (X ≃ X) ∧ (Nonempty (X ≃ Y) → Nonempty (Y ≃ X)) ∧
      (Nonempty (X ≃ Y) → Nonempty (Y ≃ Z) → Nonempty (X ≃ Z)) :=
  ⟨⟨Equiv.refl X⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩

/-- 定理 0.5.1 第 2 条：`|X| ≤ |X|`；`|X| ≤ |Y|` 和 `|Y| ≤ |Z|` 推出 `|X| ≤ |Z|`。 -/
theorem embedding_refl_trans (X : Type u) (Y : Type v) (Z : Type w) :
    Nonempty (X ↪ X) ∧ (Nonempty (X ↪ Y) → Nonempty (Y ↪ Z) → Nonempty (X ↪ Z)) :=
  ⟨⟨Function.Embedding.refl X⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

/-- 定理 0.5.1 第 3 条：`A ⊆ B` 推出 `|A| ≤ |B|`，单射是包含映射；
`X ≈ Y` 推出 `|X| ≤ |Y|` 并且 `|Y| ≤ |X|`，双射和它的逆都是单射。 -/
theorem embedding_of_subset_of_equiv {α : Type u} (X : Type v) (Y : Type w) :
    (∀ A B : Set α, A ⊆ B → Nonempty (A ↪ B)) ∧
      (Nonempty (X ≃ Y) → Nonempty (X ↪ Y) ∧ Nonempty (Y ↪ X)) :=
  ⟨fun _ _ h => ⟨⟨Set.inclusion h, Set.inclusion_injective h⟩⟩,
    fun ⟨e⟩ => ⟨⟨e.toEmbedding⟩, ⟨e.symm.toEmbedding⟩⟩⟩

/-! ## 有限集与无穷集 -/

/-- 定理 0.5.2 第 1 条（抽屉原理）：没有从 `S(n) = {0, …, n}` 到 `n = {0, …, n-1}` 的单射。
对 `n` 归纳，归纳步把被 `f` 送到 `n` 的那个 `j` 改送到 `f(S(n))`，与书中的 `f ∘ τ` 相同。 -/
theorem pigeonhole (n : ℕ) : ¬ ∃ f : Fin (n + 1) → Fin n, Function.Injective f := by
  induction n with
  | zero =>
    rintro ⟨f, _⟩
    exact (f 0).elim0
  | succ n ih =>
    rintro ⟨f, hf⟩
    -- `g = f ∘ τ`：`f(j) = n` 时改取 `f(S(n))`，其余与 `f` 相同。
    let g : Fin (n + 1) → Fin (n + 1) := fun i =>
      if f i.castSucc = Fin.last n then f (Fin.last (n + 1)) else f i.castSucc
    -- `g` 的值都不是 `n`。
    have hg : ∀ i, g i ≠ Fin.last n := by
      intro i
      by_cases h : f i.castSucc = Fin.last n
      · simp only [g, h, ite_true]
        intro h'
        exact Fin.castSucc_ne_last i (hf (h.trans h'.symm))
      · simp only [g, h, ite_false]
        exact h
    -- `g` 是单射。
    have hginj : Function.Injective g := by
      intro i j hij
      by_cases hi : f i.castSucc = Fin.last n <;> by_cases hj : f j.castSucc = Fin.last n <;>
        simp only [g, hi, hj, ite_true, ite_false] at hij
      · exact Fin.castSucc_injective _ (hf (hi.trans hj.symm))
      · exact absurd (hf hij).symm (Fin.castSucc_ne_last j)
      · exact absurd (hf hij) (Fin.castSucc_ne_last i)
      · exact Fin.castSucc_injective _ (hf hij)
    -- 于是有从 `S(n)` 到 `n` 的单射，与归纳假设矛盾。
    exact ih ⟨fun i => (g i).castPred (hg i), fun i j h => hginj (Fin.castPred_inj.1 h)⟩

/-- 定理 0.5.2 第 2 条：`m ≈ n` 推出 `m = n`。
若 `m < n`，则 `S(m) ⊆ n`，把从 `n` 到 `m` 的双射限制在 `S(m)` 上，与第 1 条矛盾。 -/
theorem eq_of_equiv_fin {m n : ℕ} (h : Nonempty (Fin m ≃ Fin n)) : m = n := by
  obtain ⟨e⟩ := h
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · exact (pigeonhole m ⟨fun i => e.symm (Fin.castLE hmn i),
      e.symm.injective.comp (Fin.castLE_injective hmn)⟩).elim
  · rfl
  · exact (pigeonhole n ⟨fun i => e (Fin.castLE hnm i),
      e.injective.comp (Fin.castLE_injective hnm)⟩).elim

/-- 定理 0.5.2 第 3 条的前半：没有从 `ℕ` 到 `n` 的单射，把它限制在 `S(n)` 上与第 1 条矛盾。 -/
theorem no_injective_nat (n : ℕ) : ¬ ∃ f : ℕ → Fin n, Function.Injective f := by
  rintro ⟨f, hf⟩
  exact pigeonhole n ⟨fun i => f i, hf.comp Fin.val_injective⟩

/-- 定理 0.5.2 第 3 条：对每个 `n`，没有从 `ℕ` 到 `n` 的单射；特别地，`ℕ` 是无穷集，
即不与任何 `Fin n` 等势。 -/
theorem nat_infinite : (∀ n : ℕ, ¬ ∃ f : ℕ → Fin n, Function.Injective f) ∧ ¬ Finite ℕ := by
  refine ⟨no_injective_nat, ?_⟩
  rw [finite_iff_exists_equiv_fin]
  rintro ⟨n, ⟨e⟩⟩
  exact no_injective_nat n ⟨e, e.injective⟩

/-- 定理 0.5.3：`X` 是无穷集，则对每个自然数 `n` 有从 `n` 到 `X` 的单射。
对 `n` 归纳：`f` 不是满射，取不在值域中的 `x`，`f ∪ {(n, x)}` 是 `Fin.Embedding.snoc`。 -/
theorem embedding_fin_of_infinite {X : Type u} (hX : ¬ Finite X) (n : ℕ) :
    Nonempty (Fin n ↪ X) := by
  induction n with
  | zero => exact ⟨Function.Embedding.ofIsEmpty⟩
  | succ n ih =>
    obtain ⟨f⟩ := ih
    -- `f` 不是满射，否则 `X ≈ n`。
    have hns : ¬ Function.Surjective f := fun hs =>
      hX (Finite.intro (Equiv.ofBijective f ⟨f.injective, hs⟩).symm)
    obtain ⟨x, hx⟩ : ∃ x, x ∉ Set.range f := by
      by_contra h
      exact hns fun x => not_not.1 fun hx => h ⟨x, hx⟩
    exact ⟨Fin.Embedding.snoc f hx⟩

/-! ## 可数集与不可数集 -/

/-- 定理 0.5.4：`ℕ` 的每个子集或者是有限集，或者可数无穷。
引用 Mathlib 的 `Nat.Subtype.orderIsoOfNat`：它把无穷子集 `A` 的元素从小到大排成一列，
第 `0` 项是最小元，下一项是比前一项大的元素中最小的一个，与书中的 `e` 相同。 -/
theorem finite_or_equiv_nat (A : Set ℕ) : Finite A ∨ Nonempty (A ≃ ℕ) := by
  rcases finite_or_infinite A with h | h
  · exact Or.inl h
  · exact Or.inr ⟨(Nat.Subtype.orderIsoOfNat A).toEquiv.symm⟩

/-- 定理 0.5.5 第 1 条：`X` 可数当且仅当 `|X| ≤ |ℕ|`。 -/
theorem isCountable_iff_embedding (X : Type u) : IsCountable X ↔ Nonempty (X ↪ ℕ) := by
  constructor
  · rintro (h | h)
    · -- `X ≈ n`：双射也是到 `ℕ` 的单射。
      obtain ⟨n, ⟨e⟩⟩ := finite_iff_exists_equiv_fin.1 h
      exact ⟨e.toEmbedding.trans Fin.valEmbedding⟩
    · obtain ⟨e⟩ := h
      exact ⟨e.toEmbedding⟩
  · -- `X ≈ f[X]`，由定理 0.5.4，`f[X]` 有限或者可数无穷。
    rintro ⟨f⟩
    let e : X ≃ Set.range f := Equiv.ofInjective f f.injective
    rcases finite_or_equiv_nat (Set.range f) with h | h
    · exact Or.inl (Finite.of_equiv _ e.symm)
    · obtain ⟨e'⟩ := h
      exact Or.inr ⟨e.trans e'⟩

/-- 定理 0.5.5 第 1 条：`|X| ≤ |ℕ|` 当且仅当 `X = ∅` 或者有从 `ℕ` 到 `X` 的满射。
由满射得到单射时，`x` 送到 `s⁻¹[{x}]` 的最小元（`Nat.find`）。 -/
theorem embedding_iff_surjective (X : Type u) :
    Nonempty (X ↪ ℕ) ↔ IsEmpty X ∨ ∃ s : ℕ → X, Function.Surjective s := by
  constructor
  · rintro ⟨f⟩
    rcases isEmpty_or_nonempty X with h | h
    · exact Or.inl h
    · -- `s(n)` 是满足 `f(x) = n` 的 `x`，没有这样的 `x` 时取定一个元素。
      exact Or.inr ⟨Function.invFun f, (Function.leftInverse_invFun f.injective).surjective⟩
  · rintro (h | ⟨s, hs⟩)
    · exact ⟨Function.Embedding.ofIsEmpty⟩
    · classical
      refine ⟨⟨fun x => Nat.find (hs x), fun x y h => ?_⟩⟩
      -- `s(f(x)) = x`，所以 `f(x) = f(y)` 推出 `x = y`。
      have hx : s (Nat.find (hs x)) = x := Nat.find_spec (hs x)
      have hy : s (Nat.find (hs y)) = y := Nat.find_spec (hs y)
      have h' : Nat.find (hs x) = Nat.find (hs y) := h
      rw [← hx, ← hy, h']

/-- 定理 0.5.5 第 2 条前半：`|X| ≤ |Y|` 并且 `Y` 可数，则 `X` 可数。 -/
theorem isCountable_of_embedding {X : Type u} {Y : Type v} (h : Nonempty (X ↪ Y))
    (hY : IsCountable Y) : IsCountable X := by
  obtain ⟨f⟩ := h
  obtain ⟨g⟩ := (isCountable_iff_embedding Y).1 hY
  exact (isCountable_iff_embedding X).2 ⟨f.trans g⟩

/-- 定理 0.5.5 第 2 条后半：`|X| ≤ |Y|` 并且 `Y` 有限，则 `X` 有限。
`X` 可数；若 `X` 可数无穷，就有从 `ℕ` 到 `n` 的单射，与定理 0.5.2 第 3 条矛盾。 -/
theorem finite_of_embedding {X : Type u} {Y : Type v} (h : Nonempty (X ↪ Y))
    (hY : Finite Y) : Finite X := by
  rcases isCountable_of_embedding h (Or.inl hY) with hX | hX
  · exact hX
  · obtain ⟨e⟩ := hX
    obtain ⟨f⟩ := h
    obtain ⟨n, ⟨e'⟩⟩ := finite_iff_exists_equiv_fin.1 hY
    exact (no_injective_nat n ⟨fun k => e' (f (e.symm k)),
      e'.injective.comp (f.injective.comp e.symm.injective)⟩).elim

/-- 定理 0.5.5 第 2 条（特别地）：可数集的子集可数。 -/
theorem isCountable_subset {α : Type u} (A : Set α) (h : IsCountable α) : IsCountable A :=
  isCountable_of_embedding ⟨Function.Embedding.subtype _⟩ h

/-- 定理 0.5.5 第 2 条（特别地）：有限集的子集有限。 -/
theorem finite_subset {α : Type u} (A : Set α) (h : Finite α) : Finite A :=
  finite_of_embedding ⟨Function.Embedding.subtype _⟩ h

/-- 例 0.5.2：`J(m, n) = (m + n)(m + n) + n`。 -/
def J (m n : ℕ) : ℕ := (m + n) * (m + n) + n

/-- 例 0.5.2：`J` 是从 `ℕ × ℕ` 到 `ℕ` 的单射。先比较 `m + n` 与 `m' + n'`，再用消去律。 -/
theorem J_injective {m n m' n' : ℕ} (h : J m n = J m' n') : m = m' ∧ n = n' := by
  unfold J at h
  have hd : m + n = m' + n' := by
    rcases lt_trichotomy (m + n) (m' + n') with hlt | heq | hgt
    · have h1 : (m + n + 1) * (m + n + 1) ≤ (m' + n') * (m' + n') := Nat.mul_le_mul hlt hlt
      nlinarith
    · exact heq
    · have h1 : (m' + n' + 1) * (m' + n' + 1) ≤ (m + n) * (m + n) := Nat.mul_le_mul hgt hgt
      nlinarith
  rw [hd] at h
  omega

/-- 定理 0.5.6：设 `A n` 是一族集合，`f n` 是一族单射，`f n` 从 `A n` 到 `ℕ`。
则并集可数。`x` 送到 `J(k(x), f_{k(x)}(x))`，`k(x)` 是满足 `x ∈ A n` 的最小的 `n`。 -/
theorem isCountable_iUnion {α : Type u} (A : ℕ → Set α) (f : ∀ n, A n → ℕ)
    (hf : ∀ n, Function.Injective (f n)) : IsCountable (⋃ n, A n) := by
  classical
  have hex : ∀ x : (⋃ n, A n), ∃ n, (x : α) ∈ A n := fun x => Set.mem_iUnion.1 x.2
  -- `k(x)`：满足 `x ∈ A n` 的最小的 `n`。
  let k : (⋃ n, A n) → ℕ := fun x => Nat.find (hex x)
  let F : (⋃ n, A n) → ℕ := fun x => J (k x) (f (k x) ⟨x, Nat.find_spec (hex x)⟩)
  -- `k(x) = k(y)` 并且 `f_k(x) = f_k(y)` 推出 `x = y`。
  have key : ∀ (x y : α) (a b : ℕ) (hx : x ∈ A a) (hy : y ∈ A b), a = b →
      f a ⟨x, hx⟩ = f b ⟨y, hy⟩ → x = y := by
    rintro x y a _ hx hy rfl h
    exact congrArg Subtype.val (hf a h)
  refine (isCountable_iff_embedding _).2 ⟨⟨F, fun x y h => ?_⟩⟩
  obtain ⟨h1, h2⟩ := J_injective h
  exact Subtype.ext (key _ _ _ _ _ _ h1 h2)

/-! ## 实数集不可数 -/

/-- 定理 0.5.9：`ℝ ≈ 𝒫(ℕ)`。引用 Mathlib 的 `Cardinal.mk_real`（`ℝ` 的基数是 `2 ^ ℵ₀`）
和 `Cardinal.mk_set`（`𝒫(X)` 的基数是 `2 ^ |X|`）。 -/
theorem real_equiv_set_nat : Nonempty (ℝ ≃ Set ℕ) := by
  rw [← Cardinal.eq, Cardinal.mk_real, Cardinal.mk_set, Cardinal.mk_nat,
    Cardinal.two_power_aleph0]

/-- 定理 0.5.9：`ℝ ≈ {0,1}^ℕ`，`{0,1}` 写成 `Fin 2`。 -/
theorem real_equiv_binary_seq : Nonempty (ℝ ≃ (ℕ → Fin 2)) := by
  rw [← Cardinal.eq, Cardinal.mk_real, ← Cardinal.power_def, Cardinal.mk_fin, Cardinal.mk_nat,
    Nat.cast_ofNat, Cardinal.two_power_aleph0]

/-- 定理 0.5.9：`ℝ` 是不可数集。若 `ℝ` 可数，由 `ℝ ≈ 𝒫(ℕ)` 和定理 0.5.5，`𝒫(ℕ)` 可数，
`𝒫(ℕ)` 非空，于是有从 `ℕ` 到 `𝒫(ℕ)` 的满射，与 Cantor 定理（`Function.cantor_surjective`）矛盾。 -/
theorem real_not_isCountable : ¬ IsCountable ℝ := by
  intro h
  obtain ⟨e⟩ := real_equiv_set_nat
  have hP : IsCountable (Set ℕ) := isCountable_of_embedding ⟨e.symm.toEmbedding⟩ h
  rcases (embedding_iff_surjective (Set ℕ)).1 ((isCountable_iff_embedding _).1 hP) with
    h0 | ⟨s, hs⟩
  · exact h0.false ∅
  · exact Function.cantor_surjective s hs

end AC.Sec05
