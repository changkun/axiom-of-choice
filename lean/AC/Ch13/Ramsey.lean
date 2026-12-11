import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.WellFounded
import AC.Defs
import AC.Ch07.Countable
import AC.Ch13.Konig

/-!
# Ramsey 定理（13.3 节：定义 13.6，定理 13.3 至 13.5，命题 13.2）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* `[X]^n` 写成 `{s : Finset X // s.card = n}`，即 `X` 的恰有 `n` 个元素的有限子集；
  颜色 `{1, …, k}` 写成 `Fin k`，即 `{0, …, k - 1}`。
* 定理 13.3 和 13.4 按正文写：证明思路中加强后的命题是"规则"`R`，它对 `ℕ` 的每个无穷子集
  `S` 和每个着色 `c` 给出 `S` 的一个无穷子集和一种颜色（`IsRamseyRule`）。`n = 1` 的规则
  `ramseyBase` 是抽屉原理，取最小的颜色；由 `n` 的规则得到 `n + 1` 的规则 `ramseyStep` 照
  定理 13.3 的证明：`S₀ = S`，`aₘ = min Sₘ`，`Sₘ₊₁` 是规则用于 `Sₘ \ {aₘ}` 和着色
  `x ↦ c (x ∪ {aₘ})` 所得的集合，`ρₘ` 是它的颜色。定理 13.3 是 `n = 1` 时的这一步。
  内部的着色写成定义在全体有限子集上的函数，只用到它在 `n` 元子集上的值。
* 定理 13.5：可数选择公理是假设，只用在第 7 章的定理 7.1（`natEmbedding_of_countableChoice`）。
* 命题 13.2：按正文的证明。`X` 是全体 `(n, s)`，`s` 是定义在 `{0, …, n}` 上、满足
  `s j ∈ F j` 的函数。
-/

namespace AC.Ch13

universe u

/-! ## 定义 13.6 -/

/-- 定义 13.6：`H` 是 `[X]^n` 的着色 `c` 的齐次集：`c` 在 `[H]^n` 上取常值，即 `H` 的任意
两个 `n` 元子集颜色相同。 -/
def IsHomogeneous {X : Type u} {n k : ℕ} (c : {s : Finset X // s.card = n} → Fin k)
    (H : Set X) : Prop :=
  ∀ s t : {s : Finset X // s.card = n}, (↑s.1 : Set X) ⊆ H → (↑t.1 : Set X) ⊆ H → c s = c t

/-! ## 定理 13.3、13.4 -/

section NatRamsey

variable {k : ℕ}

/-- 定理 13.3、13.4 的证明：`c` 在 `H` 的每个 `n` 元子集上都取颜色 `i`。 -/
def ColorsAll (n : ℕ) (c : Finset ℕ → Fin k) (H : Set ℕ) (i : Fin k) : Prop :=
  ∀ s : Finset ℕ, s.card = n → (↑s : Set ℕ) ⊆ H → c s = i

/-- 定理 13.4 证明思路中加强后的命题：规则 `R` 对 `ℕ` 的每个无穷子集 `S` 和每个着色 `c`，
给出 `S` 的一个无穷子集和一种颜色，`c` 在这个子集的每个 `n` 元子集上都取这种颜色。 -/
def IsRamseyRule (n : ℕ) (R : Set ℕ → (Finset ℕ → Fin k) → Set ℕ × Fin k) : Prop :=
  ∀ S c, S.Infinite → (R S c).1 ⊆ S ∧ (R S c).1.Infinite ∧ ColorsAll n c (R S c).1 (R S c).2

/-- 定理 13.3、13.4 的证明（无穷形式的抽屉原理）：把无穷集 `S` 的元素染成 `k` 种颜色，
有一种颜色的元素有无穷多个。有限多个有限集的并是有限集。 -/
theorem exists_infinite_fiber {S : Set ℕ} (hS : S.Infinite) (f : ℕ → Fin k) :
    ∃ i, {x | x ∈ S ∧ f x = i}.Infinite := by
  by_contra h
  push Not at h
  apply hS
  refine (Set.finite_iUnion fun i => h i).subset fun x hx => ?_
  exact Set.mem_iUnion.2 ⟨f x, hx, rfl⟩

open Classical in
/-- 定理 13.4 的证明，`n = 1` 的规则：`i` 是使 `{x ∈ S | c {x} = i}` 为无穷集的最小的颜色，
规则给出这个集合和 `i`。 -/
noncomputable def ramseyBase (hk : 0 < k) : Set ℕ → (Finset ℕ → Fin k) → Set ℕ × Fin k :=
  fun S c =>
    if h : ∃ i : Fin k, {x | x ∈ S ∧ c {x} = i}.Infinite then
      ({x | x ∈ S ∧ c {x} = wellFounded_lt.min {i | {x | x ∈ S ∧ c {x} = i}.Infinite} h},
        wellFounded_lt.min {i | {x | x ∈ S ∧ c {x} = i}.Infinite} h)
    else (S, ⟨0, hk⟩)

/-- 定理 13.4 的证明：`ramseyBase` 是 `n = 1` 的规则。 -/
theorem isRamseyRule_base (hk : 0 < k) : IsRamseyRule 1 (ramseyBase hk) := by
  intro S c hS
  have h : ∃ i : Fin k, {x | x ∈ S ∧ c {x} = i}.Infinite :=
    exists_infinite_fiber hS fun x => c {x}
  have hmin := wellFounded_lt.min_mem {i | {x | x ∈ S ∧ c {x} = i}.Infinite} h
  rw [ramseyBase, dite_eq_left h]
  refine ⟨fun x hx => hx.1, hmin, fun s hs hsH => ?_⟩
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hs
  exact (hsH (Finset.mem_singleton_self x)).2

/-- 定理 13.3 的证明中的序列 `Sₘ`：`S₀ = S`，`Sₘ₊₁` 是规则 `R` 用于 `Sₘ \ {min Sₘ}` 和着色
`x ↦ c (x ∪ {min Sₘ})` 所得的集合。 -/
noncomputable def stepSeq (R : Set ℕ → (Finset ℕ → Fin k) → Set ℕ × Fin k) (S : Set ℕ)
    (c : Finset ℕ → Fin k) : ℕ → Set ℕ
  | 0 => S
  | m + 1 => (R (stepSeq R S c m \ {sInf (stepSeq R S c m)})
      (fun x => c (insert (sInf (stepSeq R S c m)) x))).1

/-- 定理 13.3 的证明中的颜色 `ρₘ`。 -/
noncomputable def stepColor (R : Set ℕ → (Finset ℕ → Fin k) → Set ℕ × Fin k) (S : Set ℕ)
    (c : Finset ℕ → Fin k) (m : ℕ) : Fin k :=
  (R (stepSeq R S c m \ {sInf (stepSeq R S c m)})
    (fun x => c (insert (sInf (stepSeq R S c m)) x))).2

open Classical in
/-- 定理 13.4 证明思路的归纳步：由 `n` 的规则 `R` 得到 `n + 1` 的规则。`i₀` 是使
`{m | ρₘ = i}` 为无穷集的最小的颜色，规则给出 `{aₘ | ρₘ = i₀}` 和 `i₀`。 -/
noncomputable def ramseyStep (hk : 0 < k) (R : Set ℕ → (Finset ℕ → Fin k) → Set ℕ × Fin k) :
    Set ℕ → (Finset ℕ → Fin k) → Set ℕ × Fin k :=
  fun S c =>
    if h : ∃ i : Fin k, {m | stepColor R S c m = i}.Infinite then
      ((fun m => sInf (stepSeq R S c m)) ''
          {m | stepColor R S c m = wellFounded_lt.min {i | {m | stepColor R S c m = i}.Infinite} h},
        wellFounded_lt.min {i | {m | stepColor R S c m = i}.Infinite} h)
    else (S, ⟨0, hk⟩)

/-- 定理 13.4 证明思路的归纳步：`R` 是 `n` 的规则时，`ramseyStep hk R` 是 `n + 1` 的规则。
`n = 1` 时这就是定理 13.3 的证明。 -/
theorem isRamseyRule_step (hk : 0 < k) {n : ℕ} {R : Set ℕ → (Finset ℕ → Fin k) → Set ℕ × Fin k}
    (hR : IsRamseyRule n R) : IsRamseyRule (n + 1) (ramseyStep hk R) := by
  intro S c hS
  set T := stepSeq R S c with hTdef
  let a : ℕ → ℕ := fun m => sInf (T m)
  let ρ := stepColor R S c
  -- 对 `m` 归纳，每个 `Sₘ` 是无穷集，`Sₘ₊₁ ⊆ Sₘ \ {aₘ}`。
  have hTinf : ∀ m, (T m).Infinite := by
    intro m
    induction m with
    | zero => exact hS
    | succ m ih => exact (hR _ _ (ih.sdiff (Set.finite_singleton _))).2.1
  have hTsub : ∀ m, T (m + 1) ⊆ T m \ {a m} := fun m =>
    (hR _ _ ((hTinf m).sdiff (Set.finite_singleton _))).1
  have hρ : ∀ m, ColorsAll n (fun x => c (insert (a m) x)) (T (m + 1)) (ρ m) := fun m =>
    (hR _ _ ((hTinf m).sdiff (Set.finite_singleton _))).2.2
  have ha_mem : ∀ m, a m ∈ T m := fun m => Nat.sInf_mem (hTinf m).nonempty
  have hTanti : ∀ m m', m ≤ m' → T m' ⊆ T m := by
    intro m m' hmm'
    induction m', hmm' using Nat.le_induction with
    | base => exact le_rfl
    | succ m' _ ih => exact ((hTsub m').trans Set.sdiff_subset).trans ih
  -- `Sₘ₊₁` 的元素都大于 `aₘ`，所以 `a₀ < a₁ < a₂ < ⋯`。
  have ha_lt : ∀ m, a m < a (m + 1) := by
    intro m
    have h1 := hTsub m (ha_mem (m + 1))
    have h2 : a m ≤ a (m + 1) := Nat.sInf_le h1.1
    exact lt_of_le_of_ne h2 fun h => h1.2 h.symm
  have ha_mono : StrictMono a := strictMono_nat_of_lt_succ ha_lt
  -- `ℕ` 是 `k` 个集合 `{m | ρₘ = i}` 的并，其中至少一个是无穷集。
  have h : ∃ i : Fin k, {m | ρ m = i}.Infinite := by
    obtain ⟨i, hi⟩ := exists_infinite_fiber Set.infinite_univ ρ
    exact ⟨i, by simpa using hi⟩
  have hmin := wellFounded_lt.min_mem {i | {m | ρ m = i}.Infinite} h
  set i₀ := wellFounded_lt.min {i | {m | ρ m = i}.Infinite} h
  have hval : ramseyStep hk R S c = (a '' {m | ρ m = i₀}, i₀) := by
    rw [ramseyStep, dite_eq_left h]
  rw [hval]
  refine ⟨?_, ?_, ?_⟩
  · -- `H ⊆ S`。
    rintro _ ⟨m, -, rfl⟩
    exact hTanti 0 m (Nat.zero_le m) (ha_mem m)
  · -- `n ↦ aₙ` 严格递增，所以 `H` 是无穷集。
    exact hmin.image ha_mono.injective.injOn
  · -- `H` 的 `n + 1` 元子集 `s` 的颜色：设 `aₘ` 是 `s` 的最小元，`s` 的其余元素都在 `Sₘ₊₁` 中，
    -- 所以 `s` 的颜色是 `ρₘ = i₀`。
    intro s hs hsH
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨m, hm, hxm⟩ := hsH (s.min'_mem hne)
    have hrest : (↑(s.erase (s.min' hne)) : Set ℕ) ⊆ T (m + 1) := by
      intro y hy
      rw [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hy
      obtain ⟨m', -, rfl⟩ := hsH hy.1
      have hlt : a m < a m' := by
        rw [hxm]
        exact lt_of_le_of_ne (s.min'_le _ hy.1) (Ne.symm hy.2)
      exact hTanti (m + 1) m' (ha_mono.lt_iff_lt.1 hlt) (ha_mem m')
    have hcard : (s.erase (s.min' hne)).card = n := by
      rw [Finset.card_erase_of_mem (s.min'_mem hne), hs]
      rfl
    have := hρ m _ hcard hrest
    simp only at this
    rw [hxm, Finset.insert_erase (s.min'_mem hne)] at this
    rw [this]
    exact hm

/-- 定理 13.4 的证明：对 `n` 归纳得到的规则，`ramseyRule hk n` 是 `n + 1` 的规则。 -/
noncomputable def ramseyRule (hk : 0 < k) : ℕ → Set ℕ → (Finset ℕ → Fin k) → Set ℕ × Fin k
  | 0 => ramseyBase hk
  | n + 1 => ramseyStep hk (ramseyRule hk n)

/-- 定理 13.4 的证明：`ramseyRule hk n` 是 `n + 1` 的规则。 -/
theorem isRamseyRule_ramseyRule (hk : 0 < k) (n : ℕ) :
    IsRamseyRule (n + 1) (ramseyRule hk n) := by
  induction n with
  | zero => exact isRamseyRule_base hk
  | succ n ih => exact isRamseyRule_step hk ih

/-- 定理 13.3、13.4 的证明：把 `[ℕ]^n` 的着色延拓到全体有限子集上，其余的值取 `0`。 -/
def extendColoring {n : ℕ} (hk : 0 < k) (c : {s : Finset ℕ // s.card = n} → Fin k) :
    Finset ℕ → Fin k :=
  fun s => if h : s.card = n then c ⟨s, h⟩ else ⟨0, hk⟩

/-- 定理 13.3、13.4 的证明：在 `H` 的每个 `n` 元子集上取同一种颜色的着色，`H` 是它的齐次集。 -/
theorem isHomogeneous_of_colorsAll {n : ℕ} (hk : 0 < k) (c : {s : Finset ℕ // s.card = n} → Fin k)
    {H : Set ℕ} {i : Fin k} (h : ColorsAll n (extendColoring hk c) H i) : IsHomogeneous c H := by
  intro s t hs ht
  have h1 := h s.1 s.2 hs
  have h2 := h t.1 t.2 ht
  simp only [extendColoring, s.2, t.2, dite_true] at h1 h2
  rw [h1, h2]

/-- 定理 13.3（Ramsey 定理，自然数集）：设 `k` 是正整数，`c` 是 `[ℕ]^2` 的 `k` 着色。
则 `c` 有无穷的齐次集。证明是 `n = 1` 的规则加上一步 `ramseyStep`。 -/
theorem ramsey_nat {k : ℕ} (hk : 0 < k) (c : {s : Finset ℕ // s.card = 2} → Fin k) :
    ∃ H : Set ℕ, H.Infinite ∧ IsHomogeneous c H := by
  obtain ⟨-, hinf, hcol⟩ :=
    isRamseyRule_step hk (isRamseyRule_base hk) Set.univ (extendColoring hk c) Set.infinite_univ
  exact ⟨_, hinf, isHomogeneous_of_colorsAll hk c hcol⟩

/-- 定理 13.4（Ramsey 定理，自然数集的 n 元子集）：设 `n`、`k` 是正整数，`c` 是 `[ℕ]^n` 的
`k` 着色。则 `c` 有无穷的齐次集。 -/
theorem ramsey_nat_pow {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (c : {s : Finset ℕ // s.card = n} → Fin k) : ∃ H : Set ℕ, H.Infinite ∧ IsHomogeneous c H := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, hinf, hcol⟩ :=
    isRamseyRule_ramseyRule hk m Set.univ (extendColoring hk c) Set.infinite_univ
  exact ⟨_, hinf, isHomogeneous_of_colorsAll hk c hcol⟩

end NatRamsey

/-! ## 定理 13.5 -/

/-- 定理 13.5（Ramsey 定理，任意无穷集）：设可数选择公理成立，`X` 是无穷集，`k` 是正整数，
`c` 是 `[X]^2` 的 `k` 着色。则 `c` 有无穷的齐次集。 -/
theorem ramsey_of_countableChoice (hCC : CountableChoice.{u}) {X : Type u} (hX : Infinite X)
    {k : ℕ} (hk : 0 < k) (c : {s : Finset X // s.card = 2} → Fin k) :
    ∃ H : Set X, H.Infinite ∧ IsHomogeneous c H := by
  classical
  -- 可数选择公理只用在这一步：由定理 7.1，有单射 `e : ℕ → X`。
  obtain ⟨e⟩ := Ch07.natEmbedding_of_countableChoice hCC (not_finite_iff_infinite.2 hX)
  -- `c' {m, n} = c {e m, e n}`。
  let c' : {s : Finset ℕ // s.card = 2} → Fin k := fun s =>
    c ⟨s.1.map e, by rw [Finset.card_map, s.2]⟩
  -- 由定理 13.3，`c'` 有无穷的齐次集 `H'`，`e [H']` 是 `c` 的无穷的齐次集。
  obtain ⟨H', hinf, hhom⟩ := ramsey_nat hk c'
  refine ⟨e '' H', hinf.image e.injective.injOn, fun s t hs ht => ?_⟩
  obtain ⟨s', hs'H, hs'⟩ := Finset.subset_set_image_iff.1 hs
  obtain ⟨t', ht'H, ht'⟩ := Finset.subset_set_image_iff.1 ht
  have hs'c : s'.card = 2 := by
    rw [← s.2, ← hs', Finset.card_image_of_injective _ e.injective]
  have ht'c : t'.card = 2 := by
    rw [← t.2, ← ht', Finset.card_image_of_injective _ e.injective]
  have h := hhom ⟨s', hs'c⟩ ⟨t', ht'c⟩ hs'H ht'H
  have hs_eq : s = ⟨s'.map e, by rw [Finset.card_map, hs'c]⟩ := by
    apply Subtype.ext
    show s.1 = s'.map e
    rw [Finset.map_eq_image, hs']
  have ht_eq : t = ⟨t'.map e, by rw [Finset.card_map, ht'c]⟩ := by
    apply Subtype.ext
    show t.1 = t'.map e
    rw [Finset.map_eq_image, ht']
  rw [hs_eq, ht_eq]
  exact h

/-! ## 命题 13.2 -/

/-- 命题 13.2 的假设：对每个无穷集 `X`，`[X]^2` 的每个 `2` 着色都有无穷的齐次集。 -/
def RamseyTwo : Prop :=
  ∀ (X : Type u), Infinite X → ∀ c : {s : Finset X // s.card = 2} → Fin 2,
    ∃ H : Set X, H.Infinite ∧ IsHomogeneous c H

/-- 命题 13.2：如果对每个无穷集 `X`，`[X]^2` 的每个 `2` 着色都有无穷的齐次集，那么有限集的
可数选择公理成立。 -/
theorem countableFiniteChoice_of_ramseyTwo : RamseyTwo.{u} → CountableFiniteChoice.{u} := by
  intro hR α F hne hfin
  classical
  -- `B n`：定义在 `{0, …, n}` 上、满足 `s j ∈ F j` 的函数 `s`；`X = ⋃ₙ {n} × B n`。
  let X : Type u := (n : ℕ) × {s : Fin (n + 1) → α // ∀ j : Fin (n + 1), s j ∈ F j}
  -- 由定理 1.1，`B n` 非空。
  have hBne : ∀ n, ∃ s : Fin (n + 1) → α, ∀ j : Fin (n + 1), s j ∈ F j := by
    intro n
    induction n with
    | zero =>
      obtain ⟨x, hx⟩ := hne 0
      exact ⟨fun _ => x, fun j => by rw [Fin.fin_one_eq_zero j]; exact hx⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨x, hx⟩ := hne (n + 1)
      refine ⟨Fin.snoc s x, fun j => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [Fin.snoc_last]
        exact hx
      · rw [Fin.snoc_castSucc]
        exact hs j
  -- `B n` 是有限集。
  have hBfin : ∀ n, {x : X | x.1 = n}.Finite := by
    intro n
    have hpi : (Set.pi Set.univ fun j : Fin (n + 1) => F j).Finite :=
      Set.Finite.pi fun j => hfin j
    have : Finite (Set.pi Set.univ fun j : Fin (n + 1) => F j) := hpi.to_subtype
    let Φ : {x : X | x.1 = n} → Set.pi Set.univ fun j : Fin (n + 1) => F j :=
      fun x => ⟨fun j => x.1.2.1 (Fin.cast (by rw [x.2]) j), fun j _ => by
        have := x.1.2.2 (Fin.cast (by rw [x.2]) j)
        simpa [x.2] using this⟩
    have hΦ : Function.Injective Φ := by
      rintro ⟨⟨n₁, s₁⟩, h₁⟩ ⟨⟨n₂, s₂⟩, h₂⟩ heq
      simp only [Set.mem_ofPred_eq] at h₁ h₂
      subst h₁ h₂
      have : s₁.1 = s₂.1 := funext fun j => congrFun (congrArg Subtype.val heq) j
      have : s₁ = s₂ := Subtype.ext this
      subst this
      rfl
    have : Finite {x : X | x.1 = n} := Finite.of_injective Φ hΦ
    exact Set.toFinite _
  -- `(n, s) ↦ n` 是从 `X` 到 `ℕ` 的满射，所以 `X` 是无穷集。
  have hXinf : Infinite X :=
    Infinite.of_surjective (fun x : X => x.1) fun n => by
      obtain ⟨s, hs⟩ := hBne n
      exact ⟨⟨n, s, hs⟩, rfl⟩
  -- 两个元素第一个分量相同时染颜色 `0`，不同时染颜色 `1`。
  let c : {s : Finset X // s.card = 2} → Fin 2 := fun s =>
    if ∀ x ∈ s.1, ∀ y ∈ s.1, x.1 = y.1 then 0 else 1
  obtain ⟨H, hHinf, hhom⟩ := hR X hXinf c
  -- 二元集 `{x, y}` 的颜色。
  have hpair : ∀ x ∈ H, ∀ y ∈ H, x ≠ y →
      ∃ s : {s : Finset X // s.card = 2}, (↑s.1 : Set X) ⊆ H ∧
        (c s = 0 ↔ x.1 = y.1) := by
    intro x hx y hy hxy
    refine ⟨⟨{x, y}, Finset.card_pair hxy⟩, ?_, ?_⟩
    · intro z hz
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    · simp only [c]
      constructor
      · intro h
        by_contra hne'
        have hall : ¬ ∀ a ∈ ({x, y} : Finset X), ∀ b ∈ ({x, y} : Finset X), a.1 = b.1 :=
          fun hall => hne' (hall x (by simp) y (by simp))
        rw [ite_eq_right hall] at h
        exact absurd h (by decide)
      · intro h
        refine ite_eq_left ?_
        intro a ha b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · exact h
        · exact h.symm
        · rfl
  -- `H` 有两个不同的元素，它们组成的二元集的颜色就是 `H` 的颜色。
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hHinf.nontrivial
  obtain ⟨s₀, hs₀H, -⟩ := hpair x₀ hx₀ y₀ hy₀ hxy₀
  -- 颜色是 `0` 时，`H` 包含于某个有限集 `{n} × B n`，不可能。
  have hcol : c s₀ = 1 := by
    by_contra h0
    have h0' : c s₀ = 0 := by
      have := (c s₀).isLt
      ext
      omega
    apply hHinf
    refine (hBfin x₀.1).subset fun y hy => ?_
    by_cases hyx : x₀ = y
    · subst hyx; rfl
    · obtain ⟨s, hsH, hs⟩ := hpair x₀ hx₀ y hy hyx
      exact (hs.1 ((hhom s s₀ hsH hs₀H).trans h0')).symm
  -- 所以颜色是 `1`，`H` 中不同的元素第一个分量不同。
  have hinj : Set.InjOn (fun x : X => x.1) H := by
    intro x hx y hy hxy
    by_contra hne'
    obtain ⟨s, hsH, hs⟩ := hpair x hx y hy hne'
    have := hs.2 hxy
    rw [hhom s s₀ hsH hs₀H, hcol] at this
    exact absurd this (by decide)
  -- `N` 是 `H` 的元素的第一个分量组成的集合，它是无穷集。
  let N : Set ℕ := (fun x : X => x.1) '' H
  have hNinf : N.Infinite := hHinf.image hinj
  have hex : ∀ j, ∃ n, n ∈ N ∧ j ≤ n := fun j => by
    obtain ⟨n, hn, hjn⟩ := hNinf.exists_gt j
    exact ⟨n, hn, hjn.le⟩
  -- `n j` 是 `N` 中不小于 `j` 的最小元，`x j` 是 `H` 中第一个分量为 `n j` 的元素，
  -- `f j = (x j).2 j`。
  let nj : ℕ → ℕ := fun j => Nat.find (hex j)
  have hnj : ∀ j, ∃ x ∈ H, x.1 = nj j := fun j => (Nat.find_spec (hex j)).1
  let xj : ℕ → X := fun j => (hnj j).choose
  have hxj : ∀ j, (xj j).1 = nj j := fun j => (hnj j).choose_spec.2
  have hjle : ∀ j, j < (xj j).1 + 1 := fun j => by
    rw [hxj]
    exact Nat.lt_succ_of_le (Nat.find_spec (hex j)).2
  exact ⟨fun j => (xj j).2.1 ⟨j, hjle j⟩, fun j => (xj j).2.2 ⟨j, hjle j⟩⟩

end AC.Ch13
