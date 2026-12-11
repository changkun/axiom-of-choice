import Mathlib.Analysis.Real.Cardinality
import AC.Ch44.Segments

/-!
# 压缩到一个点和两个点（命题 44.4）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 第 1 条：`ρ((k)) = {0, …, k}`，照正文。
* 第 2 条：照正文。各个有限集的元素从小到大编号（`rankIn`），由定理 0.5.6（`AC.Sec05.isCountable_iUnion`）
  得到 `Y` 可数，不用 Mathlib 的 `Set.countable_iUnion`。
* 第 3 条：照正文分两段。双射 `[0, 1] → [0, 1]^ℕ` 由 Mathlib 的基数算术得到（`Cardinal.mk_Icc_real`、
  `Cardinal.continuum_power_aleph0`），代替正文由定理 0.5.9 拼出的那一串双射；`e_x` 是搬过去的良序下最小的
  满射（`WellFounded.min`），`k_x(y)` 由 `Nat.find` 给出。良序只来自假设。
-/

namespace AC.Ch44

open Set AC.Sec05
open scoped ENNReal

universe u

/-! ## 命题 44.4 第 1 条 -/

/-- 命题 44.4 第 1 条：`ρ` 把空序列送到 `∅`，把 `(k)` 送到 `{0, …, k}`。 -/
def natScheme : List ℕ → Set ℕ
  | [] => ∅
  | [k] => Iic k
  | _ => ∅

/-- 命题 44.4 第 1 条：`[ℕ]^{<ω}` 有大小为 `1` 的单调压缩方案。空集压缩成空序列，非空的 `S` 压缩成它的
最大元。 -/
theorem nat_scheme_one : ∃ ρ : List ℕ → Set ℕ, IsMonotoneScheme 1 ρ := by
  refine ⟨natScheme, fun σ _ => ?_, fun S => ?_⟩
  · rcases σ with _ | ⟨a, _ | ⟨b, σ⟩⟩ <;> simp [natScheme, finite_Iic]
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨[], by simp, by simp, by simp⟩
    refine ⟨[S.max' hS], by simp, by simpa using S.max'_mem hS, fun x hx => ?_⟩
    exact S.le_max' x hx

/-! ## 命题 44.4 第 2 条 -/

/-- 命题 44.4 第 2 条的证明所用：有限的实数集 `s` 的元素从小到大编号，`a` 的编号是 `s` 中小于 `a` 的元素
的个数。 -/
noncomputable def rankIn (s : Set (Icc (0 : ℝ) 1)) (hs : s.Finite) (a : Icc (0 : ℝ) 1) : ℕ := by
  classical exact (hs.toFinset.filter (· < a)).card

/-- 命题 44.4 第 2 条的证明所用：编号是 `s` 到 `ℕ` 的单射。 -/
theorem rankIn_injective (s : Set (Icc (0 : ℝ) 1)) (hs : s.Finite) :
    Function.Injective fun a : s => rankIn s hs a := by
  classical
  have key : ∀ a b : s, (a : Icc (0 : ℝ) 1) < b → rankIn s hs a < rankIn s hs b := by
    intro a b hab
    unfold rankIn
    refine Finset.card_lt_card ⟨fun c hc => ?_, fun h => ?_⟩
    · simp only [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, hc.2.trans hab⟩
    · have : (a : Icc (0 : ℝ) 1) ∈ hs.toFinset.filter (· < (b : Icc (0 : ℝ) 1)) := by
        simp [hab, a.2]
      have := h this
      simp at this
  intro a b h
  rcases lt_trichotomy (a : Icc (0 : ℝ) 1) b with hab | hab | hab
  · exact absurd h (key a b hab).ne
  · exact Subtype.ext hab
  · exact absurd h (key b a hab).ne'

/-- 命题 44.4 第 2 条：`[[0, 1]]^{<ω}` 没有 `2 → 1` 方案。照正文：`Y = ρ(∅) ∪ ⋃_{j ≥ 1} ρ((1/j))`
是可数多个有限集之并，各个有限集的元素从小到大编号，由定理 0.5.6（`AC.Sec05.isCountable_iUnion`），
`Y` 可数；取 `z ∈ [0, 1] \ Y`，则 `ρ((z))` 含有每个 `1/j`。`j` 从 `0` 起，`1/j` 写成 `1/(j + 1)`。 -/
theorem no_scheme_two_one : ¬ ∃ ρ : List (Icc (0 : ℝ) 1) → Set (Icc (0 : ℝ) 1), IsScheme 2 1 ρ := by
  classical
  rintro ⟨ρ, hfin, hS⟩
  -- `p j = 1/(j + 1)`。
  let p : ℕ → Icc (0 : ℝ) 1 := fun j =>
    ⟨1 / ((j : ℝ) + 1), by positivity,
      div_le_one_of_le₀ (by have := (Nat.cast_nonneg (α := ℝ) j); linarith) (by positivity)⟩
  have hp : Function.Injective p := by
    intro i j h
    have h' : 1 / ((i : ℝ) + 1) = 1 / ((j : ℝ) + 1) := congrArg Subtype.val h
    have : (i : ℝ) + 1 = j + 1 := by
      have hi : (i : ℝ) + 1 ≠ 0 := by positivity
      have hj : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp at h'
      linarith
    exact_mod_cast (add_right_cancel this)
  -- `A 0 = ρ(∅)`，`A (j + 1) = ρ((1/(j + 1)))`。
  let A : ℕ → Set (Icc (0 : ℝ) 1) := fun k => Nat.casesOn k (ρ []) fun j => ρ [p j]
  have hA : ∀ k, (A k).Finite := by
    intro k
    cases k with
    | zero => exact hfin [] (by simp)
    | succ j => exact hfin [p j] (by simp)
  have hY : IsCountable (⋃ k, A k) :=
    isCountable_iUnion A (fun k a => rankIn (A k) (hA k) a.1) fun k => rankIn_injective _ (hA k)
  -- `[0, 1]` 不可数，取 `z ∉ Y`。
  obtain ⟨z, hz⟩ : ∃ z, z ∉ ⋃ k, A k := by
    by_contra h
    push Not at h
    exact not_isCountable_Icc (isCountable_of_embedding
      ⟨⟨fun y => ⟨y, h y⟩, fun a b hab => congrArg Subtype.val hab⟩⟩ hY)
  -- 单元素集 `{1/j}` 压缩成空序列或 `(1/j)`，所以 `1/j ∈ Y`。
  have hpY : ∀ j, p j ∈ ⋃ k, A k := by
    intro j
    obtain ⟨σ, hlen, hσ, hsub⟩ := hS {p j} (by simp)
    have hmem : p j ∈ ρ σ := hsub (by simp)
    rcases σ with _ | ⟨a, _ | ⟨b, σ⟩⟩
    · exact mem_iUnion.2 ⟨0, hmem⟩
    · have ha : a = p j := by simpa using hσ a (by simp)
      subst ha
      exact mem_iUnion.2 ⟨j + 1, hmem⟩
    · simp at hlen
  -- `{1/j, z}` 压缩成 `(z)`，所以 `1/j ∈ ρ((z))`。
  have hpz : ∀ j, p j ∈ ρ [z] := by
    intro j
    obtain ⟨σ, hlen, hσ, hsub⟩ := hS {p j, z} (Finset.card_le_two)
    have hz' : z ∈ ρ σ := hsub (by simp)
    have hp' : p j ∈ ρ σ := hsub (by simp)
    rcases σ with _ | ⟨a, _ | ⟨b, σ⟩⟩
    · exact absurd (mem_iUnion.2 ⟨0, hz'⟩) hz
    · have ha : a = p j ∨ a = z := by simpa using hσ a (by simp)
      rcases ha with rfl | rfl
      · exact absurd (mem_iUnion.2 ⟨j + 1, hz'⟩) hz
      · exact hp'
    · simp at hlen
  -- `ρ((z))` 含有每个 `1/j`，是无穷集，矛盾。
  exact infinite_of_injective_forall_mem hp hpz (hfin [z] (by simp))

/-! ## 命题 44.4 第 3 条 -/

section Pair

variable {α : Type u} {r : α → α → Prop}

open Classical in
/-- 命题 44.4 第 3 条：`k_x(y)`，满足 `e_x(k) = y` 的最小的 `k`（没有时取 `0`）。 -/
noncomputable def rankOf (e : α → ℕ → α) (x y : α) : ℕ :=
  if h : ∃ k, e x k = y then Nat.find h else 0

open Classical in
/-- 命题 44.4 第 3 条：方案 `ρ`。`ρ(∅) = ∅`，`ρ((x)) = {x}`；`y ≺ x` 时
`ρ((x, y)) = {x} ∪ {e_x(0), …, e_x(k_x(y))}`，否则 `ρ((x, y)) = {x, y}`。 -/
noncomputable def pairScheme (r : α → α → Prop) (e : α → ℕ → α) : List α → Set α
  | [] => ∅
  | [x] => {x}
  | [x, y] => if r y x then insert x (e x '' Iic (rankOf e x y)) else {x, y}
  | _ => ∅

/-- 命题 44.4 第 3 条的证明所用：非空有限集在良序 `≺` 下有最大元。对元素个数归纳。 -/
theorem exists_max_wrt [IsWellOrder α r] (S : Finset α) (hS : S.Nonempty) :
    ∃ x ∈ S, ∀ w ∈ S, w = x ∨ r w x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS (by simp)
  | insert a S _ ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, by simp, fun w hw => Or.inl (by simpa using hw)⟩
    obtain ⟨x, hx, hmax⟩ := ih hne
    rcases trichotomous_of r a x with h | h | h
    · refine ⟨x, Finset.mem_insert_of_mem hx, fun w hw => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact Or.inr h
      · exact hmax w hw
    · refine ⟨x, Finset.mem_insert_of_mem hx, fun w hw => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact Or.inl h
      · exact hmax w hw
    · refine ⟨a, Finset.mem_insert_self a S, fun w hw => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact Or.inl rfl
      · rcases hmax w hw with rfl | h'
        · exact Or.inr h
        · exact Or.inr (_root_.trans h' h)

/-- 命题 44.4 第 3 条的证明的第二段：设 `≺` 是良序，`e_x` 的值域包含 `I_x`。则 `ρ` 是大小为 `2` 的单调压缩方案。
`x` 是 `S` 在 `≺` 下的最大元，`y` 是 `S \ {x}` 中 `k_x` 值最大的点，交出 `(x, y)`。 -/
theorem isMonotoneScheme_pairScheme [IsWellOrder α r] (e : α → ℕ → α)
    (he : ∀ x y, r y x → ∃ k, e x k = y) : IsMonotoneScheme 2 (pairScheme r e) := by
  classical
  refine ⟨fun σ _ => ?_, fun S => ?_⟩
  · rcases σ with _ | ⟨x, _ | ⟨y, _ | ⟨w, σ⟩⟩⟩
    · simp [pairScheme]
    · simp [pairScheme]
    · simp only [pairScheme]
      split_ifs
      · exact ((finite_Iic _).image _).insert x
      · exact (finite_singleton y).insert x
    · simp [pairScheme]
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨[], by simp, by simp, by simp⟩
    obtain ⟨x, hxS, hmax⟩ := exists_max_wrt (r := r) S hS
    rcases (S.erase x).eq_empty_or_nonempty with he' | hne
    · -- `S = {x}`：交出 `(x)`。
      refine ⟨[x], by simp, by simpa using hxS, fun w hw => ?_⟩
      have : w = x := by
        by_contra h
        have : w ∈ S.erase x := Finset.mem_erase.2 ⟨h, hw⟩
        simp [he'] at this
      simp [pairScheme, this]
    · obtain ⟨y, hyS', hymax⟩ := Finset.exists_max_image (S.erase x) (rankOf e x) hne
      have hyS := Finset.mem_of_mem_erase hyS'
      have hyx : r y x := (hmax y hyS).resolve_left (Finset.ne_of_mem_erase hyS')
      refine ⟨[x, y], by simp, ?_, fun w hw => ?_⟩
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact hxS
        · exact hyS
      · simp only [pairScheme, hyx, ↓reduceIte]
        by_cases hwx : w = x
        · exact Or.inl hwx
        · -- `w ≺ x`，`w = e_x(k_x(w))`，并且 `k_x(w) ≤ k_x(y)`。
          have hwS' : w ∈ S.erase x := Finset.mem_erase.2 ⟨hwx, hw⟩
          have hex : ∃ k, e x k = w := he x w ((hmax w hw).resolve_left hwx)
          refine Or.inr ⟨rankOf e x w, hymax w hwS', ?_⟩
          simp only [rankOf, hex, ↓reduceDIte]
          exact Nat.find_spec hex

end Pair

/-- 命题 44.4 第 3 条的证明的第一段：设 `≺` 是 `[0, 1]` 上的良序，每个元素前面只有可数多个元素。则可以同时为每个
`x` 取定 `I_x` 的一个编号 `e_x`。取双射 `[0, 1] → [0, 1]^ℕ`（由 Mathlib 的 `Cardinal.mk_Icc_real` 和
`Cardinal.continuum_power_aleph0`），把 `≺` 搬到 `[0, 1]^ℕ` 上；`I_x` 非空时，`e_x` 是从 `ℕ` 映满 `I_x` 的函数中
最小的一个（`WellFounded.min`）。 -/
theorem exists_enum {r : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 → Prop} [IsWellOrder (Icc (0 : ℝ) 1) r]
    (hr : ∀ x, IsCountable (seg r x)) :
    ∃ e : Icc (0 : ℝ) 1 → ℕ → Icc (0 : ℝ) 1, ∀ x y, r y x → ∃ k, e x k = y := by
  classical
  obtain ⟨b⟩ : Nonempty (Icc (0 : ℝ) 1 ≃ (ℕ → Icc (0 : ℝ) 1)) := by
    rw [← Cardinal.eq, ← Cardinal.power_def, Cardinal.mk_nat, Cardinal.mk_Icc_real zero_lt_one,
      Cardinal.continuum_power_aleph0]
  -- 搬到 `[0, 1]^ℕ` 上的良序。
  have hwf : WellFounded fun f g : ℕ → Icc (0 : ℝ) 1 => r (b.symm f) (b.symm g) :=
    InvImage.wf _ IsWellOrder.wf
  have hne : ∀ x, (seg r x).Nonempty → {f : ℕ → Icc (0 : ℝ) 1 | range f = seg r x}.Nonempty := by
    intro x hx
    obtain ⟨f, hf⟩ := (countable_of_isCountable (hr x)).exists_eq_range hx
    exact ⟨f, hf.symm⟩
  refine ⟨fun x => if h : (seg r x).Nonempty then hwf.min _ (hne x h) else fun _ => x,
    fun x y hyx => ?_⟩
  have h : (seg r x).Nonempty := ⟨y, hyx⟩
  have hmem : range (hwf.min _ (hne x h)) = seg r x := hwf.min_mem _ (hne x h)
  have hy : y ∈ range (hwf.min _ (hne x h)) := by rw [hmem]; exact hyx
  obtain ⟨k, hk⟩ := hy
  exact ⟨k, by simp only [h, ↓reduceDIte]; exact hk⟩

/-- 命题 44.4 第 3 条：设 `[0, 1]` 有一个良序 `≺`，其中每个元素前面只有可数多个元素。则 `[[0, 1]]^{<ω}` 有
大小为 `2` 的单调压缩方案。 -/
theorem scheme_two_of_wellOrder {r : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 → Prop}
    [IsWellOrder (Icc (0 : ℝ) 1) r] (hr : ∀ x, IsCountable (seg r x)) :
    ∃ ρ : List (Icc (0 : ℝ) 1) → Set (Icc (0 : ℝ) 1), IsMonotoneScheme 2 ρ := by
  obtain ⟨e, he⟩ := exists_enum hr
  exact ⟨pairScheme r e, isMonotoneScheme_pairScheme e he⟩

end AC.Ch44
