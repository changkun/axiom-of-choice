import AC.Ch24.Regularity

/-!
# Banach–Mazur 博弈（定理 24.5）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 第 1 条按正文的证明思路：II 刚出完招的局面 `q` 拒绝 `y`（`Rejects τ q y`）；每个 `y ∈ B` 都被
  某个局面拒绝（`exists_rejects`）；被同一个局面拒绝的点组成无处稠密集（`isNowhereDense_rejects`）；
  局面可数，用 Mathlib 给 `List NEList` 的编码排成一列。I 沿着 `y` 出招时，正文取编号最小的
  可行的招，这里用 `Classical.choose` 取一个。
* 第 2 条按正文的证明思路：设 I 的必胜策略 `σ` 的第一招是 `s`。II 在 `G**(N_s \ B)` 中一边下，
  一边在旁边模拟一盘 I 服从 `σ` 的 `G**(B)`（`shadowStrategy`）：新的一盘 I 的第一招 `t₀` 与 `s`
  互不为开头时她已经赢了；否则旁边那盘的前三招 `s`、`d`、`e₁` 与新的一盘的前两招接起来相同
  （`openingReply_spec`），以后两盘的招互相抄写。她因此必胜，再用第 1 条。
-/

namespace AC.Ch24

open AC.Ch14

/-! ## 基本开集与有限序列的接法 -/

/-- 定理 24.5 的证明所用：`x ∈ N_w` 当且仅当 `x` 的前 `|w|` 项依次是 `w` 的各项。 -/
theorem mem_basicOpen_iff {M : Type*} {x : ℕ → M} {w : List M} :
    x ∈ basicOpen w ↔ ∀ i (h : i < w.length), x i = w[i] := by
  simp only [basicOpen, Set.mem_ofPred_eq]
  constructor
  · intro h i hi
    have := congrArg (fun l : List M => l[i]?) h
    simp only [restrict, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      List.getElem?_eq_getElem hi, Option.some.injEq] at this
    exact this
  · intro h
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [restrict, List.getElem_map, List.getElem_range]
    exact h i h2

/-- 定理 24.5 的证明所用：`s` 是 `s'` 的开头时，`N_{s'} ⊆ N_s`。 -/
theorem basicOpen_anti {M : Type*} {s s' : List M} (h : s <+: s') : basicOpen s' ⊆ basicOpen s := by
  intro x hx
  rw [mem_basicOpen_iff] at hx ⊢
  intro i hi
  rw [hx i (lt_of_lt_of_le hi h.length_le), h.getElem hi]

/-- 定理 24.5 的证明所用：基本开集是开集。 -/
theorem isOpen_basicOpen {M : Type*} [TopologicalSpace M] [DiscreteTopology M] (s : List M) :
    IsOpen (basicOpen s) := by
  rw [isOpen_iff_basicOpen]
  intro x hx
  refine ⟨s.length, ?_⟩
  have : restrict x s.length = s := hx
  rw [this]

/-- 定理 24.5 的证明所用：`N_s` 非空，它含有在 `s` 之后全取 `0` 的序列。 -/
theorem getD_mem_basicOpen (s : List ℕ) : (fun i => s.getD i 0) ∈ basicOpen s := by
  rw [mem_basicOpen_iff]
  intro i hi
  exact List.getD_eq_getElem _ _ hi

/-- 定理 24.5 的证明所用：`m ≤ n` 时 `x↾m` 是 `x↾n` 的开头。 -/
theorem restrict_prefix {M : Type*} (x : ℕ → M) {m n : ℕ} (h : m ≤ n) :
    restrict x m <+: restrict x n := by
  have : restrict x m = (restrict x n).take m := by
    simp only [restrict]
    rw [← List.map_take, List.take_range, min_eq_left h]
  rw [this]
  exact List.take_prefix _ _

/-- 定理 24.5 的证明所用：局面 `q` 中各招依次接起来的有限序列 `q*`。 -/
def flat (q : List NEList) : List ℕ := q.flatMap Subtype.val

/-- 定理 24.5 的证明所用：`(p↾(n+1))* = (p↾n)* ⌢ p(n)`。 -/
theorem flat_restrict_succ (p : ℕ → NEList) (n : ℕ) :
    flat (restrict p (n + 1)) = flat (restrict p n) ++ (p n).1 := by
  simp [flat, restrict_succ, List.flatMap_append]

/-- 定理 24.5 的证明所用：各招非空，`(p↾n)*` 的长度至少是 `n`。 -/
theorem length_flat_restrict (p : ℕ → NEList) (n : ℕ) : n ≤ (flat (restrict p n)).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [flat_restrict_succ, List.length_append]
    have := List.length_pos_of_ne_nil (p n).2
    omega

/-- 定理 24.5 的证明所用：`m ≤ n` 时 `(p↾m)*` 是 `(p↾n)*` 的开头。 -/
theorem flat_restrict_prefix (p : ℕ → NEList) {m n : ℕ} (h : m ≤ n) :
    flat (restrict p m) <+: flat (restrict p n) := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih =>
    rw [flat_restrict_succ]
    exact ih.trans (List.prefix_append _ _)

/-- 定理 24.5 的证明所用：各招接起来的序列 `concatPlay p` 以每个 `(p↾n)*` 开头。 -/
theorem concatPlay_mem_basicOpen (p : ℕ → NEList) (n : ℕ) :
    concatPlay p ∈ basicOpen (flat (restrict p n)) := by
  rw [mem_basicOpen_iff]
  intro i hi
  -- `concatPlay p i` 读自 `(p↾(i+1))*`；两个序列都是 `(p↾max n (i+1))*` 的开头。
  have hc : concatPlay p i = (flat (restrict p (i + 1))).getD i 0 := by
    simp [concatPlay, flat, restrict, List.flatMap_map]
  have hi' : i < (flat (restrict p (i + 1))).length :=
    lt_of_lt_of_le (Nat.lt_succ_self i) (length_flat_restrict p (i + 1))
  have h1 := flat_restrict_prefix p (le_max_left n (i + 1))
  have h2 := flat_restrict_prefix p (le_max_right n (i + 1))
  rw [hc, List.getD_eq_getElem _ _ hi', h2.getElem hi', h1.getElem hi]

/-! ## 定理 24.5 第 1 条 -/

/-- 定理 24.5 第 1 条的证明：II 刚出完招的局面 `q`（长度为偶数）拒绝 `y`：`q*` 是 `y` 的开头，
但 I 下一招不论出什么，`τ` 的应答都使接起来的序列不再是 `y` 的开头。 -/
def Rejects (τ : StrategyII NEList) (q : List NEList) (y : ℕ → ℕ) : Prop :=
  Even q.length ∧ y ∈ basicOpen (flat q) ∧
    ∀ (t : NEList) (h : Odd (q ++ [t]).length), y ∉ basicOpen (flat (q ++ [t, τ ⟨q ++ [t], h⟩]))

/-- 定理 24.5 第 1 条的证明：`τ` 是 II 的必胜策略时，每个 `y ∈ B` 都被某个局面拒绝。否则 I 可以
沿着 `y` 一直出招，得到服从 `τ` 的对局，它接起来就是 `y ∈ B`。 -/
theorem exists_rejects {B : Set (ℕ → ℕ)} {τ : StrategyII NEList}
    (hτ : IsWinningII (bmSet B) τ) {y : ℕ → ℕ} (hy : y ∈ B) : ∃ q, Rejects τ q y := by
  classical
  by_contra hno
  push Not at hno
  -- I 的规则：有沿着 `y` 的招时取一个，否则出 `⟨0⟩`。
  let moveI : List NEList → NEList := fun q =>
    if h : ∃ t : NEList, ∃ h : Odd (q ++ [t]).length,
        y ∈ basicOpen (flat (q ++ [t, τ ⟨q ++ [t], h⟩])) then Classical.choose h
    else ⟨[0], by simp⟩
  let next : List NEList → NEList := fun q =>
    if h : Odd q.length then τ ⟨q, h⟩ else moveI q
  let x := seqOf next
  have hodd : ∀ k, x (2 * k + 1) = τ (posII x k) := fun k => by
    change seqOf next (2 * k + 1) = _
    rw [seqOf_eq]
    exact dite_eq_left (by rw [length_restrict]; exact odd_two_mul_add_one k)
  have heven : ∀ k, x (2 * k) = moveI (restrict x (2 * k)) := fun k => by
    change seqOf next (2 * k) = _
    rw [seqOf_eq]
    exact dite_eq_right (by rw [length_restrict, Nat.not_odd_iff_even]; exact even_two_mul k)
  -- 对 `k` 归纳：`(x↾2k)*` 是 `y` 的开头。
  have hpre : ∀ k, y ∈ basicOpen (flat (restrict x (2 * k))) := by
    intro k
    induction k with
    | zero => simp [basicOpen, flat, restrict]
    | succ k ih =>
      set q := restrict x (2 * k) with hq
      have hqe : Even q.length := by rw [hq, length_restrict]; exact even_two_mul k
      -- `q` 不拒绝 `y`，所以有沿着 `y` 的招。
      have hex : ∃ t : NEList, ∃ h : Odd (q ++ [t]).length,
          y ∈ basicOpen (flat (q ++ [t, τ ⟨q ++ [t], h⟩])) := by
        have := hno q
        simp only [Rejects, not_and, not_forall, not_not] at this
        exact this hqe ih
      have hx0 : x (2 * k) = Classical.choose hex := by
        rw [heven k]
        exact dite_eq_left hex
      obtain ⟨hodd', hmem⟩ := Classical.choose_spec hex
      have hr1 : restrict x (2 * k + 1) = q ++ [Classical.choose hex] := by
        rw [restrict_succ, hx0]
      have hx1 : x (2 * k + 1) = τ ⟨q ++ [Classical.choose hex], hodd'⟩ := by
        rw [hodd k]
        exact congrArg τ (Subtype.ext hr1)
      have hr2 : restrict x (2 * (k + 1)) =
          q ++ [Classical.choose hex, τ ⟨q ++ [Classical.choose hex], hodd'⟩] := by
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, restrict_succ, hr1, hx1]
        simp
      rw [hr2]
      exact hmem
  -- 所以 `x` 接起来就是 `y`。
  have hxy : concatPlay x = y := by
    funext j
    have hlen : j < (flat (restrict x (2 * (j + 1)))).length :=
      lt_of_lt_of_le (by omega) (length_flat_restrict x (2 * (j + 1)))
    rw [(mem_basicOpen_iff.1 (concatPlay_mem_basicOpen x _)) j hlen,
      (mem_basicOpen_iff.1 (hpre (j + 1))) j hlen]
  -- `x` 服从 `τ`，接起来属于 `B`，与 `τ` 必胜矛盾。
  exact hτ x hodd (show concatPlay x ∈ B by rw [hxy]; exact hy)

/-- 定理 24.5 第 1 条的证明：被同一个局面 `q` 拒绝的点组成无处稠密集。 -/
theorem isNowhereDense_rejects (τ : StrategyII NEList) (q : List NEList) :
    IsNowhereDense {y | Rejects τ q y} := by
  rw [IsNowhereDense, Set.eq_empty_iff_forall_notMem]
  intro y hy
  -- 有 `n` 使 `N_u ⊆ int cl R`，`u = y↾n`。
  obtain ⟨n, hn⟩ := isOpen_iff_basicOpen.1 isOpen_interior y hy
  -- `N_u` 与 `R` 相交于某个 `z`。
  obtain ⟨z, hzu, hzR⟩ := mem_closure_iff.1 (interior_subset hy) _
    (isOpen_basicOpen (restrict y n)) (mem_basicOpen_restrict y n)
  obtain ⟨hqe, hzw, -⟩ := hzR
  -- `u' = z↾m` 同时延长 `u` 和 `w = q*`，并且比 `w` 长；I 出 `t`，使 `w⌢t = u'`。
  set w := flat q
  set m := n + w.length + 1
  set u' := restrict z m
  have hwu : w <+: u' := by
    have : restrict z w.length = w := hzw
    rw [← this]
    exact restrict_prefix z (by omega)
  have huu : restrict y n <+: u' := by
    have : restrict z (restrict y n).length = restrict y n := hzu
    rw [length_restrict] at this
    rw [← this]
    exact restrict_prefix z (by omega)
  have hd : u'.drop w.length ≠ [] := by
    rw [ne_eq, List.drop_eq_nil_iff, length_restrict]
    omega
  let t : NEList := ⟨u'.drop w.length, hd⟩
  have hodd : Odd (q ++ [t]).length := by
    rw [List.length_append, List.length_singleton]
    exact hqe.add_one
  let r := τ ⟨q ++ [t], hodd⟩
  -- `v = (q⌢t⌢r)* = u'⌢r`，`N_v ⊆ N_u ⊆ cl R`，`N_v` 非空。
  have hv : flat (q ++ [t, r]) = u' ++ r.1 := by
    have : flat (q ++ [t, r]) = w ++ u'.drop w.length ++ r.1 := by
      simp [w, flat, t, List.flatMap_append]
    rw [this, List.prefix_iff_eq_append.1 hwu]
  have hsub : basicOpen (flat (q ++ [t, r])) ⊆ closure {y | Rejects τ q y} := by
    rw [hv]
    exact (basicOpen_anti (huu.trans (List.prefix_append _ _))).trans
      (hn.trans interior_subset)
  -- `N_v` 中的点在 `cl R` 中，`N_v` 是开集，所以 `N_v` 与 `R` 相交于某个 `z'`；但 `z'` 被 `q` 拒绝，
  -- 不属于 `N_v`。
  obtain ⟨z', hz'v, hz'R⟩ := mem_closure_iff.1 (hsub (getD_mem_basicOpen _)) _
    (isOpen_basicOpen _) (getD_mem_basicOpen _)
  exact hz'R.2.2 t hodd hz'v

/-- 定理 24.5 第 1 条：如果 II 在 `G**(B)` 中有必胜策略，那么 `B` 是贫集。 -/
theorem banachMazurII : BanachMazurII := by
  rintro B ⟨τ, hτ⟩
  -- 局面可数：用 Mathlib 给 `List NEList` 的编码排成一列，第 `n` 个局面拒绝的 `B` 中的点组成
  -- 无处稠密集 `N n`。
  let N : ℕ → Set (ℕ → ℕ) := fun n =>
    match Encodable.decode (α := List NEList) n with
    | some q => {y | Rejects τ q y} ∩ B
    | none => ∅
  refine ⟨N, fun n => ?_, ?_⟩
  · simp only [N]
    split
    · exact (isNowhereDense_rejects τ _).mono Set.inter_subset_left
    · exact isNowhereDense_empty
  · ext y
    simp only [Set.mem_iUnion]
    constructor
    · intro hy
      obtain ⟨q, hq⟩ := exists_rejects hτ hy
      refine ⟨Encodable.encode q, ?_⟩
      simp only [N, Encodable.encodek]
      exact ⟨hq, hy⟩
    · rintro ⟨n, hn⟩
      simp only [N] at hn
      split at hn
      · exact hn.2
      · exact hn.elim

/-! ## 定理 24.5 第 2 条 -/

/-- 定理 24.5 第 2 条的证明所用：`s` 是 `t` 的真开头时 `t` 比 `s` 长。 -/
theorem length_lt_of_prefix_ne {s t : List ℕ} (h : s <+: t) (hne : s ≠ t) :
    s.length < t.length :=
  lt_of_le_of_ne h.length_le fun hl => hne (h.eq_of_length hl)

/-- 定理 24.5 第 2 条的证明所用：两个有限序列互不为开头时，以它们开头的基本开集不相交。 -/
theorem basicOpen_disjoint {s t : List ℕ} (hst : ¬ s <+: t) (hts : ¬ t <+: s) {x : ℕ → ℕ}
    (hs : x ∈ basicOpen s) (ht : x ∈ basicOpen t) : False := by
  have hs' : restrict x s.length = s := hs
  have ht' : restrict x t.length = t := ht
  rcases le_total s.length t.length with h | h
  · exact hst (hs' ▸ ht' ▸ restrict_prefix x h)
  · exact hts (ht' ▸ hs' ▸ restrict_prefix x h)

open Classical in
/-- 定理 24.5 第 2 条的证明：I 在旁边那盘棋中第一招出 `s` 以后，II 在那盘棋中的第一招 `d`：
I 在新的一盘中第一招出的 `t₀` 以 `s` 为真开头时是 `t₀` 去掉开头 `s` 剩下的部分，否则是 `⟨0⟩`。 -/
noncomputable def firstReply (s t₀ : NEList) : NEList :=
  if h : s.1 <+: t₀.1 ∧ s.1 ≠ t₀.1 then
    ⟨t₀.1.drop s.1.length, by
      rw [ne_eq, List.drop_eq_nil_iff, not_le]
      exact length_lt_of_prefix_ne h.1 h.2⟩
  else ⟨[0], by simp⟩

open Classical in
/-- 定理 24.5 第 2 条的证明：新的一盘中 II 的第一招。旁边那盘的前三招是 `s`、`d`、`e₁`，`e₁` 是 `σ`
对 `⟨s, d⟩` 的应答；她的第一招使新的一盘的前两招接起来等于旁边那盘的前三招接起来。 -/
noncomputable def openingReply (σ : StrategyI NEList) (s t₀ : NEList) : NEList :=
  if s.1 <+: t₀.1 ∧ s.1 ≠ t₀.1 then σ ⟨[s, firstReply s t₀], by simp⟩
  else if t₀.1 <+: s.1 then
    ⟨s.1.drop t₀.1.length ++ [0] ++ (σ ⟨[s, firstReply s t₀], by simp⟩).1, by simp⟩
  else ⟨[0], by simp⟩

/-- 定理 24.5 第 2 条的证明：`t₀` 与 `s` 有一个是另一个的开头时，`t₀ ⌢ r₀ = s ⌢ d ⌢ e₁`。 -/
theorem openingReply_spec (σ : StrategyI NEList) (s t₀ : NEList)
    (hcomp : s.1 <+: t₀.1 ∨ t₀.1 <+: s.1) :
    t₀.1 ++ (openingReply σ s t₀).1 =
      s.1 ++ ((firstReply s t₀).1 ++ (σ ⟨[s, firstReply s t₀], by simp⟩).1) := by
  unfold openingReply
  by_cases hA : s.1 <+: t₀.1 ∧ s.1 ≠ t₀.1
  · rw [ite_eq_left hA]
    have hdA : (firstReply s t₀).1 = t₀.1.drop s.1.length := by rw [firstReply, dite_eq_left hA]
    rw [hdA, ← List.append_assoc, List.prefix_iff_eq_append.1 hA.1]
  · rw [ite_eq_right hA]
    have hB : t₀.1 <+: s.1 := by
      rcases hcomp with h | h
      · by_cases heq : s.1 = t₀.1
        · rw [heq]
        · exact absurd ⟨h, heq⟩ hA
      · exact h
    rw [ite_eq_left hB]
    have hdB : (firstReply s t₀).1 = [0] := by rw [firstReply, dite_eq_right hA]
    rw [hdB]
    simp only [← List.append_assoc]
    rw [List.prefix_iff_eq_append.1 hB]

/-- 定理 24.5 第 2 条的证明：旁边那盘棋的局面，`⟨s, d, e₁⟩` 后面接上 `rest`。 -/
noncomputable def shadowPos (σ : StrategyI NEList) (s t₀ : NEList) (rest : List NEList) : List NEList :=
  [s, firstReply s t₀, σ ⟨[s, firstReply s t₀], by simp⟩] ++ rest

/-- 定理 24.5 第 2 条的证明：II 在 `G**(N_s \ B)` 中的策略，`s` 是 `σ` 的第一招。她在旁边模拟一盘
I 服从 `σ` 的 `G**(B)`：第一招用 `openingReply`，以后的每一招抄写 `σ` 在旁边那盘的局面上的应答，
那盘的局面是 `⟨s, d, e₁⟩` 后面接上新的一盘第 `2` 招以后的各招。 -/
noncomputable def shadowStrategy (σ : StrategyI NEList) : StrategyII NEList := fun P =>
  if h : P.1.length = 1 then openingReply σ (σ ⟨[], by simp⟩) (P.1.headD ⟨[0], by simp⟩)
  else σ ⟨shadowPos σ (σ ⟨[], by simp⟩) (P.1.headD ⟨[0], by simp⟩) (P.1.drop 2), by
    have h3 : 3 ≤ P.1.length := by
      obtain ⟨k, hk⟩ := P.2
      omega
    rw [shadowPos, List.length_append, List.length_drop]
    obtain ⟨k, hk⟩ := P.2
    exact ⟨k + 1, by simp; omega⟩⟩

/-- 定理 24.5 第 2 条：如果 I 在 `G**(B)` 中有必胜策略，那么有非空有限序列 `s`，使 `N_s \ B`
是贫集。设 I 的必胜策略 `σ` 的第一招是 `s`；II 在 `G**(N_s \ B)` 中用 `shadowStrategy σ` 必胜，
再用第 1 条。 -/
theorem banachMazurI : BanachMazurI := by
  classical
  rintro B ⟨σ, hσ⟩
  refine ⟨(σ ⟨[], by simp⟩).1, (σ ⟨[], by simp⟩).2,
    banachMazurII _ ⟨shadowStrategy σ, ?_⟩⟩
  intro x hx hxB
  obtain ⟨hxs, hxB⟩ := hxB
  set s := σ ⟨[], by simp⟩ with hs
  set t₀ := x 0 with ht₀
  set d := firstReply s t₀ with hd
  set e₁ := σ ⟨[s, d], by simp⟩ with he₁
  -- `x↾1 = ⟨t₀⟩`，`x 1` 是 II 的第一招。
  have hr1 : restrict x 1 = [t₀] := by simp [restrict, ht₀]
  have hx1 : x 1 = openingReply σ s t₀ := by
    have h := hx 0
    have hp : posII x 0 = ⟨[t₀], by simp⟩ := Subtype.ext hr1
    rw [hp] at h
    exact h
  -- `x` 接起来以 `t₀` 开头。
  have hxt : concatPlay x ∈ basicOpen t₀.1 := by
    have := concatPlay_mem_basicOpen x 1
    simpa [hr1, flat] using this
  by_cases hcomp : s.1 <+: t₀.1 ∨ t₀.1 <+: s.1
  swap
  · -- `t₀` 与 `s` 互不为开头：`x` 接起来不以 `s` 开头。
    push Not at hcomp
    exact basicOpen_disjoint hcomp.1 hcomp.2 hxs hxt
  -- 旁边那盘棋 `y = ⟨s, d, e₁, x 2, x 3, …⟩`。
  let y : ℕ → NEList := fun n =>
    match n with
    | 0 => s
    | 1 => d
    | 2 => e₁
    | n + 3 => x (n + 2)
  have hy : ∀ n, restrict y (n + 3) = [s, d, e₁] ++ (restrict x (n + 2)).drop 2 := by
    intro n
    induction n with
    | zero => simp [restrict, y, List.range_succ]
    | succ n ih =>
      rw [restrict_succ, ih, restrict_succ x (n + 2), List.drop_append_of_le_length
        (by rw [length_restrict]; omega)]
      simp [y]
  -- 新的一盘的前两招接起来，等于旁边那盘的前三招接起来。
  have hbase : flat (restrict x 2) = flat (restrict y 3) := by
    have hy3 : restrict y 3 = [s, d, e₁] := by simp [restrict, y, List.range_succ]
    have hx2 : restrict x 2 = [t₀, x 1] := by simp [restrict, ht₀, List.range_succ]
    rw [hy3, hx2, hx1]
    simp only [flat, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact openingReply_spec σ s t₀ hcomp
  have hflat : ∀ n, flat (restrict x (n + 2)) = flat (restrict y (n + 3)) := by
    intro n
    induction n with
    | zero => exact hbase
    | succ n ih =>
      rw [flat_restrict_succ x (n + 2), ih, show n + 1 + 3 = (n + 3) + 1 by ring,
        flat_restrict_succ y (n + 3)]
  -- 两盘棋接起来的序列相同。
  have hcat : concatPlay x = concatPlay y := by
    funext j
    have hlen : j < (flat (restrict x (j + 2))).length :=
      lt_of_lt_of_le (by omega) (length_flat_restrict x (j + 2))
    have h1 := (mem_basicOpen_iff.1 (concatPlay_mem_basicOpen x (j + 2))) j hlen
    have h2 := (mem_basicOpen_iff.1 (concatPlay_mem_basicOpen y (j + 3))) j (hflat j ▸ hlen)
    rw [h1, h2]
    congr 1
    exact hflat j
  -- 旁边那盘服从 `σ`。
  have hfol : FollowsI σ y := by
    intro k
    match k with
    | 0 => exact congrArg σ (Subtype.ext (by simp [posI, restrict]))
    | 1 => exact congrArg σ (Subtype.ext (by simp [posI, restrict, y, List.range_succ]))
    | k + 2 =>
      have hyk : y (2 * (k + 2)) = x (2 * (k + 1) + 1) := rfl
      rw [hyk, hx (k + 1)]
      have hlen : (posII x (k + 1)).1.length ≠ 1 := by simp [posII]
      have hhead : (posII x (k + 1)).1.headD ⟨[0], by simp⟩ = t₀ := by
        obtain ⟨l, hl⟩ := restrict_prefix x (show 1 ≤ 2 * (k + 1) + 1 by omega)
        show (restrict x (2 * (k + 1) + 1)).headD _ = _
        rw [← hl, hr1]
        rfl
      simp only [shadowStrategy, dite_eq_right hlen, hhead]
      refine congrArg σ (Subtype.ext ?_)
      show shadowPos σ s t₀ ((restrict x (2 * (k + 1) + 1)).drop 2) = restrict y (2 * (k + 2))
      rw [show 2 * (k + 2) = (2 * k + 1) + 3 by ring, hy (2 * k + 1)]
      rfl
  -- `y` 接起来属于 `B`，所以 `x` 接起来也属于 `B`，与 `x` 接起来属于 `N_s \ B` 矛盾。
  exact hxB (hcat ▸ hσ y hfol)

end AC.Ch24
