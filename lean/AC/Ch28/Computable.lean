import Mathlib.Computability.PartrecCode
import Mathlib.Computability.RE
import AC.Ch28.Trees

/-!
# 第 28 章 没有可计算枝的二叉树（例 28.3）

程序是 Mathlib 的 `Nat.Partrec.Code`，第 `e` 个程序是 `Denumerable.ofNat Code e`，它在输入 `n` 上的
计算是 `eval`，输出属于部分值 `eval c n`。`evaln s c n` 是以 `s` 为界的计算，结果是 `Option ℕ`：
计算中出现不小于 `s` 的数时结果是 `none`，`some v` 表示在这个界之内停机并输出 `v`。界变大时已得到的
输出不变（`evaln_mono`），停机的计算在某个界上得到输出（`evaln_complete`）。可计算集合是 Mathlib 的
`ComputablePred`，可计算函数是 `Computable`。

* 例 28.3 的前一段：`no_computable_separation`，没有可计算集合把 `A` 和 `B` 分开。
* 例 28.3 的后一段：`sepTree`、`exists_computable_tree_without_computable_branch`。

正文的树用同时运行全部程序所得的枚举 `a`、`b` 写出；这里直接用 `evaln`：以 `|τ|` 为界，程序 `n`
在输入 `n` 上停机并输出 `0` 时 `τ(n) = 1`，输出 `1` 时 `τ(n) = 0`。
-/

namespace AC.Ch28

open Nat.Partrec (Code)

/-- 例 28.3：程序 `e` 在输入 `e` 上停机并输出 `v`。`v = 0` 时 `e ∈ A`，`v = 1` 时 `e ∈ B`。 -/
def HaltsWith (e v : ℕ) : Prop := v ∈ (Denumerable.ofNat Code e).eval e

/-- 例 28.3：没有可计算集合 `C` 把 `A` 和 `B` 分开，即 `A ⊆ C` 而 `B ∩ C = ∅`。照正文：取一个程序 `e₀`，
它在输入 `x` 上，`x ∈ C` 时输出 `1`，否则输出 `0`，再看 `e₀` 在输入 `e₀` 上的输出。 -/
theorem no_computable_separation :
    ¬ ∃ C : ℕ → Prop, ComputablePred C ∧ (∀ e, HaltsWith e 0 → C e) ∧
      (∀ e, HaltsWith e 1 → ¬ C e) := by
  rintro ⟨C, hC, hA, hB⟩
  obtain ⟨b, hb, rfl⟩ := ComputablePred.computable_iff.1 hC
  -- `χ(x) = 1` 当 `x ∈ C`，否则 `χ(x) = 0`；它可计算，有程序 `c` 计算它。
  have hχ : Computable fun x => cond (b x) 1 0 :=
    Computable.cond hb (Computable.const 1) (Computable.const 0)
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hχ)
  have he₀ : Denumerable.ofNat Code (Encodable.encode c) = c := Denumerable.ofNat_encode c
  have hval : ∀ v, HaltsWith (Encodable.encode c) v ↔ v = cond (b (Encodable.encode c)) 1 0 := by
    intro v
    simp only [HaltsWith, he₀, hc]
    exact Part.mem_some_iff
  cases h : b (Encodable.encode c)
  · exact absurd (hA _ ((hval 0).2 (by simp [h]))) (by simp [h])
  · exact hB _ ((hval 1).2 (by simp [h])) (by simp [h])

/-- 例 28.3 的树 `T`：0-1 序列 `τ`，对小于 `τ` 的长度的 `n`，以 `|τ|` 为界，程序 `n` 在输入 `n` 上
停机并输出 `0` 时 `τ(n) = 1`，输出 `1` 时 `τ(n) = 0`。 -/
def sepTree : Set (List ℕ) :=
  {τ | (∀ c ∈ τ, c ≤ 1) ∧ ∀ n (hn : n < τ.length),
    (Code.evaln τ.length (Denumerable.ofNat Code n) n = some 0 → τ[n] = 1) ∧
    (Code.evaln τ.length (Denumerable.ofNat Code n) n = some 1 → τ[n] = 0)}

/-- 例 28.3：判定 `τ ∈ T` 的布尔函数，逐个检查 `n < |τ|`。 -/
def sepTreeCheck (τ : List ℕ) : Bool :=
  (List.range τ.length).findIdx (fun n =>
    !(decide (τ.getD n 0 ≤ 1) &&
      (!decide (Code.evaln τ.length (Denumerable.ofNat Code n) n = some 0) || τ.getD n 0 == 1) &&
      (!decide (Code.evaln τ.length (Denumerable.ofNat Code n) n = some 1) || τ.getD n 0 == 0)))
    == τ.length

/-- 例 28.3：在 `0, …, n-1` 中找第一个满足 `P` 的数，结果是 `n` 当且仅当它们都不满足 `P`。 -/
theorem findIdx_range_eq_iff (n : ℕ) (P : ℕ → Bool) :
    (List.range n).findIdx P = n ↔ ∀ i < n, P i = false := by
  have h := List.findIdx_eq_length (p := P) (xs := List.range n)
  rw [List.length_range] at h
  rw [h]
  simp [List.mem_range]

/-- 例 28.3：`n < |τ|` 时 `τ.getD n 0` 是 `τ` 的第 `n` 项。 -/
theorem getD_of_lt {τ : List ℕ} {n : ℕ} (hn : n < τ.length) : τ.getD n 0 = τ[n] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]

/-- 例 28.3：`sepTreeCheck` 判定的正是 `T`。 -/
theorem sepTreeCheck_iff (τ : List ℕ) : sepTreeCheck τ = true ↔ τ ∈ sepTree := by
  simp only [sepTreeCheck, beq_iff_eq, findIdx_range_eq_iff]
  simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro h
    refine ⟨fun c hc => ?_, fun n hn => ?_⟩
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hc
      have := (h n hn).1.1
      rwa [getD_of_lt hn] at this
    · obtain ⟨⟨-, h0⟩, h1⟩ := h n hn
      rw [getD_of_lt hn] at h0 h1
      exact ⟨fun he => h0.resolve_left (not_not.2 he), fun he => h1.resolve_left (not_not.2 he)⟩
  · rintro ⟨hbin, h⟩ n hn
    rw [getD_of_lt hn]
    refine ⟨⟨hbin _ (List.getElem_mem hn), ?_⟩, ?_⟩
    · by_cases he : Code.evaln τ.length (Denumerable.ofNat Code n) n = some 0
      · exact Or.inr ((h n hn).1 he)
      · exact Or.inl he
    · by_cases he : Code.evaln τ.length (Denumerable.ofNat Code n) n = some 1
      · exact Or.inr ((h n hn).2 he)
      · exact Or.inl he

/-- 例 28.3：`T` 是可计算集合。 -/
theorem sepTree_computable : ComputablePred (· ∈ sepTree) := by
  refine ComputablePred.computable_iff.2 ⟨sepTreeCheck, ?_, funext fun τ => ?_⟩
  · have hlen : Primrec fun x : List ℕ × ℕ => x.1.length := Primrec.list_length.comp Primrec.fst
    have hget : Primrec fun x : List ℕ × ℕ => x.1.getD x.2 0 :=
      (Primrec.list_getD 0).comp Primrec.fst Primrec.snd
    have hev : Primrec fun x : List ℕ × ℕ =>
        Code.evaln x.1.length (Denumerable.ofNat Code x.2) x.2 :=
      Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair hlen ((Primrec.ofNat Code).comp Primrec.snd)) Primrec.snd)
    have hok : Primrec fun x : List ℕ × ℕ =>
        !(decide (x.1.getD x.2 0 ≤ 1) &&
          (!decide (Code.evaln x.1.length (Denumerable.ofNat Code x.2) x.2 = some 0) || x.1.getD x.2 0 == 1) &&
          (!decide (Code.evaln x.1.length (Denumerable.ofNat Code x.2) x.2 = some 1) ||
            x.1.getD x.2 0 == 0)) := by
      refine Primrec.not.comp (Primrec.and.comp (Primrec.and.comp ?_ ?_) ?_)
      · exact (Primrec.nat_le.comp hget (Primrec.const 1)).decide
      · exact Primrec.or.comp (Primrec.not.comp (Primrec.eq.comp hev (Primrec.const (some 0))).decide)
          (Primrec.beq.comp hget (Primrec.const 1))
      · exact Primrec.or.comp (Primrec.not.comp (Primrec.eq.comp hev (Primrec.const (some 1))).decide)
          (Primrec.beq.comp hget (Primrec.const 0))
    refine Primrec.to_comp ?_
    exact Primrec.beq.comp
      (Primrec.list_findIdx (Primrec.list_range.comp Primrec.list_length) hok.to₂)
      Primrec.list_length
  · exact propext (sepTreeCheck_iff τ).symm

/-- 例 28.3：`T` 对取前段封闭，是一棵二叉树。较短的序列用较小的界，界较小时得到的输出在界
较大时不变（`evaln_mono`）。 -/
theorem sepTree_isTree : IsTree sepTree ∧ IsBinary sepTree := by
  refine ⟨fun σ τ hpre ⟨hbin, h⟩ => ⟨fun c hc => hbin c (hpre.subset hc), fun n hn => ?_⟩,
    fun τ hτ => hτ.1⟩
  have hn' : n < τ.length := lt_of_lt_of_le hn hpre.length_le
  have heq : σ[n] = τ[n] := hpre.getElem hn
  have mono : ∀ v, Code.evaln σ.length (Denumerable.ofNat Code n) n = some v →
      Code.evaln τ.length (Denumerable.ofNat Code n) n = some v := fun v hv =>
    Code.evaln_mono hpre.length_le hv
  exact ⟨fun he => heq ▸ (h n hn').1 (mono 0 he), fun he => heq ▸ (h n hn').2 (mono 1 he)⟩

/-- 例 28.3：`T` 有无穷多个元素。对每个长度 `ℓ`，令 `τ(n) = 1` 当且仅当以 `ℓ` 为界，程序 `n` 在
输入 `n` 上停机并输出 `0`，这个 `τ` 属于 `T`。 -/
theorem sepTree_infinite : sepTree.Infinite := by
  classical
  let τ : ℕ → List ℕ := fun ℓ =>
    pre (fun n => if Code.evaln ℓ (Denumerable.ofNat Code n) n = some 0 then 1 else 0) ℓ
  refine Set.infinite_of_injective_forall_mem (f := τ) (fun a b h => ?_) fun ℓ => ?_
  · simpa [τ] using congrArg List.length h
  · refine ⟨fun c hc => ?_, fun n hn => ?_⟩
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hc
      simp only [τ, getElem_pre]
      split_ifs <;> omega
    · simp only [τ, length_pre, getElem_pre]
      refine ⟨fun he => by rw [ite_eq_left he], fun he => ?_⟩
      rw [ite_eq_right (by rw [he]; simp)]

/-- 例 28.3：`T` 的每条枝 `g` 给出把 `A` 和 `B` 分开的集合 `{n : g(n) = 1}`。 -/
theorem sepTree_branch_separates {g : ℕ → ℕ} (hg : IsBranch sepTree g) :
    (∀ e, HaltsWith e 0 → g e = 1) ∧ (∀ e, HaltsWith e 1 → g e ≠ 1) := by
  -- 程序 `e` 在输入 `e` 上输出 `v` 时，以某个 `s` 为界就得到输出 `v`；取 `ℓ = s + e + 1`。
  have at_stage : ∀ e v, HaltsWith e v → ∃ ℓ, ∃ (h : e < (pre g ℓ).length),
      Code.evaln (pre g ℓ).length (Denumerable.ofNat Code e) e = some v := by
    intro e v hv
    obtain ⟨s, hs⟩ := Code.evaln_complete.1 hv
    refine ⟨s + e + 1, by simp; omega, ?_⟩
    simp only [length_pre]
    exact Code.evaln_mono (by omega) hs
  refine ⟨fun e he => ?_, fun e he h1 => ?_⟩
  · obtain ⟨ℓ, hℓ, hs⟩ := at_stage e 0 he
    simpa using ((hg ℓ).2 e hℓ).1 hs
  · obtain ⟨ℓ, hℓ, hs⟩ := at_stage e 1 he
    have := ((hg ℓ).2 e hℓ).2 hs
    simp only [getElem_pre] at this
    omega

/-- 例 28.3：有一棵可计算的、有无穷多个元素的二叉树 `T`，它没有可计算的枝。所以在全体可计算集合
组成的 ω 模型 `REC` 中，`T` 是一棵有无穷多个元素而没有枝的二叉树，弱 Kőnig 引理不成立。 -/
theorem exists_computable_tree_without_computable_branch :
    ∃ T : Set (List ℕ), IsTree T ∧ IsBinary T ∧ ComputablePred (· ∈ T) ∧ T.Infinite ∧
      ∀ g, IsBranch T g → ¬ Computable g := by
  refine ⟨sepTree, sepTree_isTree.1, sepTree_isTree.2, sepTree_computable, sepTree_infinite,
    fun g hg hcomp => no_computable_separation ⟨fun e => g e = 1, ?_, ?_, ?_⟩⟩
  · exact ComputablePred.computable_iff.2 ⟨fun e => g e == 1,
      (Primrec.beq.to_comp.comp hcomp (Computable.const 1)), funext fun e => by simp⟩
  · exact (sepTree_branch_separates hg).1
  · exact (sepTree_branch_separates hg).2

end AC.Ch28
