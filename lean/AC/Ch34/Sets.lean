import AC.Ch34.NF
import AC.Sec02
import AC.Ch30

/-!
# NF 给出的集合，NF 与 ZF 互不相容（定理 34.1、34.2）

两种写法。第一种是关于理论 `NF` 的陈述：`NF ⊢ σ`，`σ` 是正文的结论写成的句子。证明照
第 0.2 节的办法：先在 `NF` 的任意模型中验证 `σ` 成立，再由 Foundation 的完备性定理
`SetTheory.complete` 得到可证。在模型中用到的概括公理，每一条都写出它的公式，并由 Lean 检查
这个公式是分层的（`Stratified`）。

第二种是正文的论证本身，对任意一个结构进行：类型 `V` 和其上的二元谓词 `mem`，`mem x a` 读作
`x ∈ a`，与第 30 章相同。外延公理和论证用到的分层概括的实例都是假设，每个实例是一个值为命题的
定义，说"有集合，它的元素恰好是满足某条件的 `x`"。`V` 的子集不是 `V` 的元素，所以这里不用
Lean 的 `Set V` 构造结构中的集合。`NF` 的模型满足这些实例，见 `univInstance_of_model` 等。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch34

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open AC.Ch30 (Extensionality IsPair Pairing)

universe u

/-! ### 以概括实例为假设 -/

section Structure

variable {V : Type u} (mem : V → V → Prop)

/-- 定理 34.1 第 1 条用到的分层概括实例：`{x : x = x}`。 -/
def UnivInstance : Prop := ∃ v, ∀ x, mem x v ↔ x = x

/-- 定理 34.1 第 2 条用到的分层概括实例：`𝒫(a) = {x : ∀ w, w ∈ x → w ∈ a}`，参数 `a`。 -/
def PowerInstance : Prop := ∀ a, ∃ c, ∀ x, mem x c ↔ ∀ w, mem w x → mem w a

variable {mem}

/-- 定理 34.1 第 1 条：全集 `V = {x : x = x}` 存在，并且 `V ∈ V`。 -/
theorem univ_mem_self (hU : UnivInstance mem) : ∃ v, (∀ x, mem x v) ∧ mem v v := by
  obtain ⟨v, hv⟩ := hU
  -- `V` 本身是集合，所以 `V ∈ V`。
  exact ⟨v, fun x => (hv x).2 rfl, (hv v).2 rfl⟩

/-- 定理 34.1 第 4 条：`𝒫(V)` 存在并且等于 `V`。 -/
theorem power_univ_eq (hext : Extensionality mem) (hU : UnivInstance mem)
    (hP : PowerInstance mem) :
    ∃ v, (∀ x, mem x v) ∧ ∃ p, (∀ x, mem x p ↔ ∀ w, mem w x → mem w v) ∧ p = v := by
  obtain ⟨v, hv⟩ := hU
  have hv' : ∀ x, mem x v := fun x => (hv x).2 rfl
  obtain ⟨p, hp⟩ := hP v
  refine ⟨v, hv', p, hp, hext p v fun x => ⟨fun _ => hv' x, fun _ => ?_⟩⟩
  -- 每个集合的元素都属于 `V`，所以每个集合都是 `V` 的子集，属于 `𝒫(V)`。
  exact (hp x).2 fun w _ => hv' w

/-- 定理 34.2 第 1 条：没有集合恰好以不属于自己的集合为元素。只用逻辑。 -/
theorem no_russell_set : ¬∃ y, ∀ x, mem x y ↔ ¬mem x x := by
  rintro ⟨y, hy⟩
  exact iff_not_self (hy y)

/-- 定理 34.2 第 2 条：有全集 `V` 时，没有集合 `{x ∈ V : x ∉ x}`。 -/
theorem no_russell_set_in_univ (hU : ∃ v, ∀ x, mem x v) :
    ∃ v, (∀ x, mem x v) ∧ ¬∃ Y, ∀ x, mem x Y ↔ mem x v ∧ ¬mem x x := by
  obtain ⟨v, hv⟩ := hU
  refine ⟨v, hv, ?_⟩
  rintro ⟨Y, hY⟩
  -- 每个 `x` 都属于 `V`，所以条件与第 1 条中的条件等价。
  exact no_russell_set ⟨Y, fun x => (hY x).trans (and_iff_right (hv x))⟩

/-- 定理 34.2 第 2 条：有全集时，分离模式对公式 `x ∉ x` 的实例不成立，`X = V` 时它不成立。 -/
theorem not_separation_not_mem_self (hU : ∃ v, ∀ x, mem x v) :
    ¬∀ X, ∃ Y, ∀ x, mem x Y ↔ mem x X ∧ ¬mem x x := by
  intro h
  obtain ⟨v, hv, hno⟩ := no_russell_set_in_univ hU
  exact hno (h v)

/-- 定理 34.2 第 3 条：全集、配对公理和正则公理不能同时成立。由定理 0.2.3 的证明，配对公理和
正则公理推出 `V ∉ V`，而 `V ∈ V`。 -/
theorem false_of_univ_regularity (hU : UnivInstance mem) (hpair : Pairing mem)
    (hreg : ∀ x, (∃ y, mem y x) → ∃ y, mem y x ∧ ∀ z, mem z x → ¬mem z y) : False := by
  obtain ⟨v, -, hvv⟩ := univ_mem_self hU
  -- 配对公理给出 `{V}`，它非空。
  obtain ⟨s, hs⟩ := hpair v v
  have hvs : mem v s := (hs v).2 (Or.inl rfl)
  -- 正则公理给出 `{V}` 的一个元素 `y`，它与 `{V}` 没有公共元素；`y` 只能是 `V`。
  obtain ⟨y, hy, hdisj⟩ := hreg s ⟨v, hvs⟩
  have hyv : y = v := ((hs y).1 hy).elim id id
  -- `V ∈ V`，所以 `V` 是 `V` 与 `{V}` 的公共元素。
  exact hdisj v hvs (hyv ▸ hvv)

end Structure

/-! ### `NF` 的模型满足这些实例 -/

section model

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* NF]

/-- 定义 34.2：`NF` 的模型满足外延公理（第 30 章的写法）。 -/
lemma extensionality_of_model : Extensionality (V := V) (· ∈ ·) := ext_eval

/-- 定理 34.1 第 1 条：`x = x` 是分层公式（例 34.2 第 1 条），`NF` 的模型满足这个实例。 -/
lemma univInstance_of_model : UnivInstance (V := V) (· ∈ ·) := by
  obtain ⟨y, hy⟩ := comprehension_eval (V := V) (“x. x = x” : SetTheorySemiproposition 1)
    ⟨0, fun _ => 0, by simp⟩ (fun _ => Classical.arbitrary V)
  exact ⟨y, fun x => by simpa using hy x⟩

/-- 定理 34.1 第 2 条：`x = a ∨ x = b` 是分层公式，三个变元都在第 0 层；`NF` 的模型满足配对公理。 -/
lemma pairing_of_model : Pairing (V := V) (· ∈ ·) := by
  intro a b
  obtain ⟨y, hy⟩ := comprehension_eval (V := V) (“x. x = &0 ∨ x = &1” : SetTheorySemiproposition 1)
    ⟨0, fun _ => 0, by simp⟩ (fun i => if i = 0 then a else b)
  exact ⟨y, fun x => by simpa using hy x⟩

/-- 定理 34.1 第 2 条：`∀ w, w ∈ x → w ∈ a` 是分层公式（例 34.2 第 4 条），`NF` 的模型满足这个实例。 -/
lemma powerInstance_of_model : PowerInstance (V := V) (· ∈ ·) := by
  intro a
  obtain ⟨y, hy⟩ := comprehension_eval (V := V)
    (“x. ∀ w, w ∈ x → w ∈ &0” : SetTheorySemiproposition 1)
    ⟨1, fun _ => 1, ⟨0, by simp⟩⟩ (fun _ => a)
  exact ⟨y, fun x => by simpa using hy x⟩

end model

/-! ### 定理 34.1：`NF` 证明的句子 -/

/-- 定理 34.1 第 1 条：`NF` 证明全集存在，并且它属于自己。 -/
theorem nf_proves_univ : NF ⊢ (“∃ v, (∀ x, x ∈ v) ∧ v ∈ v” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff]
  exact univ_mem_self univInstance_of_model

/-- 定理 34.1 第 2 条：`NF` 证明空集存在，`{a, b}`、`⋃ a`、`𝒫(a)`、`a ∩ b`、`a ∖ b` 存在。每个集合由正文
写出的公式给出，Lean 检查公式是分层的。 -/
theorem nf_proves_basic_sets :
    NF ⊢ (“(∃ e, ∀ x, x ∉ e) ∧
      (∀ a b, ∃ c, ∀ x, x ∈ c ↔ x = a ∨ x = b) ∧
      (∀ a, ∃ c, ∀ x, x ∈ c ↔ ∃ y, x ∈ y ∧ y ∈ a) ∧
      (∀ a, ∃ c, ∀ x, x ∈ c ↔ ∀ w, w ∈ x → w ∈ a) ∧
      (∀ a b, ∃ c, ∀ x, x ∈ c ↔ x ∈ a ∧ x ∈ b) ∧
      (∀ a b, ∃ c, ∀ x, x ∈ c ↔ x ∈ a ∧ x ∉ b)” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp only [models_iff]
  simp
  refine ⟨?_, pairing_of_model, ?_, powerInstance_of_model, ?_, ?_⟩
  · -- 空集由 `x ≠ x` 给出，取 `τ(x) = 0`。
    obtain ⟨y, hy⟩ := comprehension_eval (V := V) (“x. x ≠ x” : SetTheorySemiproposition 1)
      ⟨0, fun _ => 0, by simp⟩ (fun _ => Classical.arbitrary V)
    exact ⟨y, fun x hx => by simpa using hy x |>.1 hx⟩
  · -- `⋃ a` 由例 34.2 第 3 条的公式给出。
    intro a
    obtain ⟨y, hy⟩ := comprehension_eval (V := V)
      (“x. ∃ y, x ∈ y ∧ y ∈ &0” : SetTheorySemiproposition 1)
      ⟨0, fun _ => 2, ⟨1, by simp⟩⟩ (fun _ => a)
    exact ⟨y, fun x => by simpa using hy x⟩
  · -- `a ∩ b`：取 `τ(x) = 0`，`τ(a) = τ(b) = 1`。
    intro a b
    obtain ⟨y, hy⟩ := comprehension_eval (V := V)
      (“x. x ∈ &0 ∧ x ∈ &1” : SetTheorySemiproposition 1)
      ⟨0, fun _ => 1, by simp⟩ (fun i => if i = 0 then a else b)
    exact ⟨y, fun x => by simpa using hy x⟩
  · -- `a ∖ b`：同样取 `τ(x) = 0`，`τ(a) = τ(b) = 1`。
    intro a b
    obtain ⟨y, hy⟩ := comprehension_eval (V := V)
      (“x. x ∈ &0 ∧ x ∉ &1” : SetTheorySemiproposition 1)
      ⟨0, fun _ => 1, by simp⟩ (fun i => if i = 0 then a else b)
    exact ⟨y, fun x => by simpa using hy x⟩

/-- 定理 34.1 第 3 条：`NF` 证明每个集合 `a` 有补集 `{x : x ∉ a}`（例 34.2 第 2 条）。 -/
theorem nf_proves_complement : NF ⊢ (“∀ a, ∃ c, ∀ x, x ∈ c ↔ x ∉ a” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff]
  intro a
  -- 取 `τ(x) = 0`，`τ(a) = 1`。
  obtain ⟨y, hy⟩ := comprehension_eval (V := V) (“x. x ∉ &0” : SetTheorySemiproposition 1)
    ⟨0, fun _ => 1, by simp⟩ (fun _ => a)
  exact ⟨y, fun x => by simpa using hy x⟩

/-- 定理 34.1 第 4 条：`NF` 证明 `𝒫(V) = V`：全集 `v` 存在，它的幂集 `p` 存在并且等于 `v`。 -/
theorem nf_proves_power_univ :
    NF ⊢ (“∃ v, (∀ x, x ∈ v) ∧ ∃ p, (∀ x, x ∈ p ↔ ∀ w, w ∈ x → w ∈ v) ∧ p = v” :
      SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff]
  obtain ⟨v, hv, p, hp, rfl⟩ :=
    power_univ_eq extensionality_of_model univInstance_of_model powerInstance_of_model (V := V)
  exact ⟨p, hv, hp⟩

/-! ### 定理 34.2：`NF` 证明的句子 -/

/-- 定理 34.2 第 1 条：`NF` 证明没有集合恰好以不属于自己的集合为元素。这是定理 0.2.4 第 1 条，
第 0.2 节在只含等号公理的理论中证明了它（`AC.Sec02.no_set_of_non_self_members_in_logic`）。 -/
theorem nf_proves_no_russell_set :
    NF ⊢ (“¬∃ y, ∀ x, x ∈ y ↔ x ∉ x” : SetTheorySentence) :=
  Entailment.WeakerThan.pbl AC.Sec02.no_set_of_non_self_members_in_logic

/-- 定理 34.2 第 2 条前一半：`NF` 证明有全集 `v`，并且没有集合 `{x ∈ v : x ∉ x}`。 -/
theorem nf_proves_no_russell_set_in_univ :
    NF ⊢ (“∃ v, (∀ x, x ∈ v) ∧ ¬∃ Y, ∀ x, x ∈ Y ↔ x ∈ v ∧ x ∉ x” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp only [models_iff]
  have := no_russell_set_in_univ (mem := fun x y : V => x ∈ y)
    (by obtain ⟨v, hv, -⟩ := univ_mem_self (univInstance_of_model (V := V)); exact ⟨v, hv⟩)
  simpa using this

/-- 定理 34.2 第 2 条后一半：`NF` 证明分离模式对公式 `x ∉ x` 的实例的否定。分离模式的实例是
Foundation 的 `Axiom.separationSchema`，它是 `𝗭𝗙` 的公理。 -/
theorem nf_proves_not_separation :
    NF ⊢ ∼(Axiom.separationSchema (“x. x ∉ x” : SetTheorySemiproposition 1)) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp only [models_iff]
  have := not_separation_not_mem_self (mem := fun x y : V => x ∈ y)
    (by obtain ⟨v, hv, -⟩ := univ_mem_self (univInstance_of_model (V := V)); exact ⟨v, hv⟩)
  simpa [Axiom.separationSchema, Semiformula.eval_univCl] using this

/-- 定理 34.2 第 3 条所用：`NF` 证明全集存在。 -/
lemma nf_proves_exists_univ : NF ⊢ (“∃ y, ∀ x, x ∈ y” : SetTheorySentence) := by
  refine SetTheory.complete _ _ fun (V : Type) _ _ _ => ?_
  simp [models_iff]
  obtain ⟨v, hv, -⟩ := univ_mem_self (univInstance_of_model (V := V))
  exact ⟨v, hv⟩

/-- 定理 34.2 第 3 条所用：`NF` 包含于 `NF ∪ 𝗭𝗙`。 -/
instance : NF ⪯ (NF ∪ 𝗭𝗙 : SetTheory) := Entailment.WeakerThan.ofSubset Set.subset_union_left

/-- 定理 34.2 第 3 条所用：`𝗭𝗙` 包含于 `NF ∪ 𝗭𝗙`。 -/
instance : 𝗭𝗙 ⪯ (NF ∪ 𝗭𝗙 : SetTheory) := Entailment.WeakerThan.ofSubset Set.subset_union_right

/-- 定理 34.2 第 3 条前一半：把 `𝗭𝗙` 的公理全部加入 `NF`，得到的理论不相容。`NF` 证明全集存在
（定理 34.1 第 1 条），`𝗭𝗙` 证明它的否定（定理 0.2.4 第 3 条，`AC.Sec02.no_universal_set`）。 -/
theorem nf_union_zf_inconsistent : ¬Entailment.Consistent (NF ∪ 𝗭𝗙 : SetTheory) := by
  rw [Entailment.not_consistent_iff_inconsistent]
  exact Entailment.inconsistent_of_provable_of_unprovable
    (Entailment.WeakerThan.pbl nf_proves_exists_univ (𝓢 := NF))
    (Entailment.WeakerThan.pbl AC.Sec02.no_universal_set (𝓢 := 𝗭𝗙))

/-- 定理 34.2 第 3 条：正则公理，即 Foundation 的 `𝗕𝗦𝗧` 中的 `foundation` 一条。 -/
def regularity : SetTheorySentence := “∀ x, !isNonempty x → ∃ y ∈ x, ∀ z ∈ x, z ∉ y”

/-- 定理 34.2 第 3 条：`regularity` 是 `𝗭𝗙` 的公理。 -/
lemma regularity_mem_zf : regularity ∈ 𝗭𝗙 := Or.inl (Or.inl BasicSetTheory.foundation)

/-- 定理 34.2 第 3 条所用：`NF` 加上正则公理仍含等号的公理。 -/
instance : 𝗘𝗤 ℒₛₑₜ ⪯ (insert regularity NF : SetTheory) :=
  Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ NF)
    (Entailment.WeakerThan.ofSubset (Set.subset_insert _ _))

/-- 定理 34.2 第 3 条所用：`NF` 包含于 `NF` 加上正则公理。 -/
instance : NF ⪯ (insert regularity NF : SetTheory) :=
  Entailment.WeakerThan.ofSubset (Set.subset_insert _ _)

/-- 定理 34.2 第 3 条后一半：只把正则公理加入 `NF`，得到的理论也不相容。 -/
theorem nf_regularity_inconsistent : ¬Entailment.Consistent (insert regularity NF : SetTheory) := by
  rw [Entailment.not_consistent_iff_inconsistent]
  refine Entailment.inconsistent_of_provable ?_
  refine SetTheory.complete _ _ fun (V : Type) _ _ hV => ?_
  have : V↓[ℒₛₑₜ] ⊧* NF := models_of_subtheory hV
  have hreg : V↓[ℒₛₑₜ] ⊧ regularity := hV.models_set (Set.mem_insert _ _)
  simp [regularity, models_iff, isNonempty] at hreg
  exact (false_of_univ_regularity (univInstance_of_model (V := V)) pairing_of_model
    fun x ⟨y, hy⟩ => hreg x y hy).elim

end AC.Ch34
