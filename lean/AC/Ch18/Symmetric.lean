import AC.Ch18.Cohen

/-!
# 自同构、对称名称与对称扩张（引理 18.1、定义 18.9、定理 18.6）

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

自同构是有序对的集合 `π`，与正文一样属于 `M`。`app π x` 是 `π` 在 `x` 处的值；`act π τ` 是 `π` 在名称
上的作用 `πτ = {(πσ, πp) : (σ, p) ∈ τ}`，沿秩递归定义。群 `𝒢` 和正规滤子 `ℱ` 也是集合：群的元素是自同构，
运算是复合 `comp` 和逆 `inv`，`conj 𝒢 π H` 是共轭 `πHπ⁻¹`。引理 18.1 和定理 18.6 写成值为命题的定义，
没有证明。
-/

namespace AC.Ch18

universe u

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-! ### 有序对的分量与函数的值 -/

/-- 18.6 节所用：有序对 `z = (a, b)` 的第一个分量 `a`。 -/
noncomputable def fst (z : ZFSet.{u}) : ZFSet.{u} := Classical.epsilon fun a => ∃ b, z = ZFSet.pair a b

/-- 18.6 节所用：有序对 `z = (a, b)` 的第二个分量 `b`。 -/
noncomputable def snd (z : ZFSet.{u}) : ZFSet.{u} := Classical.epsilon fun b => ∃ a, z = ZFSet.pair a b

/-- 18.6 节所用：`fst (a, b) = a`。 -/
theorem fst_pair (a b : ZFSet.{u}) : fst (ZFSet.pair a b) = a := by
  obtain ⟨b', h⟩ := Classical.epsilon_spec (p := fun a' => ∃ b', ZFSet.pair a b = ZFSet.pair a' b')
    ⟨a, b, rfl⟩
  exact (ZFSet.pair_inj.1 h).1.symm

/-- 18.6 节所用：`snd (a, b) = b`。 -/
theorem snd_pair (a b : ZFSet.{u}) : snd (ZFSet.pair a b) = b := by
  obtain ⟨a', h⟩ := Classical.epsilon_spec (p := fun b' => ∃ a', ZFSet.pair a b = ZFSet.pair a' b')
    ⟨b, a, rfl⟩
  exact (ZFSet.pair_inj.1 h).2.symm

/-- 18.6 节所用：函数 `π`（有序对的集合）在 `x` 处的值 `π(x)`，即 `{y : (x, y) ∈ π}` 的并集。 -/
def app (π x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sUnion (ZFSet.sep (fun y => ZFSet.pair x y ∈ π) (ZFSet.sUnion (ZFSet.sUnion π)))

/-- 18.6 节所用：`(x, y) ∈ π` 并且 `π` 在 `x` 处只有一个值时，`π(x) = y`。 -/
theorem app_eq {π x y : ZFSet.{u}} (huniq : ∀ y', ZFSet.pair x y' ∈ π → y' = y)
    (h : ZFSet.pair x y ∈ π) : app π x = y := by
  have : ZFSet.sep (fun y => ZFSet.pair x y ∈ π) (ZFSet.sUnion (ZFSet.sUnion π)) = {y} := by
    ext z
    rw [ZFSet.mem_sep, ZFSet.mem_singleton]
    constructor
    · exact fun hz => huniq z hz.2
    · rintro rfl
      refine ⟨ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.2 (Or.inr rfl))
        (ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.2 (Or.inr rfl)) h), h⟩
  rw [app, this, ZFSet.sUnion_singleton]

/-! ### 自同构在名称上的作用 -/

/-- 18.6 节所用：有序对 `(σ, p) ∈ τ` 的第一个分量的秩小于 `τ` 的秩。 -/
theorem rank_fst_lt {τ z : ZFSet.{u}}
    (hz : z ∈ ZFSet.sep (fun z => ∃ σ p, z = ZFSet.pair σ p) τ) :
    ZFSet.rank (fst z) < ZFSet.rank τ := by
  obtain ⟨hzτ, σ, p, rfl⟩ := ZFSet.mem_sep.1 hz
  rw [fst_pair]
  exact rank_lt_of_pair_mem hzτ

/-- 18.6 节：自同构 `π` 在名称上的作用 `πτ = {(πσ, πp) : (σ, p) ∈ τ}`，沿秩递归定义。 -/
noncomputable def act (π τ : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun z : ZFSet.sep (fun z => ∃ σ p, z = ZFSet.pair σ p) τ =>
    have : ZFSet.rank (fst z.1) < ZFSet.rank τ := rank_fst_lt z.2
    ZFSet.pair (act π (fst z.1)) (app π (snd z.1))
termination_by ZFSet.rank τ

/-- 18.6 节：`x ∈ πτ` 当且仅当有 `(σ, p) ∈ τ` 使 `x = (πσ, πp)`。 -/
theorem mem_act {π τ x : ZFSet.{u}} :
    x ∈ act π τ ↔ ∃ σ p, ZFSet.pair σ p ∈ τ ∧ x = ZFSet.pair (act π σ) (app π p) := by
  rw [act, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨z, hz⟩, rfl⟩
    obtain ⟨hzτ, σ, p, rfl⟩ := ZFSet.mem_sep.1 hz
    exact ⟨σ, p, hzτ, by simp only [fst_pair, snd_pair]⟩
  · rintro ⟨σ, p, h, rfl⟩
    exact ⟨⟨ZFSet.pair σ p, ZFSet.mem_sep.2 ⟨h, σ, p, rfl⟩⟩, by simp only [fst_pair, snd_pair]⟩

namespace ForcingPoset

variable (ℙ : ForcingPoset.{u})

/-- 18.6 节：`π` 是 `ℙ` 的自同构：从 `ℙ` 到 `ℙ` 的双射（有序对的集合），`p ≤ q` 当且仅当 `πp ≤ πq`。 -/
def IsAutomorphism (π : ZFSet.{u}) : Prop :=
  IsBijection ℙ.carrier ℙ.carrier π ∧
    ∀ p p' q q', ZFSet.pair p p' ∈ π → ZFSet.pair q q' ∈ π → (ℙ.Le p q ↔ ℙ.Le p' q')

/-- 18.6 节：自同构把最小元映到最小元，`π0_ℙ = 0_ℙ`。 -/
theorem IsAutomorphism.pair_zero {ℙ : ForcingPoset.{u}} {π : ZFSet.{u}} (hπ : ℙ.IsAutomorphism π) :
    ZFSet.pair ℙ.zero ℙ.zero ∈ π := by
  obtain ⟨w, hw, -⟩ := hπ.1.1.1.2 ℙ.zero ℙ.zero_mem
  have hwP : w ∈ ℙ.carrier := (ZFSet.pair_mem_prod.1 (hπ.1.1.1.1 hw)).2
  obtain ⟨q, hq⟩ := hπ.1.2 ℙ.zero ℙ.zero_mem
  have hqP : q ∈ ℙ.carrier := (ZFSet.pair_mem_prod.1 (hπ.1.1.1.1 hq)).1
  -- `0 ≤ q`，所以 `π0 ≤ πq = 0`。
  have h1 : ℙ.Le w ℙ.zero := (hπ.2 _ _ _ _ hw hq).1 (ℙ.zero_le q hqP)
  rwa [ℙ.le_antisymm _ _ h1 (ℙ.zero_le w hwP)] at hw

/-- 18.6 节：`πx̌ = x̌`，对 `x` 的秩归纳。 -/
theorem act_check {π : ZFSet.{u}} (hπ : ℙ.IsAutomorphism π) (x : ZFSet.{u}) :
    act π (ℙ.check x) = ℙ.check x := by
  have happ : app π ℙ.zero = ℙ.zero :=
    app_eq (fun y' hy' => (hπ.1.1.1.2 _ ℙ.zero_mem).unique hy' hπ.pair_zero) hπ.pair_zero
  induction x using ZFSet.inductionOn with
  | h x ih =>
  ext z
  rw [mem_act, ℙ.mem_check]
  constructor
  · rintro ⟨σ, p, h, rfl⟩
    obtain ⟨y, hy, e⟩ := (ℙ.mem_check).1 h
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
    exact ⟨y, hy, by rw [ih y hy, happ]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨ℙ.check y, ℙ.zero, (ℙ.mem_check).2 ⟨y, hy, rfl⟩, by rw [ih y hy, happ]⟩

end ForcingPoset

/-- 引理 18.1：设 `M` 是 ZF 的可数传递模型，`ℙ ∈ M`（它的序也属于 `M`），`π ∈ M` 是 `ℙ` 的自同构，
`φ` 是公式，`τ₁, …, τₙ ∈ M` 是名称，`p ∈ ℙ`，`p' = πp`。则 `p ⊩ φ(τ₁, …, τₙ)` 当且仅当
`πp ⊩ φ(πτ₁, …, πτₙ)`。只有陈述，没有证明。 -/
def SymmetryLemma : Prop :=
  ∀ (M : ZFSet.{u}) (ℙ : ForcingPoset.{u}) (π : ZFSet.{u}),
    Ch15.IsCountableTransitiveModel 𝗭𝗙 M →
    ℙ.carrier ∈ M → ℙ.le ∈ M → π ∈ M → ℙ.IsAutomorphism π →
      ∀ (n : ℕ) (φ : SetTheorySemisentence n) (τ : Fin n → ZFSet.{u}),
        (∀ i, τ i ∈ M ∧ ℙ.IsName (τ i)) → ∀ p p', ZFSet.pair p p' ∈ π →
          (ℙ.Forces M p φ τ ↔ ℙ.Forces M p' φ fun i => act π (τ i))

/-! ### 对称名称与对称扩张 -/

/-- 定义 18.9 所用：`sym(τ) = {π ∈ 𝒢 : πτ = τ}`。 -/
def sym (𝒢 τ : ZFSet.{u}) : ZFSet.{u} := ZFSet.sep (fun π => act π τ = τ) 𝒢

namespace ForcingPoset

variable (ℙ : ForcingPoset.{u})

/-- 18.6 节：两个自同构的复合 `π ∘ ρ`（先 `ρ` 后 `π`）。 -/
def comp (π ρ : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun p r => ∃ q, ZFSet.pair p q ∈ ρ ∧ ZFSet.pair q r ∈ π) ℙ.carrier ℙ.carrier

/-- 18.6 节：自同构的逆 `π⁻¹`。 -/
def inv (π : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (fun p q => ZFSet.pair q p ∈ π) ℙ.carrier ℙ.carrier

/-- 18.6 节：`H` 是由 `ℙ` 的自同构组成的群：非空，元素都是自同构，对复合和逆封闭。 -/
def IsAutGroup (H : ZFSet.{u}) : Prop :=
  (∃ π, π ∈ H) ∧ ∀ π ∈ H, ℙ.IsAutomorphism π ∧ ℙ.inv π ∈ H ∧ ∀ ρ ∈ H, ℙ.comp π ρ ∈ H

/-- 18.6 节：`𝒢` 的子群 `H` 按 `π` 共轭得到的 `πHπ⁻¹ = {π ∘ ρ ∘ π⁻¹ : ρ ∈ H}`。 -/
def conj (𝒢 π H : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun σ => ∃ ρ ∈ H, σ = ℙ.comp (ℙ.comp π ρ) (ℙ.inv π)) 𝒢

/-- 18.6 节（与第 17 章相同）：`ℱ` 是 `M` 中 `𝒢` 的子群组成的正规滤子：`𝒢 ∈ ℱ`，成员都是 `𝒢` 的子群；
`ℱ` 对 `M` 中包含它的成员的子群、有限交和共轭 `H ↦ πHπ⁻¹`（`π ∈ 𝒢`）封闭。 -/
def IsNormalFilter (M 𝒢 ℱ : ZFSet.{u}) : Prop :=
  𝒢 ∈ ℱ ∧ (∀ H ∈ ℱ, H ⊆ 𝒢 ∧ ℙ.IsAutGroup H) ∧
    (∀ H ∈ ℱ, ∀ K ∈ M, K ⊆ 𝒢 → ℙ.IsAutGroup K → H ⊆ K → K ∈ ℱ) ∧
    (∀ H ∈ ℱ, ∀ K ∈ ℱ, H ∩ K ∈ ℱ) ∧ ∀ H ∈ ℱ, ∀ π ∈ 𝒢, ℙ.conj 𝒢 π H ∈ ℱ

/-- 定义 18.9：`τ` 是遗传对称名称：`τ` 是名称，`sym(τ) ∈ ℱ`，出现在 `τ` 中的名称都是遗传对称名称。
沿秩的递归定义写成归纳定义的谓词。 -/
inductive IsHS (𝒢 ℱ : ZFSet.{u}) : ZFSet.{u} → Prop
  /-- 定义 18.9：名称 `τ` 对称，出现在 `τ` 中的名称都是遗传对称名称时，`τ` 是遗传对称名称。 -/
  | intro (τ : ZFSet.{u}) : ℙ.IsName τ → sym 𝒢 τ ∈ ℱ →
      (∀ σ p, ZFSet.pair σ p ∈ τ → IsHS 𝒢 ℱ σ) → IsHS 𝒢 ℱ τ

/-- 定义 18.9：对称扩张 `N = {τ_G : τ ∈ HS}`，`HS` 是 `M` 中的遗传对称名称组成的集合。 -/
noncomputable def symExt (M 𝒢 ℱ G : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun τ : ZFSet.sep (ℙ.IsHS 𝒢 ℱ) M => val G τ.1

end ForcingPoset

/-- 定理 18.6：设 `M` 是 ZFC 的可数传递模型，`ℙ ∈ M`（它的序也属于 `M`），`𝒢 ∈ M` 是 `ℙ` 的自同构
组成的群，`ℱ ∈ M` 是 `𝒢` 的子群组成的正规滤子，`G` 是 `M` 上的脱殊滤子。则对称扩张 `N` 是 ZF 的传递
模型，`M ⊆ N ⊆ M[G]`。只有陈述，没有证明。 -/
def SymmetricExtensionTheorem : Prop :=
  ∀ (M : ZFSet.{u}) (ℙ : ForcingPoset.{u}) (𝒢 ℱ G : ZFSet.{u}),
    Ch15.IsCountableTransitiveModel 𝗭𝗙𝗖 M →
    ℙ.carrier ∈ M → ℙ.le ∈ M → 𝒢 ∈ M → ℱ ∈ M → ℙ.IsAutGroup 𝒢 → ℙ.IsNormalFilter M 𝒢 ℱ →
      ℙ.IsGeneric M G →
        Ch15.IsTransitiveModel 𝗭𝗙 (ℙ.symExt M 𝒢 ℱ G) ∧ M ⊆ ℙ.symExt M 𝒢 ℱ G ∧
          ℙ.symExt M 𝒢 ℱ G ⊆ ℙ.ext M G

end AC.Ch18
