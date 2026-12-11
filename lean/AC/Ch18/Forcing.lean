import Mathlib.SetTheory.ZFC.Rank
import Mathlib.SetTheory.ZFC.Ordinal
import Foundation.FirstOrder.SetTheory.ZF.ZF
import AC.Ch15.Collapse

/-!
# 力迫法的定义（定义 18.1 至 18.8）

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

与第 5、23、37 章一样，集合是 Mathlib 的 `ZFSet` 的元素，说的是 Lean 中造出的这一个集合论模型。
基础模型 `M` 是一个传递的 `ZFSet`，`(M, ∈)` 是 `M` 的元素组成的 `(M : Set ZFSet)`，属于关系是 `ZFSet`
的属于关系；"满足 ZF"用 Foundation 写成 `⊧* 𝗭𝗙`（第 37 章）。传递模型和可数传递模型是第 15 章的
`Ch15.IsTransitiveModel` 和 `Ch15.IsCountableTransitiveModel`（定义 15.3、15.8）。力迫偏序 `ℙ` 由三个集合
给出：条件的集合、序（有序对 `(p, q)` 的集合，读作 `p ≤ q`，即 `q` 比 `p` 强，与定义 18.1 的方向相同）
和最小元。滤子、名称、名称的值和 `M[G]` 都照正文定义；力迫关系照定义 18.6，是语义的定义：`p ⊩ φ(τ)` 说
`M` 上每个含 `p` 的脱殊滤子 `G` 都使 `φ((τ₁)_G, …)` 在 `M[G]` 中成立，"在 `M[G]` 中成立"是 Foundation
的满足关系。

本文件中的小引理（标准名称的值是集合本身，`Γ` 的值是 `G`，`M[G]` 是可数传递集，力迫关系对变强
封闭）说明这些定义就是正文的定义。

文件末尾是例 18.1 的 `Fn I`（从 `I` 到 `2 = {0, 1}` 的有限部分函数按包含关系排序），定义 18.7 的 Cohen
实数 `cohenReal G a`，以及定义 18.8 的反链和 `M` 中的可数链条件 `CCCIn`。"在 `M` 中"写成：反链和它到
`ω` 的单射都是 `M` 的元素；`M` 中的初始序数 `IsInitialOrdinalIn M κ` 也是这样。
-/

namespace AC.Ch18

universe u

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-! ### 力迫偏序、稠密集、脱殊滤子 -/

/-- 定义 18.1：力迫偏序 `(ℙ, ≤)`，有最小元 `0_ℙ`。`(p, q) ∈ le` 读作 `p ≤ q`，即 `q` 比 `p` 强。 -/
structure ForcingPoset : Type (u + 1) where
  /-- 定义 18.1：条件的集合 `ℙ`。 -/
  carrier : ZFSet.{u}
  /-- 定义 18.1：序 `≤`，由有序对 `(p, q)` 组成。 -/
  le : ZFSet.{u}
  /-- 定义 18.1：最小元 `0_ℙ`。 -/
  zero : ZFSet.{u}
  /-- 定义 18.1：序是 `ℙ` 上的关系。 -/
  le_subset : le ⊆ carrier.prod carrier
  /-- 定义 18.1：自反。 -/
  le_refl : ∀ p ∈ carrier, ZFSet.pair p p ∈ le
  /-- 定义 18.1：传递。 -/
  le_trans : ∀ p q r, ZFSet.pair p q ∈ le → ZFSet.pair q r ∈ le → ZFSet.pair p r ∈ le
  /-- 定义 18.1：反对称。 -/
  le_antisymm : ∀ p q, ZFSet.pair p q ∈ le → ZFSet.pair q p ∈ le → p = q
  /-- 定义 18.1：最小元属于 `ℙ`。 -/
  zero_mem : zero ∈ carrier
  /-- 定义 18.1：最小元在每个条件之下。 -/
  zero_le : ∀ p ∈ carrier, ZFSet.pair zero p ∈ le

namespace ForcingPoset

variable (ℙ : ForcingPoset.{u})

/-- 定义 18.1：`p ≤ q`，读作 `q` 比 `p` 强。 -/
def Le (p q : ZFSet.{u}) : Prop := ZFSet.pair p q ∈ ℙ.le

/-- 定义 18.1：`p` 与 `q` 兼容：有 `r ∈ ℙ` 使 `r ≥ p` 并且 `r ≥ q`。 -/
def Compatible (p q : ZFSet.{u}) : Prop := ∃ r ∈ ℙ.carrier, ℙ.Le p r ∧ ℙ.Le q r

/-- 定义 18.2：`D ⊆ ℙ` 是稠密集：对每个 `p ∈ ℙ` 都有 `q ∈ D` 使 `q ≥ p`。 -/
def IsDense (D : ZFSet.{u}) : Prop := D ⊆ ℙ.carrier ∧ ∀ p ∈ ℙ.carrier, ∃ q ∈ D, ℙ.Le p q

/-- 定义 18.3：`G ⊆ ℙ` 是滤子：非空；`p ∈ G`、`q ≤ p` 推出 `q ∈ G`；`G` 中任意两个条件在 `G` 中有
公共的更强的条件。 -/
def IsFilter (G : ZFSet.{u}) : Prop :=
  G ⊆ ℙ.carrier ∧ (∃ p, p ∈ G) ∧ (∀ p ∈ G, ∀ q, ℙ.Le q p → q ∈ G) ∧
    ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, ℙ.Le p r ∧ ℙ.Le q r

/-- 定义 18.3：`G` 是 `M` 上的脱殊滤子：滤子，并且与每个属于 `M` 的稠密集相交。 -/
def IsGeneric (M G : ZFSet.{u}) : Prop :=
  ℙ.IsFilter G ∧ ∀ D ∈ M, ℙ.IsDense D → ∃ p ∈ D, p ∈ G

/-- 定义 18.1 所用：`p ≤ q` 推出 `p`、`q` 都属于 `ℙ`。 -/
theorem mem_of_le {p q : ZFSet.{u}} (h : ℙ.Le p q) : p ∈ ℙ.carrier ∧ q ∈ ℙ.carrier := by
  have := ℙ.le_subset h
  rw [ZFSet.mem_prod] at this
  obtain ⟨a, ha, b, hb, e⟩ := this
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
  exact ⟨ha, hb⟩

/-- 定义 18.3 所用：滤子含最小元 `0_ℙ`。 -/
theorem IsFilter.zero_mem {ℙ : ForcingPoset.{u}} {G : ZFSet.{u}} (hG : ℙ.IsFilter G) :
    ℙ.zero ∈ G := by
  obtain ⟨p, hp⟩ := hG.2.1
  exact hG.2.2.1 p hp _ (ℙ.zero_le p (hG.1 hp))

/-! ### 名称与它的值 -/

/-- 定义 18.4：`τ` 是 `ℙ` 的名称：`τ` 的每个元素都是有序对 `(σ, p)`，`σ` 是名称，`p ∈ ℙ`。正文沿秩递归
定义，这里写成归纳定义的谓词，即满足这个条件的最小的谓词；属于关系是良基的，两者相同。 -/
inductive IsName : ZFSet.{u} → Prop
  /-- 定义 18.4：`τ` 的元素都是 `(σ, p)`，`p ∈ ℙ`，并且每个这样的 `σ` 是名称时，`τ` 是名称。 -/
  | intro (τ : ZFSet.{u}) : (∀ z ∈ τ, ∃ σ p, z = ZFSet.pair σ p ∧ p ∈ ℙ.carrier) →
      (∀ σ p, ZFSet.pair σ p ∈ τ → IsName σ) → IsName τ

end ForcingPoset

/-- 定义 18.4 所用：`(σ, p) ∈ τ` 推出 `σ ∈ ⋃⋃τ`。 -/
theorem mem_sUnion_sUnion_of_pair_mem {σ p τ : ZFSet.{u}} (h : ZFSet.pair σ p ∈ τ) :
    σ ∈ ZFSet.sUnion (ZFSet.sUnion τ) :=
  ZFSet.mem_sUnion_of_mem (ZFSet.mem_singleton.2 rfl)
    (ZFSet.mem_sUnion_of_mem (ZFSet.mem_pair.2 (Or.inl rfl)) h)

/-- 定义 18.4 所用：`(σ, p) ∈ τ` 推出 `σ` 的秩小于 `τ` 的秩，所以名称的值可以沿秩递归定义。 -/
theorem rank_lt_of_pair_mem {σ p τ : ZFSet.{u}} (h : ZFSet.pair σ p ∈ τ) :
    ZFSet.rank σ < ZFSet.rank τ := by
  have h1 : σ ∈ ({σ} : ZFSet.{u}) := ZFSet.mem_singleton.2 rfl
  have h2 : ({σ} : ZFSet.{u}) ∈ ZFSet.pair σ p := ZFSet.mem_pair.2 (Or.inl rfl)
  exact (ZFSet.rank_lt_of_mem h1).trans ((ZFSet.rank_lt_of_mem h2).trans (ZFSet.rank_lt_of_mem h))

/-- 定义 18.4：名称 `τ` 的值 `τ_G = {σ_G : 有 p ∈ G 使 (σ, p) ∈ τ}`，沿秩递归定义。 -/
noncomputable def val (G τ : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun σ : ZFSet.sep (fun σ => ∃ p ∈ G, ZFSet.pair σ p ∈ τ) (ZFSet.sUnion (ZFSet.sUnion τ)) =>
    have : ZFSet.rank σ.1 < ZFSet.rank τ := by
      obtain ⟨_, p, _, hp⟩ := ZFSet.mem_sep.1 σ.2
      exact rank_lt_of_pair_mem hp
    val G σ.1
termination_by ZFSet.rank τ

/-- 定义 18.4：`x ∈ τ_G` 当且仅当有 `(σ, p) ∈ τ`，`p ∈ G`，`x = σ_G`。 -/
theorem mem_val {G τ x : ZFSet.{u}} :
    x ∈ val G τ ↔ ∃ σ p, p ∈ G ∧ ZFSet.pair σ p ∈ τ ∧ x = val G σ := by
  rw [val, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨σ, hσ⟩, rfl⟩
    obtain ⟨_, p, hp, hpτ⟩ := ZFSet.mem_sep.1 hσ
    exact ⟨σ, p, hp, hpτ, rfl⟩
  · rintro ⟨σ, p, hp, hpτ, rfl⟩
    exact ⟨⟨σ, ZFSet.mem_sep.2 ⟨mem_sUnion_sUnion_of_pair_mem hpτ, p, hp, hpτ⟩⟩, rfl⟩

namespace ForcingPoset

variable (ℙ : ForcingPoset.{u})

/-- 定义 18.4：集合 `x` 的标准名称 `x̌ = {(y̌, 0_ℙ) : y ∈ x}`，沿秩递归定义。 -/
noncomputable def check (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun y : x =>
    have : ZFSet.rank y.1 < ZFSet.rank x := ZFSet.rank_lt_of_mem y.2
    ZFSet.pair (check y.1) ℙ.zero
termination_by ZFSet.rank x

/-- 定义 18.4：`z ∈ x̌` 当且仅当 `z = (y̌, 0_ℙ)`，`y ∈ x`。 -/
theorem mem_check {x z : ZFSet.{u}} : z ∈ ℙ.check x ↔ ∃ y ∈ x, z = ZFSet.pair (ℙ.check y) ℙ.zero := by
  rw [check, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩

/-- 例 18.4 第 3 条：`G` 的标准名称 `Γ = {(p̌, p) : p ∈ ℙ}`。 -/
noncomputable def genericName : ZFSet.{u} :=
  ZFSet.range fun p : ℙ.carrier => ZFSet.pair (ℙ.check p.1) p.1

/-- 定义 18.5：`M` 的脱殊扩张 `M[G] = {τ_G : τ ∈ M 是 ℙ 的名称}`。 -/
noncomputable def ext (M G : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun τ : ZFSet.sep ℙ.IsName M => val G τ.1

/-- 定义 18.5：`x ∈ M[G]` 当且仅当 `x` 是 `M` 中某个名称的值。 -/
theorem mem_ext {M G x : ZFSet.{u}} : x ∈ ℙ.ext M G ↔ ∃ τ ∈ M, ℙ.IsName τ ∧ x = val G τ := by
  rw [ext, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨τ, hτ⟩, rfl⟩
    obtain ⟨hτM, hτ⟩ := ZFSet.mem_sep.1 hτ
    exact ⟨τ, hτM, hτ, rfl⟩
  · rintro ⟨τ, hτM, hτ, rfl⟩
    exact ⟨⟨τ, ZFSet.mem_sep.2 ⟨hτM, hτ⟩⟩, rfl⟩

/-! ### 力迫关系 -/

/-- 定义 18.6 所用：`φ((τ₁)_G, …, (τₙ)_G)` 在 `M[G]` 中成立，满足关系是 Foundation 的 `⊧/`。名称都属于 `M`
时，它们的值都属于 `M[G]`（`val_mem_ext`），所以对 `h` 的量化只是把值作为 `M[G]` 的元素写出。 -/
def Holds (M G : ZFSet.{u}) {n : ℕ} (φ : SetTheorySemisentence n) (τ : Fin n → ZFSet.{u}) : Prop :=
  ∀ h : ∀ i, val G (τ i) ∈ (ℙ.ext M G : Set ZFSet.{u}),
    (ℙ.ext M G : Set ZFSet.{u}) ⊧/(fun i => ⟨val G (τ i), h i⟩) φ

/-- 定义 18.6：`p ⊩ φ(τ₁, …, τₙ)`：对 `M` 上每个含 `p` 的脱殊滤子 `G`，`φ((τ₁)_G, …, (τₙ)_G)` 在 `M[G]`
中成立。 -/
def Forces (M p : ZFSet.{u}) {n : ℕ} (φ : SetTheorySemisentence n) (τ : Fin n → ZFSet.{u}) : Prop :=
  ∀ G, ℙ.IsGeneric M G → p ∈ G → ℙ.Holds M G φ τ

/-! ### 定义的检验 -/

/-- 例 18.4 第 1 条：`G` 是滤子时，`x̌_G = x`。对 `x` 的秩归纳。 -/
theorem val_check {G : ZFSet.{u}} (hG : ℙ.zero ∈ G) (x : ZFSet.{u}) : val G (ℙ.check x) = x := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
  ext z
  rw [mem_val]
  constructor
  · rintro ⟨σ, p, -, hσ, rfl⟩
    obtain ⟨y, hy, e⟩ := (ℙ.mem_check).1 hσ
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
    rw [ih y hy]
    exact hy
  · intro hz
    exact ⟨ℙ.check z, ℙ.zero, hG, (ℙ.mem_check).2 ⟨z, hz, rfl⟩, (ih z hz).symm⟩

/-- 例 18.4 第 3 条：`G ⊆ ℙ` 是滤子时，`Γ_G = G`。 -/
theorem val_genericName {G : ZFSet.{u}} (hG : ℙ.IsFilter G) : val G ℙ.genericName = G := by
  ext z
  rw [mem_val]
  constructor
  · rintro ⟨σ, p, hp, hσ, rfl⟩
    obtain ⟨⟨q, hq⟩, e⟩ := ZFSet.mem_range.1 hσ
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
    rw [ℙ.val_check hG.zero_mem]
    exact hp
  · intro hz
    exact ⟨ℙ.check z, z, hz, ZFSet.mem_range.2 ⟨⟨z, hG.1 hz⟩, rfl⟩,
      (ℙ.val_check hG.zero_mem z).symm⟩

/-- 定义 18.4 所用：标准名称是名称。 -/
theorem isName_check (x : ZFSet.{u}) : ℙ.IsName (ℙ.check x) := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
  refine IsName.intro _ (fun z hz => ?_) fun σ p hσ => ?_
  · obtain ⟨y, hy, rfl⟩ := (ℙ.mem_check).1 hz
    exact ⟨_, _, rfl, ℙ.zero_mem⟩
  · obtain ⟨y, hy, e⟩ := (ℙ.mem_check).1 hσ
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
    exact ih y hy

/-- 例 18.4 第 3 条：`Γ` 是名称。 -/
theorem isName_genericName : ℙ.IsName ℙ.genericName := by
  refine IsName.intro _ (fun z hz => ?_) fun σ p hσ => ?_
  · obtain ⟨⟨p, hp⟩, rfl⟩ := ZFSet.mem_range.1 hz
    exact ⟨_, _, rfl, hp⟩
  · obtain ⟨⟨q, hq⟩, e⟩ := ZFSet.mem_range.1 hσ
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
    exact ℙ.isName_check q

/-- 定义 18.5 所用：`M` 中名称的值属于 `M[G]`。 -/
theorem val_mem_ext {M G τ : ZFSet.{u}} (hτM : τ ∈ M) (hτ : ℙ.IsName τ) : val G τ ∈ ℙ.ext M G :=
  (ℙ.mem_ext).2 ⟨τ, hτM, hτ, rfl⟩

/-- 定义 18.5 之后的说明：`x̌ ∈ M` 时 `x ∈ M[G]`。正文由此得到 `M ⊆ M[G]`；`x ∈ M` 推出 `x̌ ∈ M` 要在
`M` 内部沿秩递归，属于定理 18.3。 -/
theorem mem_ext_of_check_mem {M G x : ZFSet.{u}} (hG : ℙ.IsFilter G) (hx : ℙ.check x ∈ M) :
    x ∈ ℙ.ext M G := by
  have := ℙ.val_mem_ext (G := G) hx (ℙ.isName_check x)
  rwa [ℙ.val_check hG.zero_mem] at this

/-- 定义 18.5 之后的说明：`Γ ∈ M` 时 `G ∈ M[G]`。`Γ ∈ M` 同样属于定理 18.3。 -/
theorem mem_ext_of_genericName_mem {M G : ZFSet.{u}} (hG : ℙ.IsFilter G)
    (hΓ : ℙ.genericName ∈ M) : G ∈ ℙ.ext M G := by
  have := ℙ.val_mem_ext (G := G) hΓ ℙ.isName_genericName
  rwa [ℙ.val_genericName hG] at this

/-- 定义 18.4 所用：`(σ, p)` 属于名称 `τ` 时，`σ` 是名称，`p ∈ ℙ`。 -/
theorem IsName.of_pair_mem {ℙ : ForcingPoset.{u}} {τ σ p : ZFSet.{u}} (hτ : ℙ.IsName τ)
    (h : ZFSet.pair σ p ∈ τ) : ℙ.IsName σ ∧ p ∈ ℙ.carrier := by
  cases hτ with
  | intro _ hτ hτ' =>
  obtain ⟨σ', p', e, hp'⟩ := hτ _ h
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
  exact ⟨hτ' _ _ h, hp'⟩

/-- 定义 18.5 之后的说明：`M` 是传递集时 `M[G]` 是传递集：`τ_G` 的元素是出现在 `τ` 中的名称的值，
这些名称也属于 `M`。 -/
theorem ext_isTransitive {M G : ZFSet.{u}} (hM : M.IsTransitive) : (ℙ.ext M G).IsTransitive := by
  intro x hx y hy
  obtain ⟨τ, hτM, hτ, rfl⟩ := (ℙ.mem_ext).1 hx
  obtain ⟨σ, p, -, hσp, rfl⟩ := mem_val.1 hy
  have h1 : ZFSet.pair σ p ∈ M := hM.mem_trans hσp hτM
  have h2 : ({σ} : ZFSet.{u}) ∈ M := hM.mem_trans (ZFSet.mem_pair.2 (Or.inl rfl)) h1
  exact ℙ.val_mem_ext (hM.mem_trans (ZFSet.mem_singleton.2 rfl) h2) (hτ.of_pair_mem hσp).1

/-- 定义 18.5 之后的说明：`M` 可数时 `M[G]` 可数：它是 `M` 的一部分在 `τ ↦ τ_G` 下的像。 -/
theorem ext_countable {M G : ZFSet.{u}} (hM : (M : Set ZFSet.{u}).Countable) :
    (ℙ.ext M G : Set ZFSet.{u}).Countable := by
  refine (hM.image (val G)).mono fun x hx => ?_
  obtain ⟨τ, hτM, -, rfl⟩ := (ℙ.mem_ext).1 hx
  exact ⟨τ, hτM, rfl⟩

/-- 定义 18.6 之后的说明：`p ⊩ φ` 并且 `q ≥ p` 时 `q ⊩ φ`：含 `q` 的滤子都含 `p`。 -/
theorem Forces.mono {M p q : ZFSet.{u}} {n : ℕ} {φ : SetTheorySemisentence n}
    {τ : Fin n → ZFSet.{u}} (h : ℙ.Forces M p φ τ) (hpq : ℙ.Le p q) : ℙ.Forces M q φ τ :=
  fun G hG hq => h G hG (hG.1.2.2.1 q hq p hpq)

end ForcingPoset

/-! ### 有限部分函数与 Cohen 实数（例 18.1、定义 18.7） -/

/-- 例 18.1：`2 = {0, 1}`，其中 `0 = ∅`，`1 = {∅}`。 -/
def two : ZFSet.{u} := {∅, {∅}}

/-- 例 18.1：`Fn(I, 2)` 的元素：`I × 2` 的有限子集，并且它是函数，即定义域是 `I` 的有限子集、值属于
`{0, 1}` 的函数。 -/
def fnSet (I : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun p => (p : Set ZFSet.{u}).Finite ∧
      ∀ a b b', ZFSet.pair a b ∈ p → ZFSet.pair a b' ∈ p → b = b')
    (ZFSet.powerset (I.prod two))

/-- 例 18.1 所用：`(p, q) ∈ pairSep R A B` 当且仅当 `p ∈ A`、`q ∈ B`、`R p q`。 -/
theorem pair_mem_pairSep {R : ZFSet.{u} → ZFSet.{u} → Prop} {A B p q : ZFSet.{u}} :
    ZFSet.pair p q ∈ ZFSet.pairSep R A B ↔ p ∈ A ∧ q ∈ B ∧ R p q := by
  rw [ZFSet.mem_pairSep]
  constructor
  · rintro ⟨a, ha, b, hb, e, hR⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
    exact ⟨ha, hb, hR⟩
  · rintro ⟨hp, hq, hR⟩
    exact ⟨p, hp, q, hq, rfl, hR⟩

/-- 例 18.1：`Fn(I, 2)` 按包含关系 `⊆` 排序，`q ≥ p` 就是 `q` 延拓 `p`；最小元是空函数。 -/
def Fn (I : ZFSet.{u}) : ForcingPoset.{u} where
  carrier := fnSet I
  le := ZFSet.pairSep (fun p q => p ⊆ q) (fnSet I) (fnSet I)
  zero := ∅
  le_subset := fun z hz => by
    obtain ⟨a, ha, b, hb, rfl, -⟩ := ZFSet.mem_pairSep.1 hz
    exact ZFSet.pair_mem_prod.2 ⟨ha, hb⟩
  le_refl := fun p hp => pair_mem_pairSep.2 ⟨hp, hp, _root_.subset_refl p⟩
  le_trans := fun p q r h₁ h₂ => by
    obtain ⟨hp, -, hpq⟩ := pair_mem_pairSep.1 h₁
    obtain ⟨-, hr, hqr⟩ := pair_mem_pairSep.1 h₂
    exact pair_mem_pairSep.2 ⟨hp, hr, hpq.trans hqr⟩
  le_antisymm := fun p q h₁ h₂ =>
    (pair_mem_pairSep.1 h₁).2.2.antisymm (pair_mem_pairSep.1 h₂).2.2
  zero_mem := ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2 (ZFSet.empty_subset _),
    by simp, fun a b b' h => absurd h (ZFSet.notMem_empty _)⟩
  zero_le := fun p hp => pair_mem_pairSep.2 ⟨ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2
    (ZFSet.empty_subset _), by simp, fun a b b' h => absurd h (ZFSet.notMem_empty _)⟩, hp,
    ZFSet.empty_subset p⟩

/-- 定义 18.7：`g = ⋃G`，第 `a` 个 Cohen 实数 `c_a = {n ∈ ω : g(a, n) = 1}`，其中 `1 = {∅}`。 -/
def cohenReal (G a : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun n => ZFSet.pair (ZFSet.pair a n) {∅} ∈ ZFSet.sUnion G) ZFSet.omega

/-! ### 反链与可数链条件（定义 18.8） -/

/-- 定义 18.8 和定理 18.5 所用：`f` 是从 `x` 到 `y` 的单射，`f` 是有序对的集合。 -/
def IsInjection (x y f : ZFSet.{u}) : Prop :=
  ZFSet.IsFunc x y f ∧ ∀ a b c, ZFSet.pair a c ∈ f → ZFSet.pair b c ∈ f → a = b

/-- 定理 18.5 所用：`f` 是从 `x` 到 `y` 的双射。 -/
def IsBijection (x y f : ZFSet.{u}) : Prop :=
  IsInjection x y f ∧ ∀ c ∈ y, ∃ a, ZFSet.pair a c ∈ f

/-- 定理 18.5 所用（定义 5.9 在 `N` 中）：`κ` 是 `N` 中的初始序数：`κ ∈ N` 是序数，`N` 中没有从比 `κ`
小的序数到 `κ` 的双射。 -/
def IsInitialOrdinalIn (N κ : ZFSet.{u}) : Prop :=
  κ ∈ N ∧ κ.IsOrdinal ∧ ∀ μ ∈ κ, ∀ f ∈ N, ¬IsBijection μ κ f

namespace ForcingPoset

variable (ℙ : ForcingPoset.{u})

/-- 定义 18.8：反链，即两两不兼容的条件组成的集合。 -/
def IsAntichain (A : ZFSet.{u}) : Prop :=
  A ⊆ ℙ.carrier ∧ ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ℙ.Compatible p q

/-- 定义 18.8 在 `M` 中：`ℙ` 在 `M` 中满足可数链条件：属于 `M` 的每个反链在 `M` 中可数，即 `M` 中有
从它到 `ω` 的单射。 -/
def CCCIn (M : ZFSet.{u}) : Prop :=
  ∀ A ∈ M, ℙ.IsAntichain A → ∃ f ∈ M, IsInjection A ZFSet.omega f

end ForcingPoset

end AC.Ch18
