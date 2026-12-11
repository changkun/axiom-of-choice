import Mathlib.Order.Ideal
import AC.Ch33.Basic

/-!
# Stone 表示定理的无点形式（定理 33.3）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 理想：Mathlib 的 `Order.Ideal B` 是非空、有向、向下封闭的子集；`isIdeal_iff` 说明在有最小元
  的格中，这就是 33.4 节的理想：含 `0`、对 `∨` 封闭、向下封闭，允许等于整个 `B`。
  `Order.Ideal.principal b` 是 `↓b`。
* Mathlib 给出 `Order.Ideal B` 上的完备格结构，上确界由下确界定义。`mem_sSup_iff` 照正文
  写出上确界的元素，`ideal_inf_sSup_le` 照正文证明分配律，由它得到框架的结构 `instFrame`。
* 定理 33.3 第 1 条：`ideal_inf_sSup_eq`、`ideal_isCompactElement_top`、
  `exists_sSup_complemented`、`principal_sup`、`principal_inf`、`isCompl_principal`、
  `principal_bijective`。有补元的元素是 Mathlib 的 `Complementeds`。
* 定理 33.3 第 2 条：`orderIso_ideal_complementeds`。
-/

namespace AC.Ch33

universe u

open Order Order.Ideal

section DistribLattice

variable {B : Type u} [DistribLattice B] [OrderBot B]

/-- 33.4 节：在有最小元的格中，Mathlib 的理想（非空、有向、向下封闭）就是正文的理想：
含 `0`，对 `∨` 封闭，`a ∈ J`、`b ≤ a` 推出 `b ∈ J`。 -/
theorem isIdeal_iff (J : Set B) : Order.IsIdeal J ↔
    ⊥ ∈ J ∧ (∀ a ∈ J, ∀ b ∈ J, a ⊔ b ∈ J) ∧ ∀ a ∈ J, ∀ b, b ≤ a → b ∈ J := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.Nonempty
    refine ⟨h.IsLowerSet bot_le hx, fun a ha b hb => ?_, fun a ha b hba => h.IsLowerSet hba ha⟩
    obtain ⟨c, hc, hac, hbc⟩ := h.Directed a ha b hb
    exact h.IsLowerSet (sup_le hac hbc) hc
  · rintro ⟨h0, hsup, hle⟩
    exact ⟨fun a b hba ha => hle a ha b hba, ⟨⊥, h0⟩,
      fun a ha b hb => ⟨a ⊔ b, hsup a ha b hb, le_sup_left, le_sup_right⟩⟩

/-- 定理 33.3 第 1 条的证明：一族理想 `S` 的上确界由这样的 `x` 组成：有 `⋃S` 中有限多个元素
`j₁, …, jₘ` 使 `x ≤ j₁ ∨ ⋯ ∨ jₘ`。 -/
theorem mem_sSup_iff {S : Set (Ideal B)} {x : B} :
    x ∈ sSup S ↔ ∃ t : Finset B, (∀ j ∈ t, ∃ J ∈ S, j ∈ J) ∧ x ≤ t.sup id := by
  classical
  -- 右边的集合是理想。
  have hK : Order.IsIdeal {x : B | ∃ t : Finset B, (∀ j ∈ t, ∃ J ∈ S, j ∈ J) ∧ x ≤ t.sup id} := by
    refine (isIdeal_iff _).2 ⟨⟨∅, by simp, by simp⟩, ?_, ?_⟩
    · rintro a ⟨t, ht, hat⟩ b ⟨t', ht', hbt'⟩
      refine ⟨t ∪ t', fun j hj => ?_, ?_⟩
      · rcases Finset.mem_union.1 hj with h | h
        exacts [ht j h, ht' j h]
      · rw [Finset.sup_union]
        exact sup_le_sup hat hbt'
    · rintro a ⟨t, ht, hat⟩ b hba
      exact ⟨t, ht, hba.trans hat⟩
  constructor
  · -- 它包含 `S` 的每个成员，所以包含上确界。
    intro hx
    have hle : sSup S ≤ hK.toIdeal := sSup_le fun J hJ y hy =>
      ⟨{y}, by simpa using ⟨J, hJ, hy⟩, by simp⟩
    exact hle hx
  · -- 反过来，`t` 的元素都属于上确界，理想对有限并和较小的元素封闭。
    rintro ⟨t, ht, hxt⟩
    refine (sSup S).lower hxt ((finsetSup_mem_iff _).2 fun j hj => ?_)
    obtain ⟨J, hJ, hjJ⟩ := ht j hj
    exact le_sSup hJ hjJ

/-- 定理 33.3 第 1 条（分配律）：`J ∧ ⋁S ≤ ⋁{J ∧ K : K ∈ S}`。设 `x ∈ J`，
`x ≤ j₁ ∨ ⋯ ∨ jₘ`，则 `x = (x ∧ j₁) ∨ ⋯ ∨ (x ∧ jₘ)`，每个 `x ∧ jᵣ` 属于 `J` 与某个 `K` 的交。 -/
theorem ideal_inf_sSup_le (J : Ideal B) (S : Set (Ideal B)) : J ⊓ sSup S ≤ ⨆ K ∈ S, J ⊓ K := by
  classical
  rintro x ⟨hxJ, hxS⟩
  obtain ⟨t, ht, hxt⟩ := mem_sSup_iff.1 hxS
  rw [← sSup_image]
  refine mem_sSup_iff.2 ⟨t.image (x ⊓ ·), ?_, ?_⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨K, hK, hjK⟩ := ht j hj
    exact ⟨J ⊓ K, ⟨K, hK, rfl⟩, J.lower inf_le_left hxJ, K.lower inf_le_right hjK⟩
  · calc x = x ⊓ t.sup id := (inf_eq_left.2 hxt).symm
      _ = t.sup fun j => x ⊓ j := Finset.sup_inf_distrib_left _ _ _
      _ = (t.image (x ⊓ ·)).sup id := by rw [Finset.sup_image]; rfl
      _ ≤ _ := le_rfl

/-- 定理 33.3 第 1 条：`Idl(B)` 是框架。完备格的结构是 Mathlib 的，分配律是 `ideal_inf_sSup_le`。 -/
instance instFrame : Order.Frame (Ideal B) := .ofMinimalAxioms ⟨ideal_inf_sSup_le⟩

/-- 定理 33.3 第 1 条：`Idl(B)` 满足框架的分配律 `J ∧ ⋁S = ⋁{J ∧ K : K ∈ S}`（定义 33.2）。 -/
theorem ideal_inf_sSup_eq (J : Ideal B) (S : Set (Ideal B)) : J ⊓ sSup S = ⨆ K ∈ S, J ⊓ K :=
  inf_sSup_eq

/-- 定理 33.3：`↓(b ∨ c) = ↓b ∨ ↓c`。 -/
theorem principal_sup (b c : B) : principal (b ⊔ c) = principal b ⊔ principal c := by
  ext x
  simp only [SetLike.mem_coe, mem_principal, mem_sup]
  exact ⟨fun h => ⟨b, le_rfl, c, le_rfl, h⟩, fun ⟨i, hi, j, hj, h⟩ => h.trans (sup_le_sup hi hj)⟩

/-- 定理 33.3：`↓(b ∧ c) = ↓b ∧ ↓c`。 -/
theorem principal_inf (b c : B) : principal (b ⊓ c) = principal b ⊓ principal c := by
  ext x
  simp only [SetLike.mem_coe, mem_principal, mem_inf, le_inf_iff]

/-- 定理 33.3 第 1 条：`Idl(B)` 的每个理想 `J` 是 `↓b`（`b ∈ J`）的上确界。 -/
theorem ideal_eq_sSup_principal (J : Ideal B) : J = sSup (principal '' (J : Set B)) := by
  refine le_antisymm (fun x hx => ?_) (sSup_le ?_)
  · exact le_sSup (Set.mem_image_of_mem principal hx) (mem_principal.2 le_rfl)
  · rintro _ ⟨b, hb, rfl⟩
    exact principal_le_iff.2 hb

end DistribLattice

section Boolean

variable {B : Type u} [BooleanAlgebra B]

/-- 定理 33.3 第 1 条：`↓b` 有补元 `↓b'`：`↓b ∧ ↓b' = ↓0`，`↓b ∨ ↓b'` 含有 `b ∨ b' = 1`。 -/
theorem isCompl_principal (b : B) : IsCompl (principal b) (principal bᶜ) := by
  constructor
  · rw [disjoint_iff, ← principal_inf, inf_compl_eq_bot, principal_bot]
  · rw [codisjoint_iff, ← principal_sup, sup_compl_eq_top, principal_top]

/-- 定理 33.3 第 1 条：`Idl(B)` 的每个元素都是有补元的元素的上确界。 -/
theorem exists_sSup_complemented (J : Ideal B) :
    ∃ S : Set (Ideal B), (∀ K ∈ S, IsComplemented K) ∧ J = sSup S :=
  ⟨principal '' (J : Set B), by rintro _ ⟨b, -, rfl⟩; exact ⟨_, isCompl_principal b⟩,
    ideal_eq_sSup_principal J⟩

/-- 定理 33.3 第 1 条：以 `Idl(B)` 为框架的 locale 是紧的。若 `⋁ₖ Jₖ = B`，则
`1 ≤ j₁ ∨ ⋯ ∨ jₘ`，这有限多个 `jᵣ` 所在的有限多个 `Jₖ` 的上确界已经是 `B`。 -/
theorem ideal_isCompactElement_top : IsCompactElement (⊤ : Ideal B) := by
  classical
  rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]
  intro S hS
  have htop : (⊤ : B) ∈ sSup S := hS (top_mem_iff_eq_top.2 rfl)
  obtain ⟨t, ht, htt⟩ := mem_sSup_iff.1 htop
  -- 对 `t` 的每个元素取一个包含它的 `Jₖ`（有限多次选取）。
  choose! J hJS hjJ using ht
  refine ⟨t.image J, fun K hK => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hK
    exact hJS j hj
  · have hmem : t.sup id ∈ (t.image J).sup id := (finsetSup_mem_iff _).2 fun j hj =>
      (Finset.le_sup (f := id) (Finset.mem_image_of_mem J hj)) (hjJ j hj)
    rw [← top_mem_iff_eq_top.1 ((t.image J).sup id |>.lower htt hmem)]

/-- 定理 33.3 第 1 条：`b ↦ ↓b` 是从 `B` 到 `Idl(B)` 中全体有补元的元素的双射。
满射：若 `J` 有补元 `K`，则 `1 ≤ j ∨ k`（`j ∈ J`，`k ∈ K`），对 `x ∈ J` 有
`x = (x ∧ j) ∨ (x ∧ k)`，而 `x ∧ k ∈ J ∩ K = {0}`，所以 `J = ↓j`。 -/
theorem principal_bijective :
    Function.Bijective (fun b : B => (⟨principal b, _, isCompl_principal b⟩ : Complementeds (Ideal B))) := by
  constructor
  · intro b c h
    have h' : principal b = principal c := congrArg Subtype.val h
    exact le_antisymm (mem_principal.1 (h' ▸ mem_principal_self)) (mem_principal.1 (h' ▸ mem_principal_self))
  · rintro ⟨J, K, hJK⟩
    have hjk : (⊤ : B) ∈ J ⊔ K := by rw [hJK.sup_eq_top]; exact top_mem_iff_eq_top.2 rfl
    obtain ⟨j, hj, k, hk, hle⟩ := mem_sup.1 hjk
    refine ⟨j, Subtype.ext (le_antisymm (principal_le_iff.2 hj) fun x hx => ?_)⟩
    -- `x ∧ k` 属于 `J ∧ K = ↓0`。
    have hxk : x ⊓ k ∈ J ⊓ K := ⟨J.lower inf_le_left hx, K.lower inf_le_right hk⟩
    rw [hJK.inf_eq_bot, ← principal_bot, mem_principal, le_bot_iff] at hxk
    have : x = x ⊓ j ⊔ x ⊓ k := by
      rw [← inf_sup_left, inf_eq_left.2 (le_top.trans hle)]
    show x ≤ j
    rw [this, hxk, sup_bot_eq]
    exact inf_le_right

end Boolean

section Converse

variable {L : Type u} [Order.Frame L]

/-- 定理 33.3 第 2 条的证明：设以 `L` 为框架的 locale 是紧的，`c` 有补元，`c ≤ ⋁S`。
则 `c` 已经不大于 `S` 中有限多个元素的并。 -/
theorem IsComplemented.exists_finset_le (hc : IsCompactElement (⊤ : L)) {c : L}
    (hcc : IsComplemented c) {S : Set L} (hS : c ≤ sSup S) : ∃ F : Finset L, ↑F ⊆ S ∧ c ≤ F.sup id := by
  obtain ⟨c', hc'⟩ := hcc
  refine exists_finset_le_of_inf_eq_bot hc hc'.inf_eq_bot (top_le_iff.1 ?_)
  calc (⊤ : L) = c' ⊔ c := by rw [sup_comm, hc'.sup_eq_top]
    _ ≤ c' ⊔ sSup S := sup_le_sup_left hS _

/-- 定理 33.3 第 2 条的证明：`φ(u) = {c ∈ C : c ≤ u}` 是 `C` 的理想。 -/
def idealBelow (u : L) : Ideal (Complementeds L) :=
  IsIdeal.toIdeal (I := {c : Complementeds L | (c : L) ≤ u}) ((isIdeal_iff _).2
    ⟨bot_le, fun a ha b hb => by simpa [Complementeds.coe_sup] using sup_le ha hb,
      fun a ha b hba => (Subtype.coe_le_coe.2 hba).trans ha⟩)

/-- 定理 33.3 第 2 条的证明：`c ∈ φ(u)` 当且仅当 `c ≤ u`。 -/
theorem mem_idealBelow {u : L} {c : Complementeds L} : c ∈ idealBelow u ↔ (c : L) ≤ u := Iff.rfl

/-- 定理 33.3 第 2 条：设 `L` 是框架，`0 ≠ 1`，以 `L` 为框架的 locale 是紧的，`L` 的每个元素都是
有补元的元素的上确界。则 `L` 中有补元的元素组成的布尔代数 `C`（Mathlib 的 `Complementeds L`）
满足 `0 ≠ 1`，并且 `u ↦ {c ∈ C : c ≤ u}` 是从 `L` 到 `Idl(C)` 的保序双射，它的逆也保序。 -/
theorem orderIso_ideal_complementeds (h01 : (⊥ : L) ≠ ⊤) (hc : IsCompactElement (⊤ : L))
    (hgen : ∀ u : L, ∃ S : Set L, (∀ c ∈ S, IsComplemented c) ∧ u = sSup S) :
    (⊥ : Complementeds L) ≠ ⊤ ∧
      ∃ e : L ≃o Ideal (Complementeds L), ∀ u (c : Complementeds L), c ∈ e u ↔ (c : L) ≤ u := by
  classical
  refine ⟨fun h => h01 (congrArg Subtype.val h), ?_⟩
  -- `ψ(J) = ⋁J`。
  let ψ : Ideal (Complementeds L) → L := fun J => sSup (Subtype.val '' (J : Set (Complementeds L)))
  have hψmono : Monotone ψ := fun J K hJK => sSup_le_sSup (Set.image_mono hJK)
  -- `ψ(φ(u)) = u`：由假设，`u` 是不大于它的有补元的元素的上确界。
  have hψφ : ∀ u, ψ (idealBelow u) = u := by
    intro u
    refine le_antisymm (sSup_le ?_) ?_
    · rintro _ ⟨c, hc, rfl⟩
      exact hc
    · obtain ⟨S, hSc, rfl⟩ := hgen u
      refine sSup_le fun s hs => le_sSup ⟨⟨s, hSc s hs⟩, ?_, rfl⟩
      exact le_sSup hs
  -- `C` 的理想中有限多个元素的并仍在理想中。
  have hfin : ∀ (J : Ideal (Complementeds L)) (F : Finset L),
      ↑F ⊆ Subtype.val '' (J : Set (Complementeds L)) → ∃ d ∈ J, F.sup id ≤ (d : L) := by
    intro J F
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨⊥, J.bot_mem, by simp⟩
    | insert f F _ ih =>
      intro hF
      obtain ⟨d₁, hd₁, rfl⟩ := hF (Finset.mem_insert_self _ _)
      obtain ⟨d₂, hd₂, hle⟩ := ih fun x hx => hF (Finset.mem_insert_of_mem hx)
      refine ⟨d₁ ⊔ d₂, sup_mem hd₁ hd₂, ?_⟩
      rw [Finset.sup_insert, Complementeds.coe_sup]
      exact sup_le_sup_left hle _
  -- `φ(ψ(J)) = J`：`c ≤ ⋁J` 推出 `c ≤ j₁ ∨ ⋯ ∨ jₘ ∈ J`，所以 `c ∈ J`。
  have hφψ : ∀ J, idealBelow (ψ J) = J := by
    intro J
    ext c
    simp only [SetLike.mem_coe, mem_idealBelow]
    constructor
    · intro hc'
      obtain ⟨F, hF, hcF⟩ := IsComplemented.exists_finset_le hc c.2 hc'
      obtain ⟨d, hd, hFd⟩ := hfin J F hF
      exact J.lower (Subtype.coe_le_coe.1 (hcF.trans hFd)) hd
    · intro hcJ
      exact le_sSup ⟨c, hcJ, rfl⟩
  refine ⟨{ toFun := idealBelow, invFun := ψ, left_inv := hψφ, right_inv := hφψ,
            map_rel_iff' := ?_ }, fun u c => Iff.rfl⟩
  intro u v
  constructor
  · intro h
    simpa only [Equiv.coe_fn_mk, hψφ] using hψmono h
  · intro h c hc
    exact (mem_idealBelow.1 hc).trans h

end Converse

end AC.Ch33
