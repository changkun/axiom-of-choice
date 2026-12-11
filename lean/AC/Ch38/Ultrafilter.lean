import AC.Sec06.Topology
import AC.Ch07.Ultrafilter
import AC.Ch12.Ultrafilter
import AC.Ch22.Baire
import AC.Ch22.Additive

/-!
# 非主超滤子没有 Baire 性质（命题 38.3）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 超滤子是 Mathlib 的 `Ultrafilter ℕ`，非主超滤子写成 `¬ AC.Ch12.IsPrincipal 𝓤`（定义 12.1）。
* `{0,1}^ℕ` 与第 22 章一样写成带乘积拓扑的 `ℕ → Bool`，点 `χ` 对应 `ℕ` 的子集 `AC.Ch22.toSet χ`；
  超滤子 `𝓤` 作为 `{0,1}^ℕ` 的子集是 `ultraSet 𝓤`，即特征函数属于 `𝓤` 的点组成的集合。
* 贫集和 Baire 性质是第 0.6 节的 `AC.Sec06.IsMeagerSet` 和 `AC.Sec06.HasBaireProperty`；同胚把贫集映成贫集、
  两个贫集的并是贫集也是那里的 `IsMeagerSet.image_homeomorph` 和 `IsMeagerSet.union`。基本开集 `N_s` 是
  Mathlib 的 `PiNat.cylinder s l`，`{0,1}^ℕ` 不是贫集由第 22 章的 `AC.Ch22.not_isMeagerSet_of_isOpen`
  （Baire 纲定理，定理 0.6.5）得到。
* 证明按正文。正文对长度为 `n` 的每个串 `t` 一次翻转 `s` 与 `t` 不同的坐标，再取 `2^n` 个 `N_t` 的并；
  这里每次只翻转一个坐标（第 22 章的 `AC.Ch22.flipHomeomorph`），由 `N_s \ 𝓤` 是贫集逐步得到更短的
  串的同样结论，直到空串，`N_∅` 是整个空间。正文的第一件事只用于改变一个元素的情形。
* `exists_nonprincipal_ultrafilter`：Lean 中有 `ℕ` 上的非主超滤子，命题 38.3 的假设能够满足；
  命题 38.3 的证明不用它，超滤子只来自假设。
-/

namespace AC.Ch38

open Set
open AC.Sec06 (IsMeagerSet HasBaireProperty)
open AC.Ch22 (toSet flipAt flipHomeomorph)

/-- 命题 38.3：超滤子 `𝓤` 作为 `{0,1}^ℕ` 的子集，即特征函数属于 `𝓤` 的 0-1 序列组成的集合。 -/
def ultraSet (𝓤 : Ultrafilter ℕ) : Set (ℕ → Bool) := {χ | toSet χ ∈ 𝓤}

/-- 命题 38.3 的证明：取补集的映射 `c`，`c(A) = ℕ \ A`，即把每个坐标的 `0`、`1` 互换。 -/
def complMap (χ : ℕ → Bool) : ℕ → Bool := fun n => !χ n

/-- 命题 38.3 的证明：`c` 两次是恒等映射。 -/
theorem complMap_complMap (χ : ℕ → Bool) : complMap (complMap χ) = χ :=
  funext fun n => Bool.not_not (χ n)

/-- 命题 38.3 的证明：`c` 连续。 -/
theorem continuous_complMap : Continuous complMap :=
  continuous_pi fun n => (continuous_of_discreteTopology (f := not)).comp (continuous_apply n)

/-- 命题 38.3 的证明（第二件事）：`c` 是 `{0,1}^ℕ` 到自身的同胚。 -/
def complHomeomorph : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun := complMap
  invFun := complMap
  left_inv := complMap_complMap
  right_inv := complMap_complMap
  continuous_toFun := continuous_complMap
  continuous_invFun := continuous_complMap

/-- 命题 38.3 的证明：`c(A) ∈ 𝓤` 当且仅当 `A ∉ 𝓤`，即 `c` 把 `𝓤` 映成它的补集。 -/
theorem complMap_mem_iff (𝓤 : Ultrafilter ℕ) (χ : ℕ → Bool) :
    complMap χ ∈ ultraSet 𝓤 ↔ χ ∉ ultraSet 𝓤 := by
  have h : toSet (complMap χ) = (toSet χ)ᶜ := by
    ext n
    simp [toSet, complMap]
  simp only [ultraSet, mem_ofPred_eq, h]
  exact Ultrafilter.compl_mem_iff_notMem

/-- 命题 38.3 的证明：`c` 下的像 `c[A]` 就是原像 `c⁻¹[A]`，因为 `c` 是它自己的逆。 -/
theorem image_complHomeomorph (A : Set (ℕ → Bool)) : complHomeomorph '' A = complMap ⁻¹' A :=
  complHomeomorph.image_eq_preimage_symm A

/-- 命题 38.3 的证明（第一件事，改变一个元素的情形）：设 `𝓤` 是非主超滤子，翻转第 `n` 个坐标，即把 `A` 换成
`A \ {n}` 或 `A ∪ {n}`，不改变它是否属于 `𝓤`。余有限集 `ℕ \ {n}` 属于 `𝓤`（定理 12.1 第 3 条）。 -/
theorem flipAt_mem_iff {𝓤 : Ultrafilter ℕ} (h𝓤 : ¬ AC.Ch12.IsPrincipal 𝓤) (n : ℕ)
    (χ : ℕ → Bool) : flipAt n χ ∈ ultraSet 𝓤 ↔ χ ∈ ultraSet 𝓤 := by
  have hco : ({n}ᶜ : Set ℕ) ∈ 𝓤 :=
    AC.Ch12.mem_of_compl_finite 𝓤 h𝓤 (by rw [compl_compl]; exact finite_singleton n)
  -- `A ∈ 𝓤` 推出 `A \ {n} ∈ 𝓤`，而翻转以后的集合包含 `A \ {n}`。
  have key : ∀ ψ : ℕ → Bool, ψ ∈ ultraSet 𝓤 → flipAt n ψ ∈ ultraSet 𝓤 := by
    intro ψ hψ
    refine Filter.mem_of_superset (Filter.inter_mem hψ hco) fun i hi => ?_
    have hin : i ≠ n := hi.2
    have hψi : ψ i = true := hi.1
    show flipAt n ψ i = true
    simp [flipAt, hin, hψi]
  refine ⟨fun h => ?_, key χ⟩
  have := key _ h
  rwa [AC.Ch22.flipAt_flipAt] at this

/-- 命题 38.3 的证明：设 `𝓤` 是非主超滤子，`N_s \ 𝓤` 是贫集，其中 `N_s` 由 `s` 的前 `l + 1` 个坐标确定。则
`s` 的前 `l` 个坐标确定的 `N_s` 也满足 `N_s \ 𝓤` 是贫集：它包含于原来的集合和它在第 `l` 个坐标的翻转之下的
像的并。 -/
theorem isMeagerSet_cylinder_pred {𝓤 : Ultrafilter ℕ} (h𝓤 : ¬ AC.Ch12.IsPrincipal 𝓤)
    (s : ℕ → Bool) (l : ℕ) (h : IsMeagerSet (PiNat.cylinder s (l + 1) \ ultraSet 𝓤)) :
    IsMeagerSet (PiNat.cylinder s l \ ultraSet 𝓤) := by
  refine (h.union (h.image_homeomorph (flipHomeomorph l))).subset fun χ hχ => ?_
  obtain ⟨hχs, hχU⟩ := hχ
  by_cases hl : χ l = s l
  · -- `χ` 在第 `l` 个坐标与 `s` 相同。
    refine Or.inl ⟨fun i hi => ?_, hχU⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact hχs i hi
    · exact hl
  · -- 否则 `χ` 是 `flipAt l χ` 的翻转，`flipAt l χ ∈ N_s`。
    refine Or.inr ⟨flipAt l χ, ⟨fun i hi => ?_, fun h' => hχU ((flipAt_mem_iff h𝓤 l χ).1 h')⟩,
      AC.Ch22.flipAt_flipAt l χ⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · have : i ≠ l := Nat.ne_of_lt hi
      simp only [flipAt, this, ↓reduceIte]
      exact hχs i hi
    · simp only [flipAt, ↓reduceIte]
      cases h1 : χ i <;> cases h2 : s i <;> simp_all

/-- 命题 38.3 的证明：设 `𝓤` 是非主超滤子，某个 `N_s \ 𝓤` 是贫集。则 `𝓤` 的补集是贫集。 -/
theorem isMeagerSet_compl_of_cylinder {𝓤 : Ultrafilter ℕ} (h𝓤 : ¬ AC.Ch12.IsPrincipal 𝓤)
    (s : ℕ → Bool) (l : ℕ) (h : IsMeagerSet (PiNat.cylinder s l \ ultraSet 𝓤)) :
    IsMeagerSet (ultraSet 𝓤)ᶜ := by
  induction l with
  | zero => simpa [PiNat.cylinder_zero, compl_eq_univ_sdiff] using h
  | succ l ih => exact ih (isMeagerSet_cylinder_pred h𝓤 s l h)

/-- 命题 38.3（非主超滤子没有 Baire 性质）：设 `𝓤` 是 `ℕ` 上的非主超滤子。则 `𝓤` 作为 `{0,1}^ℕ` 的子集没有
Baire 性质。 -/
theorem not_hasBaireProperty_ultrafilter (𝓤 : Ultrafilter ℕ) (h𝓤 : ¬ AC.Ch12.IsPrincipal 𝓤) :
    ¬ HasBaireProperty (ultraSet 𝓤) := by
  rintro ⟨G, hGo, hM⟩
  -- 若 `𝓤` 是贫集，它在 `c` 下的像即补集也是贫集，`{0,1}^ℕ` 是两个贫集的并，与 Baire 纲定理矛盾。
  have key : ¬ IsMeagerSet (ultraSet 𝓤) := by
    intro hU
    have hc : IsMeagerSet (ultraSet 𝓤)ᶜ := by
      have := hU.image_homeomorph complHomeomorph
      rwa [image_complHomeomorph,
        show complMap ⁻¹' ultraSet 𝓤 = (ultraSet 𝓤)ᶜ from ext fun χ => complMap_mem_iff 𝓤 χ] at this
    have huniv := hU.union hc
    rw [union_compl_self] at huniv
    exact AC.Ch22.not_isMeagerSet_of_isOpen isOpen_univ ⟨fun _ => false, trivial⟩ huniv
  rcases G.eq_empty_or_nonempty with rfl | ⟨χ, hχ⟩
  · -- `G = ∅`：`𝓤` 是贫集。
    exact key (hM.subset fun ψ hψ => Or.inl ⟨hψ, notMem_empty ψ⟩)
  · -- `G` 非空：它包含某个 `N_s`，`N_s \ 𝓤` 包含于对称差，是贫集。
    obtain ⟨l, hl⟩ := AC.Ch22.exists_cylinder_subset hGo hχ
    have h1 : IsMeagerSet (PiNat.cylinder χ l \ ultraSet 𝓤) :=
      hM.subset fun ψ hψ => Or.inr ⟨hl hψ.1, hψ.2⟩
    -- 于是 `𝓤` 的补集是贫集，它在 `c` 下的像 `𝓤` 也是贫集。
    have hc := (isMeagerSet_compl_of_cylinder h𝓤 χ l h1).image_homeomorph complHomeomorph
    rw [image_complHomeomorph,
      show complMap ⁻¹' (ultraSet 𝓤)ᶜ = ultraSet 𝓤 from
        ext fun ψ => by simp [complMap_mem_iff]] at hc
    exact key hc

/-- 命题 38.3 之后：Lean 中有 `ℕ` 上的非主超滤子，所以命题 38.3 的假设能够满足。选择公理由 Lean 内置的选择公理直接
得到（`Set.Nonempty.some`），超滤子引理由定理 7.8（`AC.Ch07.ultrafilter_of_ac`）得到，非主超滤子由
定理 12.2（`AC.Ch12.exists_nonprincipal_nat`）得到。 -/
theorem exists_nonprincipal_ultrafilter : ∃ 𝓤 : Ultrafilter ℕ, ¬ AC.Ch12.IsPrincipal 𝓤 :=
  AC.Ch12.exists_nonprincipal_nat
    (AC.Ch07.ultrafilter_of_ac fun _ hS => ⟨fun i => (hS i).some, fun i => (hS i).some_mem⟩)

end AC.Ch38
