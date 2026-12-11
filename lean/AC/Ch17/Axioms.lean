import AC.Ch17.Formulas

/-!
# 置换模型满足带原子的集合论（定理 17.1 第 3 条）

`ZFA` 的公理逐条写成类 `U` 的性质，按定义 17.1 的读法：公理断言存在的对象是集合，量词取遍 `U`。
`U` 是传递的，所以"`z ∈ x`"在 `U` 中与在整个宇宙中意思相同。分离模式和替换模式对 Foundation 的
`ℒₛₑₜ` 的公式陈述：公式有 `k` 个参数 `p : Fin k → U`，在子结构 `U` 中计算；常元 `A` 可以作为参数，
因为 `A ∈ U`。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch17

universe u

open FFL FFL.FirstOrder Obj

variable {A : Type u} {G : Subgroup (Equiv.Perm A)} {F : Set (Subgroup (Equiv.Perm A))}

/-- 定理 17.1 第 3 条的证明所用：`π (⋃ x) = ⋃ (π x)`。 -/
theorem smul_sUnion (π : Equiv.Perm A) (x : Obj A) : π • sUnion x = sUnion (π • x) :=
  smul_eq_of_mem_iff π (isSet_sUnion x) (isSet_sUnion _) fun z => by
    simp only [mem_sUnion, mem_smul_iff]
    constructor
    · rintro ⟨y, hy, hz⟩
      exact ⟨π⁻¹ • y, hy, (smul_mem_smul_iff π⁻¹).2 hz⟩
    · rintro ⟨y, hy, hz⟩
      refine ⟨π • y, by rwa [inv_smul_smul], ?_⟩
      have := (smul_mem_smul_iff π).2 hz
      rwa [smul_inv_smul] at this

/-- 定理 17.1 第 3 条的证明所用：有限多个对称的对象有一个公共的 `H ∈ F`，`H` 中的置换都不动它们。 -/
theorem exists_mem_fixing (hF : IsNormalFilter G F) {k : ℕ} (p : Fin k → Obj A)
    (hp : ∀ i, IsSymmetric G F (p i)) : ∃ H ∈ F, ∀ π ∈ H, ∀ i, π • p i = p i := by
  induction k with
  | zero => exact ⟨G, hF.top_mem, fun _ _ i => i.elim0⟩
  | succ k ih =>
    obtain ⟨H, hH, h⟩ := ih (fun i => p i.succ) fun i => hp i.succ
    refine ⟨H ⊓ sym G (p 0), hF.inf_mem _ hH _ (hp 0), fun π hπ i => ?_⟩
    obtain ⟨hπH, hπ0⟩ := Subgroup.mem_inf.1 hπ
    refine Fin.cases ?_ (fun i => h π hπH i) i
    exact (mem_sym.1 hπ0).2

/-- 定理 17.1 第 3 条（外延公理）：`U` 中的两个集合，在 `U` 中元素相同就相等。 -/
theorem U_extensionality {x y : Obj A} (hx : x ∈ U G F) (hy : y ∈ U G F) (hxs : IsSet x)
    (hys : IsSet y) (h : ∀ z ∈ U G F, z ∈ x ↔ z ∈ y) : x = y :=
  ext hxs hys fun z => ⟨fun hz => (h z (U_trans hx hz)).1 hz, fun hz => (h z (U_trans hy hz)).2 hz⟩

/-- 定理 17.1 第 3 条（定义 17.1 第 1 条和空集公理）：`A ∈ U` 是集合，`A` 的元素没有元素；
空集属于 `U`。 -/
theorem U_atoms_empty (hF : IsNormalFilter G F) :
    (atoms ∈ U G F ∧ IsSet (atoms : Obj A) ∧ ∀ a ∈ (atoms : Obj A), ∀ z, z ∉ a) ∧
      (empty ∈ U G F ∧ IsSet (empty : Obj A) ∧ ∀ z, z ∉ (empty : Obj A)) := by
  refine ⟨⟨atoms_mem_U hF, isSet_atoms, fun a ha z => ?_⟩,
    ⟨mem_U_of_isPure hF ⟨isSet_empty, fun _ h => (not_mem_empty h).elim⟩, isSet_empty,
      fun _ => not_mem_empty⟩⟩
  obtain ⟨b, rfl⟩ := mem_atoms.1 ha
  exact not_mem_atom

/-- 定理 17.1 第 3 条（配对公理）：`x, y ∈ U` 推出 `{x, y} ∈ U`。 -/
theorem U_pairing (hF : IsNormalFilter G F) {x y : Obj A} (hx : x ∈ U G F) (hy : y ∈ U G F) :
    pair x y ∈ U G F := pair_mem_U hF hx hy

/-- 定理 17.1 第 3 条（并集公理）：`x ∈ U` 推出 `⋃ x ∈ U`；`sym_G(⋃ x) ⊇ sym_G(x)`。 -/
theorem U_union (hF : IsNormalFilter G F) {x : Obj A} (hx : x ∈ U G F) : sUnion x ∈ U G F := by
  refine mem_U_iff.2 ⟨isSymmetric_of_le hF (mem_U_iff.1 hx).1 fun π hπ => ?_, fun z hz => ?_⟩
  · rw [smul_sUnion, (mem_sym.1 hπ).2]
  · obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
    exact U_trans (U_trans hx hy) hz

/-- 定理 17.1 第 3 条（幂集公理）：`x ∈ U` 时，`x` 在 `U` 中的幂集 `𝒫(x) ∩ U` 属于 `U`，它的元素
恰好是 `x` 的属于 `U` 的子集。 -/
theorem U_power (hF : IsNormalFilter G F) {x : Obj A} (hx : x ∈ U G F) :
    powersetIn (U G F) x ∈ U G F ∧
      ∀ z, z ∈ powersetIn (U G F) x ↔ (IsSet z ∧ Subset z x) ∧ z ∈ U G F := by
  refine ⟨mem_U_iff.2 ⟨isSymmetric_of_le hF (mem_U_iff.1 hx).1 fun π hπ => ?_, fun z hz => ?_⟩,
    fun z => by simp only [powersetIn, mem_sep, mem_powerset]; rfl⟩
  · obtain ⟨hπG, hπx⟩ := mem_sym.1 hπ
    rw [powersetIn, smul_sep, smul_powerset, hπx]
    congr 1
    funext z
    exact propext (smul_mem_U_iff hF (G.inv_mem hπG))
  · exact (mem_sep.1 hz).2

/-- 定理 17.1 第 3 条（无穷公理）的证明所用：`nat (n + 1) = nat n ∪ {nat n}`。 -/
theorem nat_succ_mem_iff (n : ℕ) (z : Obj A) :
    z ∈ (nat (n + 1) : Obj A) ↔ z ∈ (nat n : Obj A) ∨ z = nat n := by
  simp only [mem_nat]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · exact Or.inl ⟨k, h, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨k, hk, rfl⟩ | rfl)
    · exact ⟨k, hk.trans (Nat.lt_succ_self n), rfl⟩
    · exact ⟨n, Nat.lt_succ_self n, rfl⟩

/-- 定理 17.1 第 3 条（无穷公理）：`U` 中有集合 `w`，它含一个没有元素的集合，并且对 `w` 的每个元素 `x`，
`x ∪ {x}` 也属于 `w`。`w` 是 `ω`。 -/
theorem U_infinity (hF : IsNormalFilter G F) :
    ∃ w ∈ U G F, IsSet w ∧ (∃ o ∈ w, IsSet o ∧ ∀ z, z ∉ o) ∧
      ∀ x ∈ w, ∃ y ∈ w, ∀ z, z ∈ y ↔ z ∈ x ∨ z = x := by
  refine ⟨omega, mem_U_of_isPure hF isPure_omega, isPure_omega.isSet,
    ⟨nat 0, mem_omega.2 ⟨0, rfl⟩, isSet_nat 0, fun z hz => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨k, hk, -⟩ := mem_nat.1 hz
    exact Nat.not_lt_zero k hk
  · obtain ⟨n, rfl⟩ := mem_omega.1 hx
    exact ⟨nat (n + 1), mem_omega.2 ⟨n + 1, rfl⟩, nat_succ_mem_iff n⟩

/-- 定理 17.1 第 3 条（正则公理）：`U` 中非空的集合 `x` 有一个属于 `U` 的元素 `y`，`x` 的元素都不属于 `y`。 -/
theorem U_regularity {x : Obj A} (hx : x ∈ U G F) (hne : ∃ y ∈ U G F, y ∈ x) :
    ∃ y ∈ U G F, y ∈ x ∧ ∀ z ∈ U G F, z ∈ x → z ∉ y := by
  obtain ⟨y, -, hy⟩ := hne
  obtain ⟨y, hy, hmin⟩ := mem_wf.has_min {y | y ∈ x} ⟨y, hy⟩
  exact ⟨y, U_trans hx hy, hy, fun z _ hz hzy => hmin z hz hzy⟩

/-- 定理 17.1 第 3 条（分离模式）：对 `ℒₛₑₜ` 的公式 `φ(z, p₁, …, p_k)` 和 `x, p₁, …, p_k ∈ U`，
`{z ∈ x : φ^U(z, p)}` 是属于 `U` 的集合。 -/
theorem U_separation (hF : IsNormalFilter G F) {k : ℕ} (φ : SetTheorySemisentence (k + 1))
    (x : U G F) (p : Fin k → U G F) :
    ∃ y : U G F, IsSet y.1 ∧ ∀ z : U G F, z ∈ y ↔ z ∈ x ∧ Semiformula.Eval (Matrix.vecCons z p) Empty.elim φ := by
  classical
  let P : Obj A → Prop := fun z => ∃ hz : z ∈ U G F, Semiformula.Eval (Matrix.vecCons ⟨z, hz⟩ p) Empty.elim φ
  obtain ⟨H, hH, hHp⟩ := exists_mem_fixing hF (fun i => (p i).1) fun i => (mem_U_iff.1 (p i).2).1
  have hyU : sep x.1 P ∈ U G F := by
    refine mem_U_iff.2 ⟨isSymmetric_of_le hF (hF.inf_mem _ hH _ (mem_U_iff.1 x.2).1)
      fun π hπ => ?_, fun z hz => U_trans x.2 (mem_sep.1 hz).1⟩
    obtain ⟨hπH, hπx⟩ := Subgroup.mem_inf.1 hπ
    obtain ⟨hπG, hπx⟩ := mem_sym.1 hπx
    rw [smul_sep, hπx]
    congr 1
    funext z
    refine propext ⟨fun ⟨hz, h⟩ => ?_, fun ⟨hz, h⟩ => ?_⟩
    · refine ⟨(smul_mem_U_iff hF (G.inv_mem hπG)).1 hz, ?_⟩
      rw [eval_smulU hF hπG] at h
      convert h using 2
      refine funext fun i => Fin.cases ?_ (fun i => ?_) i
      · exact Subtype.ext (smul_inv_smul π z).symm
      · exact Subtype.ext (hHp π hπH i).symm
    · refine ⟨(smul_mem_U_iff hF (G.inv_mem hπG)).2 hz, ?_⟩
      rw [eval_smulU hF (G.inv_mem hπG)] at h
      convert h using 2
      refine funext fun i => Fin.cases ?_ (fun i => ?_) i
      · rfl
      · refine Subtype.ext ?_
        change (p i).1 = π⁻¹ • (p i).1
        rw [eq_comm, inv_smul_eq_iff, hHp π hπH i]
  refine ⟨⟨sep x.1 P, hyU⟩, isSet_sep _ _, fun z => ?_⟩
  change z.1 ∈ sep x.1 P ↔ z.1 ∈ x.1 ∧ _
  rw [mem_sep]
  exact and_congr_right fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨z.2, h⟩⟩

/-- 定理 17.1 第 3 条（替换模式）：对 `ℒₛₑₜ` 的公式 `φ(z, w, p₁, …, p_k)`，如果对 `x ∈ U` 的每个
元素 `z`，`U` 中恰有一个 `w` 使 `φ^U(z, w, p)`，那么像集 `{w : z ∈ x}` 是属于 `U` 的集合。 -/
theorem U_replacement (hF : IsNormalFilter G F) {k : ℕ} (φ : SetTheorySemisentence (k + 2))
    (x : U G F) (p : Fin k → U G F)
    (h : ∀ z : U G F, z ∈ x → ∃! w : U G F, Semiformula.Eval (Matrix.vecCons z (Matrix.vecCons w p)) Empty.elim φ) :
    ∃ y : U G F, IsSet y.1 ∧
      ∀ w : U G F, w ∈ y ↔ ∃ z : U G F, z ∈ x ∧ Semiformula.Eval (Matrix.vecCons z (Matrix.vecCons w p)) Empty.elim φ := by
  classical
  let Φ : U G F → U G F → Prop := fun z w => Semiformula.Eval (Matrix.vecCons z (Matrix.vecCons w p)) Empty.elim φ
  -- `Fz z` 是 `z` 对应的唯一的 `w`。
  let Fz : Obj A → Obj A := fun z =>
    if hz : ∃ hz : z ∈ U G F, ∃ w, Φ ⟨z, hz⟩ w then (Classical.choose hz.2).1 else empty
  have hFz : ∀ z : U G F, z ∈ x → ∃ hw : Fz z.1 ∈ U G F, Φ z ⟨Fz z.1, hw⟩ := fun z hz => by
    have hex : ∃ hz : z.1 ∈ U G F, ∃ w, Φ ⟨z.1, hz⟩ w := ⟨z.2, (h z hz).exists⟩
    simp only [Fz, hex, ↓reduceDIte]
    exact ⟨(Classical.choose hex.2).2, Classical.choose_spec hex.2⟩
  obtain ⟨H, hH, hHp⟩ := exists_mem_fixing hF (fun i => (p i).1) fun i => (mem_U_iff.1 (p i).2).1
  have hyU : image x.1 Fz ∈ U G F := by
    refine mem_U_iff.2 ⟨isSymmetric_of_le hF (hF.inf_mem _ hH _ (mem_U_iff.1 x.2).1)
      fun π hπ => ?_, fun w hw => ?_⟩
    · obtain ⟨hπH, hπx⟩ := Subgroup.mem_inf.1 hπ
      obtain ⟨hπG, hπx⟩ := mem_sym.1 hπx
      rw [smul_image, hπx]
      refine image_congr fun z hz => ?_
      -- `π (F (π⁻¹ z))` 满足 `φ(z, ·, p)`，由唯一性等于 `F z`。
      have hz' : π⁻¹ • z ∈ x.1 := by rw [← mem_smul_iff, hπx]; exact hz
      have hzU : z ∈ U G F := U_trans x.2 hz
      obtain ⟨hw, hΦ⟩ := hFz ⟨π⁻¹ • z, smul_mem_U hF (G.inv_mem hπG) hzU⟩ hz'
      obtain ⟨hw', hΦ'⟩ := hFz ⟨z, hzU⟩ hz
      have hΦπ : Φ ⟨z, hzU⟩ (smulU hF hπG ⟨Fz (π⁻¹ • z), hw⟩) := by
        have := (eval_smulU hF hπG φ _ Empty.elim).1 hΦ
        convert this using 2
        · funext i
          refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
          · exact Subtype.ext (smul_inv_smul π z).symm
          · rfl
          · exact Subtype.ext (hHp π hπH i).symm
      have := (h ⟨z, hzU⟩ hz).unique hΦπ hΦ'
      exact congrArg Subtype.val this
    · obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
      exact (hFz ⟨z, U_trans x.2 hz⟩ hz).1
  refine ⟨⟨image x.1 Fz, hyU⟩, isSet_image _ _, fun w => ?_⟩
  change w.1 ∈ image x.1 Fz ↔ _
  rw [mem_image]
  constructor
  · rintro ⟨z, hz, hzw⟩
    obtain ⟨hw, hΦ⟩ := hFz ⟨z, U_trans x.2 hz⟩ hz
    refine ⟨⟨z, U_trans x.2 hz⟩, hz, ?_⟩
    have : (⟨Fz z, hw⟩ : U G F) = w := Subtype.ext hzw
    rwa [this] at hΦ
  · rintro ⟨z, hz, hΦ⟩
    obtain ⟨hw, hΦ'⟩ := hFz z hz
    exact ⟨z.1, hz, congrArg Subtype.val ((h z hz).unique hΦ' hΦ)⟩

/-- 定理 17.1 第 3 条的推论：`G` 只含恒等置换时，`U` 是整个宇宙；所以定理 17.1 第 3 条也说 `Obj A`
本身满足这些公理。 -/
theorem U_bot_eq_univ : U ⊥ (finSupp (⊥ : Subgroup (Equiv.Perm A))) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  induction x using Obj.induction with
  | _ x ih =>
    refine mem_U_iff.2 ⟨⟨inf_le_left, ∅, Set.finite_empty, ?_⟩, ih⟩
    exact le_trans inf_le_left bot_le

end AC.Ch17
