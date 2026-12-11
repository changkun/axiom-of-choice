import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Module.Injective
import Mathlib.GroupTheory.Divisible
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Algebra.Rat
import AC.Defs

/-!
# 可除群与内射阿贝尔群（命题 8.11、命题 8.12、引理 8.13、定理 8.14）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

阿贝尔群是带有 `AddCommGroup` 结构的类型，运算写作加法；子群是 `AddSubgroup B`，同态是
`A →+ D`。"`g` 在 `A` 上等于 `f`"写成 `∀ a : A, g a = f a`。内射阿贝尔群的定义对任意的
`B` 说话，`IsInjectiveAbGroup.{w} D` 中的 `w` 是 `B` 所在的层。

* 命题 8.11、命题 8.12、引理 8.13 按正文的证明。
* 定理 8.14 引用 Mathlib 的 `Module.Baer.of_divisible` 和 `Module.Baer.extension_property_addMonoidHom`
  （Baer 判别法，证明用 Zorn 引理）。
* 定理 8.14 反方向（Blass 1979）只写陈述 `DivisibleInjectiveImpliesChoice`。
-/

namespace AC.Ch08

universe u v w

/-- 定义 8.4：阿贝尔群 `D` 是可除群，即对每个 `d` 和正整数 `n`，有 `e` 使 `n e = d`。 -/
def IsDivisible (D : Type u) [AddCommGroup D] : Prop :=
  ∀ (d : D) (n : ℕ), 0 < n → ∃ e : D, n • e = d

/-- 定义 8.5：`D` 是内射阿贝尔群，即对 `w` 层中任意阿贝尔群 `B`、子群 `A` 和同态 `f : A → D`，
有同态 `g : B → D` 在 `A` 上等于 `f`。 -/
def IsInjectiveAbGroup.{w', u'} (D : Type u') [AddCommGroup D] : Prop :=
  ∀ (B : Type w') [AddCommGroup B] (A : AddSubgroup B) (f : A →+ D),
    ∃ g : B →+ D, ∀ a : A, g a = f a

/-- 命题 8.11：内射阿贝尔群都是可除群。证明只用到 `B = ℤ`，所以假设只要求 `0` 层的 `B`。 -/
theorem isDivisible_of_isInjective {D : Type u} [AddCommGroup D] (h : IsInjectiveAbGroup.{0} D) :
    IsDivisible D := by
  intro d n hn
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  -- `f : nℤ → D`，`f(nk) = k d`。
  let A : AddSubgroup ℤ := AddSubgroup.zmultiples (n : ℤ)
  let f : A →+ D :=
    { toFun := fun a => ((a : ℤ) / n) • d
      map_zero' := by simp
      map_add' := fun a b => by
        have ha : (n : ℤ) ∣ a := Int.mem_zmultiples_iff.1 a.2
        simp only [AddSubgroup.coe_add, Int.add_ediv_of_dvd_left ha, add_smul] }
  -- 把 `f` 延拓成 `g : ℤ → D`，令 `e = g(1)`，则 `n e = g(n) = f(n) = d`。
  obtain ⟨g, hg⟩ := h ℤ A f
  refine ⟨g 1, ?_⟩
  have hnA : (n : ℤ) ∈ A := AddSubgroup.mem_zmultiples _
  calc n • g 1 = g (n • (1 : ℤ)) := (map_nsmul g n 1).symm
    _ = g (n : ℤ) := by rw [nsmul_eq_mul, mul_one]
    _ = f ⟨n, hnA⟩ := hg ⟨n, hnA⟩
    _ = d := by simp [f, Int.ediv_self hn']

/-- 可除群的商群是可除群（命题 8.12 的证明所用，定义 8.4 之后的说明）。 -/
theorem IsDivisible.quotient {D : Type u} [AddCommGroup D] (hD : IsDivisible D) (N : AddSubgroup D) :
    IsDivisible (D ⧸ N) := by
  intro v n hn
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective v
  obtain ⟨w, hw⟩ := hD v n hn
  exact ⟨(w : D ⧸ N), by rw [← QuotientAddGroup.mk_nsmul, hw]⟩

/-- 命题 8.12：每个阿贝尔群 `G` 都同构于某个可除群 `D` 的子群，即有从 `G` 到 `D` 的单射同态。 -/
theorem exists_divisible_embedding (G : Type u) [AddCommGroup G] :
    ∃ (D : Type u) (_ : AddCommGroup D), IsDivisible D ∧ ∃ φ : G →+ D, Function.Injective φ := by
  -- `π : ℤ^(G) → G` 把 `∑ n_g e_g` 送到 `∑ n_g g`，它是满射。
  let π : (G →₀ ℤ) →+ G := (Finsupp.linearCombination ℤ (id : G → G)).toAddMonoidHom
  have hπ : Function.Surjective π := fun g => ⟨Finsupp.single g 1, by simp [π]⟩
  -- `N` 是 `π` 的核，`ℤ^(G)/N ≅ G`。
  let N : AddSubgroup (G →₀ ℤ) := π.ker
  let iso : (G →₀ ℤ) ⧸ N ≃+ G := QuotientAddGroup.quotientKerEquivOfSurjective π hπ
  -- `ι : ℤ^(G) → ℚ^(G)` 是包含映射，`N'` 是 `N` 在 `ℚ^(G)` 中的像。
  let ι : (G →₀ ℤ) →+ (G →₀ ℚ) := Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)
  have hι : Function.Injective ι := Finsupp.mapRange_injective _ (map_zero _) Int.cast_injective
  let N' : AddSubgroup (G →₀ ℚ) := N.map ι
  -- `ℚ^(G)` 是可除群，所以 `ℚ^(G)/N'` 是可除群。
  have hQ : IsDivisible (G →₀ ℚ) := fun v n hn => ⟨(n : ℚ)⁻¹ • v, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]⟩
  refine ⟨(G →₀ ℚ) ⧸ N', inferInstance, hQ.quotient N', ?_⟩
  -- `v + N ↦ v + N'` 是从 `ℤ^(G)/N` 到 `ℚ^(G)/N'` 的单射同态。
  let j : (G →₀ ℤ) ⧸ N →+ (G →₀ ℚ) ⧸ N' := QuotientAddGroup.map N N' ι (AddSubgroup.le_comap_map ι N)
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff] at hx
    obtain ⟨w, hw, hwv⟩ := AddSubgroup.mem_map.1 hx
    rw [QuotientAddGroup.eq_zero_iff, ← hι hwv]
    exact hw
  exact ⟨j.comp iso.symm.toAddMonoidHom, hj.comp iso.symm.injective⟩

/-- 引理 8.13：`D` 是可除群，`A` 是 `B` 的子群，`f : A → D` 是同态，`b ∈ B`。则 `f` 能延拓成
从 `A + ℤb`（Lean 中是 `A ⊔ AddSubgroup.zmultiples b`）到 `D` 的同态。 -/
theorem extend_one_step {D : Type u} {B : Type v} [AddCommGroup D] [AddCommGroup B]
    (hD : IsDivisible D) (A : AddSubgroup B) (f : A →+ D) (b : B) :
    ∃ g : ↥(A ⊔ AddSubgroup.zmultiples b) →+ D,
      ∀ a : A, g (AddSubgroup.inclusion le_sup_left a) = f a := by
  classical
  -- 取 `e`：若有正整数 `n` 使 `n b ∈ A`，取最小的 `n`，`e` 满足 `n e = f(n b)`；否则 `e = 0`。
  obtain ⟨e, he⟩ : ∃ e : D, ∀ (a : A) (k : ℤ), (a : B) + k • b = 0 → f a + k • e = 0 := by
    by_cases hex : ∃ n : ℕ, 0 < n ∧ n • b ∈ A
    · let n := Nat.find hex
      have hn : 0 < n ∧ n • b ∈ A := Nat.find_spec hex
      have hmin : ∀ m : ℕ, m < n → ¬ (0 < m ∧ m • b ∈ A) := fun m hm => Nat.find_min hex hm
      obtain ⟨e, he⟩ := hD (f ⟨n • b, hn.2⟩) n hn.1
      refine ⟨e, fun a k hak => ?_⟩
      -- `k b = -a ∈ A`，由 `n` 的最小性，`k = q n`。
      have hkA : k • b ∈ A := by
        rw [eq_neg_of_add_eq_zero_right hak]
        exact A.neg_mem a.2
      have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.1.ne'
      have hr0 : k % n = 0 := by
        by_contra hr
        have hrpos : 0 < k % n := lt_of_le_of_ne (Int.emod_nonneg k hnz) (Ne.symm hr)
        have hrlt : k % n < n := Int.emod_lt_of_pos k (by exact_mod_cast hn.1)
        apply hmin (k % n).toNat (by omega)
        refine ⟨by omega, ?_⟩
        have hk : k % n = k - (k / n) * n := by rw [Int.emod_def]; ring
        have : ((k % n).toNat : ℤ) • b = k • b - (k / n) • ((n : ℤ) • b) := by
          rw [Int.toNat_of_nonneg hrpos.le, hk, sub_smul, mul_smul]
        rw [← natCast_zsmul, this]
        exact A.sub_mem hkA (A.zsmul_mem (by rw [natCast_zsmul]; exact hn.2) _)
      obtain ⟨q, hq⟩ : (n : ℤ) ∣ k := Int.dvd_of_emod_eq_zero hr0
      -- `f(a) = f(-k b) = -q f(n b) = -q n e = -k e`。
      have ha : a = -(q • (⟨n • b, hn.2⟩ : A)) := by
        apply Subtype.ext
        simp only [AddSubgroup.coe_neg, AddSubgroup.coe_zsmul]
        rw [eq_neg_of_add_eq_zero_left hak, hq, mul_comm, mul_smul, natCast_zsmul]
      rw [ha, map_neg, map_zsmul, ← he, hq, ← natCast_zsmul, smul_smul, mul_comm q]
      exact neg_add_cancel _
    · refine ⟨0, fun a k hak => ?_⟩
      -- 没有正整数 `n` 使 `n b ∈ A`：由 `k b = -a ∈ A` 得 `k = 0`，于是 `a = 0`。
      have hkA : k • b ∈ A := by
        rw [eq_neg_of_add_eq_zero_right hak]
        exact A.neg_mem a.2
      have hk : k = 0 := by
        by_contra hk
        apply hex
        refine ⟨k.natAbs, Int.natAbs_pos.2 hk, ?_⟩
        rcases Int.natAbs_eq k with h | h
        · rw [← natCast_zsmul, ← h]
          exact hkA
        · rw [← natCast_zsmul, show ((k.natAbs : ℕ) : ℤ) = -k by omega, neg_smul]
          exact A.neg_mem hkA
      subst hk
      have : (a : B) = 0 := by simpa using hak
      have ha : a = 0 := Subtype.ext this
      simp [ha]
  -- `ψ(a, k) = a + k b`，`φ(a, k) = f(a) + k e`。`φ` 在 `ψ` 的核上为零，所以 `g(a + k b) = f(a) + k e`
  -- 与写法无关，是从 `A + ℤb` 到 `D` 的同态。
  let ψ : A × ℤ →+ B := (A.subtype.comp (AddMonoidHom.fst A ℤ)) +
    ((zmultiplesHom B b).comp (AddMonoidHom.snd A ℤ))
  let φ : A × ℤ →+ D := (f.comp (AddMonoidHom.fst A ℤ)) +
    ((zmultiplesHom D e).comp (AddMonoidHom.snd A ℤ))
  have hψ : ∀ p : A × ℤ, ψ p = (p.1 : B) + p.2 • b := fun p => rfl
  have hφ : ∀ p : A × ℤ, φ p = f p.1 + p.2 • e := fun p => rfl
  have hker : ψ.ker ≤ φ.ker := fun p hp => by
    rw [AddMonoidHom.mem_ker, hφ]
    exact he p.1 p.2 (by rw [← hψ]; exact hp)
  have hrange : ψ.range = A ⊔ AddSubgroup.zmultiples b := by
    ext x
    rw [AddMonoidHom.mem_range, AddSubgroup.mem_sup]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, p.1.2, p.2 • b, AddSubgroup.zsmul_mem_zmultiples b p.2, rfl⟩
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
      exact ⟨(⟨y, hy⟩, k), rfl⟩
  let g0 : (A × ℤ) ⧸ ψ.ker →+ D := QuotientAddGroup.lift ψ.ker φ hker
  let e1 : (A × ℤ) ⧸ ψ.ker ≃+ ψ.range := QuotientAddGroup.quotientKerEquivRange ψ
  let e2 : ψ.range ≃+ ↥(A ⊔ AddSubgroup.zmultiples b) := AddEquiv.addSubgroupCongr hrange
  refine ⟨g0.comp (e1.symm.toAddMonoidHom.comp e2.symm.toAddMonoidHom), fun a => ?_⟩
  -- `a = ψ(a, 0)`，所以 `g(a) = φ(a, 0) = f(a)`。
  have h1 : e2.symm (AddSubgroup.inclusion le_sup_left a) = ⟨ψ (a, 0), (a, 0), rfl⟩ := by
    apply Subtype.ext
    simp [e2, hψ]
  have h2 : e1.symm ⟨ψ (a, 0), (a, 0), rfl⟩ = ((a, 0) : A × ℤ) := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, h1, h2, g0,
    QuotientAddGroup.lift_mk, hφ, zero_smul, add_zero]

/-- 定理 8.14：每个可除阿贝尔群都是内射阿贝尔群。 -/
theorem isInjective_of_isDivisible {D : Type u} [AddCommGroup D] (hD : IsDivisible D) :
    IsInjectiveAbGroup.{w} D := by
  intro B _ A f
  -- 把定义 8.4 写成 Mathlib 的 `DivisibleBy D ℤ`。
  let _ : DivisibleBy D ℕ := divisibleByOfSMulRightSurj D ℕ fun {n} hn d =>
    hD d n (Nat.pos_of_ne_zero hn)
  let _ : DivisibleBy D ℤ := AddGroup.divisibleByIntOfDivisibleByNat D
  -- Baer 判别法：`D` 是内射的 `ℤ` 模，所以 `f` 沿包含映射 `A → B` 延拓。
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible D).extension_property_addMonoidHom A.subtype
    Subtype.val_injective f
  exact ⟨g, fun a => DFunLike.congr_fun hg a⟩

/-- 定理 8.14 反方向（Blass 1979）的陈述：若每个可除阿贝尔群都是内射的，则选择公理成立。 -/
def DivisibleInjectiveImpliesChoice : Prop :=
  (∀ (D : Type u) [AddCommGroup D], IsDivisible D → IsInjectiveAbGroup.{u} D) →
    AxiomOfChoice.{u}

end AC.Ch08
