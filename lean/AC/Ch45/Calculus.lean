import AC.Ch45.Syntax

/-!
# ε 演算的定理（定理 45.1 至 45.4，定理 45.6，定理 45.7）

本文件建立在 Mathlib 上。Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。

* 改名、代入与 ε 结构中的值：代入引理 `EFormula.mem_den_inst`，即正文定理 45.3 的证明中所说的
  "代入项 `t` 得到的公式在某组取值下成立，当且仅当让 `x` 取 `t` 的值时原公式成立"。
* 定理 45.1：在 ε 演算中写出正文的推导（不用 ε 外延公理）。
* 定理 45.3：对形式证明归纳，证明证明中的每个公式在变元的每一组取值下都成立。
* 定理 45.2、45.4、45.6、45.7：只有陈述，是值为命题的定义。
-/

namespace AC.Ch45

open FirstOrder FirstOrder.Language

universe u v w

variable {L : Language.{u, v}}

/-! ## 改名与代入的引理 -/

mutual
/-- 定理 45.1 的证明所用：先按 `ρ₂` 再按 `ρ₁` 改名，就是按 `ρ₁ ∘ ρ₂` 改名。 -/
theorem ETerm.rename_rename (ρ₁ ρ₂ : ℕ → ℕ) :
    ∀ t : ETerm L, (t.rename ρ₂).rename ρ₁ = t.rename (ρ₁ ∘ ρ₂)
  | .var _ => rfl
  | .func f ts => by simp only [ETerm.rename, ETerm.rename_rename]
  | .eps φ => by
    simp only [ETerm.rename, EFormula.rename_rename]
    congr 2
    funext n
    cases n <;> rfl
/-- 定理 45.1 的证明所用：先按 `ρ₂` 再按 `ρ₁` 改名，就是按 `ρ₁ ∘ ρ₂` 改名。 -/
theorem EFormula.rename_rename (ρ₁ ρ₂ : ℕ → ℕ) :
    ∀ φ : EFormula L, (φ.rename ρ₂).rename ρ₁ = φ.rename (ρ₁ ∘ ρ₂)
  | .equal t u => by simp only [EFormula.rename, ETerm.rename_rename]
  | .rel R ts => by simp only [EFormula.rename, ETerm.rename_rename]
  | .neg φ => by simp only [EFormula.rename, EFormula.rename_rename]
  | .bin c φ ψ => by simp only [EFormula.rename, EFormula.rename_rename]
  | .quant q φ => by
    simp only [EFormula.rename, EFormula.rename_rename]
    congr 2
    funext n
    cases n <;> rfl
end

mutual
/-- 定理 45.1 的证明所用：先按 `ρ` 改名再按 `σ` 代入，就是按 `σ ∘ ρ` 代入。 -/
theorem ETerm.subst_rename (ρ : ℕ → ℕ) (σ : ℕ → ETerm L) :
    ∀ t : ETerm L, (t.rename ρ).subst σ = t.subst (σ ∘ ρ)
  | .var _ => rfl
  | .func f ts => by simp only [ETerm.rename, ETerm.subst, ETerm.subst_rename]
  | .eps φ => by
    simp only [ETerm.rename, ETerm.subst, EFormula.subst_rename]
    congr 2
    funext n
    cases n <;> rfl
/-- 定理 45.1 的证明所用：先按 `ρ` 改名再按 `σ` 代入，就是按 `σ ∘ ρ` 代入。 -/
theorem EFormula.subst_rename (ρ : ℕ → ℕ) (σ : ℕ → ETerm L) :
    ∀ φ : EFormula L, (φ.rename ρ).subst σ = φ.subst (σ ∘ ρ)
  | .equal t u => by simp only [EFormula.rename, EFormula.subst, ETerm.subst_rename]
  | .rel R ts => by simp only [EFormula.rename, EFormula.subst, ETerm.subst_rename]
  | .neg φ => by simp only [EFormula.rename, EFormula.subst, EFormula.subst_rename]
  | .bin c φ ψ => by simp only [EFormula.rename, EFormula.subst, EFormula.subst_rename]
  | .quant q φ => by
    simp only [EFormula.rename, EFormula.subst, EFormula.subst_rename]
    congr 2
    funext n
    cases n <;> rfl
end

/-- 定理 45.1 的证明所用：进入约束变元时，先代入后改名与把改名作用于代入的各项一致。 -/
theorem liftSub_rename (σ : ℕ → ETerm L) (ρ : ℕ → ℕ) :
    (fun n => (liftSub σ n).rename (liftRen ρ)) = liftSub fun n => (σ n).rename ρ := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [liftSub, scons, ETerm.rename_rename]
    rfl

mutual
/-- 定理 45.1 的证明所用：先按 `σ` 代入再按 `ρ` 改名，就是代入改过名的各项。 -/
theorem ETerm.rename_subst (σ : ℕ → ETerm L) (ρ : ℕ → ℕ) :
    ∀ t : ETerm L, (t.subst σ).rename ρ = t.subst fun n => (σ n).rename ρ
  | .var _ => rfl
  | .func f ts => by simp only [ETerm.rename, ETerm.subst, ETerm.rename_subst]
  | .eps φ => by simp only [ETerm.rename, ETerm.subst, EFormula.rename_subst, liftSub_rename]
/-- 定理 45.1 的证明所用：先按 `σ` 代入再按 `ρ` 改名，就是代入改过名的各项。 -/
theorem EFormula.rename_subst (σ : ℕ → ETerm L) (ρ : ℕ → ℕ) :
    ∀ φ : EFormula L, (φ.subst σ).rename ρ = φ.subst fun n => (σ n).rename ρ
  | .equal t u => by simp only [EFormula.rename, EFormula.subst, ETerm.rename_subst]
  | .rel R ts => by simp only [EFormula.rename, EFormula.subst, ETerm.rename_subst]
  | .neg φ => by simp only [EFormula.rename, EFormula.subst, EFormula.rename_subst]
  | .bin c φ ψ => by simp only [EFormula.rename, EFormula.subst, EFormula.rename_subst]
  | .quant q φ => by
    simp only [EFormula.rename, EFormula.subst, EFormula.rename_subst, liftSub_rename]
end

/-- 定理 45.1 的证明所用：把每个变元换成它自己的代入，进入约束变元时仍是这样。 -/
theorem liftSub_var : liftSub (L := L) ETerm.var = ETerm.var := by
  funext n
  cases n <;> rfl

mutual
/-- 定理 45.1 的证明所用：把每个变元换成它自己，项不变。 -/
theorem ETerm.subst_var : ∀ t : ETerm L, t.subst .var = t
  | .var _ => rfl
  | .func f ts => by simp only [ETerm.subst, ETerm.subst_var]
  | .eps φ => by simp only [ETerm.subst, liftSub_var, EFormula.subst_var]
/-- 定理 45.1 的证明所用：把每个变元换成它自己，公式不变。 -/
theorem EFormula.subst_var : ∀ φ : EFormula L, φ.subst .var = φ
  | .equal t u => by simp only [EFormula.subst, ETerm.subst_var]
  | .rel R ts => by simp only [EFormula.subst, ETerm.subst_var]
  | .neg φ => by simp only [EFormula.subst, EFormula.subst_var]
  | .bin c φ ψ => by simp only [EFormula.subst, EFormula.subst_var]
  | .quant q φ => by simp only [EFormula.subst, liftSub_var, EFormula.subst_var]
end

/-- 定理 45.1 的证明所用：公式 `φ(x)` 放到多一个变元的位置上，再代入变元 `x` 本身，得到 `φ(x)`。 -/
theorem EFormula.inst_var_zero (φ : EFormula L) :
    (φ.rename (liftRen Nat.succ)).inst (.var 0) = φ := by
  rw [EFormula.inst, EFormula.subst_rename]
  conv_rhs => rw [← EFormula.subst_var φ]
  congr 1
  funext n
  cases n <;> rfl

/-- 定理 45.1 的证明所用：公式 `φ(x)` 放到多一个变元的位置上，再代入 `t` 的变元都加 1 所得的项，
得到 `φ(t)` 的变元都加 1 所得的公式。 -/
theorem EFormula.inst_lift (φ : EFormula L) (t : ETerm L) :
    (φ.rename (liftRen Nat.succ)).inst t.lift = (φ.inst t).lift := by
  rw [EFormula.inst, EFormula.subst_rename, EFormula.lift, EFormula.inst, EFormula.rename_subst]
  congr 1
  funext n
  cases n <;> rfl

/-- 习题 45.1 第 1 问所用：不含变元 `0` 的项 `t.lift` 中代入 `u`，得到 `t`。 -/
theorem ETerm.lift_subst_scons (t u : ETerm L) : t.lift.subst (scons u .var) = t := by
  rw [ETerm.lift, ETerm.subst_rename]
  exact ETerm.subst_var t

/-! ## 在 ε 结构中的值 -/

section Semantics

variable {M : Type w} [L.Structure M] (Φ : Set M → M)

/-- 定理 45.3 的证明所用：进入约束变元时改名：取值 `scons b v` 沿 `liftRen ρ` 拉回就是 `scons b (v ∘ ρ)`。 -/
theorem scons_comp_liftRen (b : M) (v : ℕ → M) (ρ : ℕ → ℕ) :
    scons b v ∘ liftRen ρ = scons b (v ∘ ρ) := by
  funext n
  cases n <;> rfl

mutual
/-- 定理 45.3 的证明所用：改名后的项在 `v` 下的值，等于原来的项在 `v ∘ ρ` 下的值。 -/
theorem ETerm.eval_rename (ρ : ℕ → ℕ) :
    ∀ (t : ETerm L) (v : ℕ → M), (t.rename ρ).eval Φ v = t.eval Φ (v ∘ ρ)
  | .var _, _ => rfl
  | .func f ts, v => by simp only [ETerm.rename, ETerm.eval, ETerm.eval_rename]
  | .eps φ, v => by
    simp only [ETerm.rename, ETerm.eval, EFormula.mem_den_rename, scons_comp_liftRen]
/-- 定理 45.3 的证明所用：改名后的公式被 `v` 满足，当且仅当原来的公式被 `v ∘ ρ` 满足。 -/
theorem EFormula.mem_den_rename (ρ : ℕ → ℕ) :
    ∀ (φ : EFormula L) (v : ℕ → M), v ∈ (φ.rename ρ).den Φ ↔ v ∘ ρ ∈ φ.den Φ
  | .equal t u, v => by
    simp only [EFormula.rename, EFormula.den, Set.mem_ofPred_eq, ETerm.eval_rename]
  | .rel R ts, v => by
    simp only [EFormula.rename, EFormula.den, Set.mem_ofPred_eq, ETerm.eval_rename]
  | .neg φ, v => by
    simp only [EFormula.rename, EFormula.den, Set.mem_ofPred_eq, EFormula.mem_den_rename]
  | .bin c φ ψ, v => by
    simp only [EFormula.rename, EFormula.den, Set.mem_ofPred_eq, EFormula.mem_den_rename]
  | .quant .all φ, v => by
    simp only [EFormula.rename, EFormula.den, Set.mem_ofPred_eq, EFormula.mem_den_rename,
      scons_comp_liftRen]
  | .quant .ex φ, v => by
    simp only [EFormula.rename, EFormula.den, Set.mem_ofPred_eq, EFormula.mem_den_rename,
      scons_comp_liftRen]
end

/-- 定理 45.3 的证明所用：进入约束变元时代入：各项在 `scons b v` 下的值是 `scons b` 加上原来各项在 `v` 下的值。 -/
theorem eval_liftSub (σ : ℕ → ETerm L) (b : M) (v : ℕ → M) :
    (fun n => (liftSub σ n).eval Φ (scons b v)) = scons b fun n => (σ n).eval Φ v := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [liftSub, scons, ETerm.eval_rename]
    rfl

mutual
/-- 定理 45.3 的证明所用：代入后的项在 `v` 下的值，等于原来的项在"变元 `n` 取 `σ n` 的值"下的值。 -/
theorem ETerm.eval_subst (σ : ℕ → ETerm L) :
    ∀ (t : ETerm L) (v : ℕ → M), (t.subst σ).eval Φ v = t.eval Φ fun n => (σ n).eval Φ v
  | .var _, _ => rfl
  | .func f ts, v => by simp only [ETerm.subst, ETerm.eval, ETerm.eval_subst]
  | .eps φ, v => by
    simp only [ETerm.subst, ETerm.eval, EFormula.mem_den_subst, eval_liftSub]
/-- 定理 45.3 的证明所用：代入后的公式被 `v` 满足，当且仅当原来的公式被"变元 `n` 取 `σ n` 的值"满足。 -/
theorem EFormula.mem_den_subst (σ : ℕ → ETerm L) :
    ∀ (φ : EFormula L) (v : ℕ → M), v ∈ (φ.subst σ).den Φ ↔ (fun n => (σ n).eval Φ v) ∈ φ.den Φ
  | .equal t u, v => by
    simp only [EFormula.subst, EFormula.den, Set.mem_ofPred_eq, ETerm.eval_subst]
  | .rel R ts, v => by
    simp only [EFormula.subst, EFormula.den, Set.mem_ofPred_eq, ETerm.eval_subst]
  | .neg φ, v => by
    simp only [EFormula.subst, EFormula.den, Set.mem_ofPred_eq, EFormula.mem_den_subst]
  | .bin c φ ψ, v => by
    simp only [EFormula.subst, EFormula.den, Set.mem_ofPred_eq, EFormula.mem_den_subst]
  | .quant .all φ, v => by
    simp only [EFormula.subst, EFormula.den, Set.mem_ofPred_eq, EFormula.mem_den_subst,
      eval_liftSub]
  | .quant .ex φ, v => by
    simp only [EFormula.subst, EFormula.den, Set.mem_ofPred_eq, EFormula.mem_den_subst,
      eval_liftSub]
end

/-- 定理 45.3 的证明所用的代入引理：`φ(t)` 被 `v` 满足，当且仅当让 `x` 取 `t` 的值时 `φ(x)` 被满足。 -/
theorem EFormula.mem_den_inst (φ : EFormula L) (t : ETerm L) (v : ℕ → M) :
    v ∈ (φ.inst t).den Φ ↔ scons (t.eval Φ v) v ∈ φ.den Φ := by
  rw [EFormula.inst, EFormula.mem_den_subst]
  have : (fun n => (scons t ETerm.var n).eval Φ v) = scons (t.eval Φ v) v := by
    funext n
    cases n <;> rfl
  rw [this]

/-- 定理 45.3 的证明所用：变元都加 1 的公式被 `scons b v` 满足，当且仅当原来的公式被 `v` 满足。 -/
theorem EFormula.mem_den_lift (φ : EFormula L) (b : M) (v : ℕ → M) :
    scons b v ∈ φ.lift.den Φ ↔ v ∈ φ.den Φ := by
  rw [EFormula.lift, EFormula.mem_den_rename]
  rfl

/-- 定理 45.3 的证明所用：重言式的实例被 `v` 满足，当且仅当重言式在"命题字母 `n` 取 `s n` 的真值"下为真。 -/
theorem PForm.mem_den_inst (P : PForm) (s : ℕ → EFormula L) (v : ℕ → M) :
    v ∈ (P.inst s).den Φ ↔ P.eval fun n => v ∈ (s n).den Φ := by
  induction P with
  | letter n => rfl
  | neg P ih => simp only [PForm.inst, EFormula.den, Set.mem_ofPred_eq, PForm.eval, ih]
  | bin c P Q ihP ihQ => simp only [PForm.inst, EFormula.den, Set.mem_ofPred_eq, PForm.eval, ihP, ihQ]

end Semantics

/-! ## 定理 45.3：可靠性 -/

/-- 定理 45.3 的证明：设 `Φ ∈ CF(M)`，`Γ` 中的公式都在 `(M, Φ)` 中成立。对形式证明归纳，证明中的每个公式
在变元的每一组取值下都在 `(M, Φ)` 中成立。 -/
theorem holds_of_epsProvable {M : Type w} [L.Structure M] {Φ : Set M → M} (hΦ : Φ ∈ CF M)
    {Γ : Set (EFormula L)} (hΓ : ∀ γ ∈ Γ, Holds Φ γ) {φ : EFormula L} (h : EpsProvable true Γ φ) :
    Holds Φ φ := by
  induction h with
  | hyp hφ => exact hΓ _ hφ
  | ax hax =>
    intro v
    simp only [EFormula.sat]
    rcases hax with ⟨P, s, hP, rfl⟩ | (⟨t, rfl⟩ | ⟨t, u, ψ, rfl⟩) | (⟨ψ, t, rfl⟩ | ⟨ψ, t, rfl⟩) |
      ⟨ψ, t, rfl⟩ | ⟨-, ψ, χ, rfl⟩
    · -- 重言式的实例。
      exact (PForm.mem_den_inst Φ P s v).2 (hP _)
    · -- 等词公理 `t = t`。
      exact rfl
    · -- 等词公理 `t = u → (ψ(t) ↔ ψ(u))`。
      simp only [EFormula.den, Set.mem_ofPred_eq, Conn.eval, EFormula.mem_den_inst]
      intro htu
      rw [htu]
    · -- 量词公理 `ψ(t) → ∃x ψ(x)`。
      simp only [EFormula.den, Set.mem_ofPred_eq, Conn.eval, EFormula.mem_den_inst]
      exact fun h => ⟨_, h⟩
    · -- 量词公理 `∀x ψ(x) → ψ(t)`。
      simp only [EFormula.den, Set.mem_ofPred_eq, Conn.eval, EFormula.mem_den_inst]
      exact fun h => h _
    · -- 临界公式：`ψ(t)` 成立时，`ψ` 定义的子集 `X` 含有 `t` 的值，所以 `Φ(X) ∈ X`。
      simp only [EFormula.den, Set.mem_ofPred_eq, Conn.eval, EFormula.mem_den_inst]
      intro h
      exact hΦ {b | scons b v ∈ ψ.den Φ} ⟨t.eval Φ v, h⟩
    · -- ε 外延公理：`ψ`、`χ` 定义同一个子集，两个 ε 项的值都是 `Φ` 在它上面的值。
      simp only [EFormula.den, Set.mem_ofPred_eq, Conn.eval]
      intro h
      show Φ _ = Φ _
      congr 1
      ext b
      exact h b
  | mp _ _ ih₁ ih₂ =>
    intro v
    have h₂ := ih₂ v
    simp only [EFormula.sat, EFormula.den, Set.mem_ofPred_eq, Conn.eval] at h₂
    exact h₂ (ih₁ v)
  | exRule _ _ ih =>
    intro v
    simp only [EFormula.sat, EFormula.den, Set.mem_ofPred_eq, Conn.eval]
    rintro ⟨b, hb⟩
    have h := ih (scons b v)
    simp only [EFormula.sat, EFormula.den, Set.mem_ofPred_eq, Conn.eval] at h
    exact (EFormula.mem_den_lift Φ _ b v).1 (h hb)
  | allRule _ _ ih =>
    intro v
    simp only [EFormula.sat, EFormula.den, Set.mem_ofPred_eq, Conn.eval]
    intro hv b
    have h := ih (scons b v)
    simp only [EFormula.sat, EFormula.den, Set.mem_ofPred_eq, Conn.eval] at h
    exact h ((EFormula.mem_den_lift Φ _ b v).2 hv)

/-- 定理 45.3（ε 演算的可靠性）：设 `Γ` 是 `L_ε` 的句子集合，`φ` 是 `L_ε` 的句子，`(M, Φ)` 是 ε 结构，
`Γ` 中的句子都在其中成立。如果 `Γ ⊢_ε φ`，那么 `φ` 在 `(M, Φ)` 中成立。证明不用 `Γ` 和 `φ` 是句子这两个假设。 -/
theorem soundness {Γ : Set (EFormula L)} {φ : EFormula L} (_hΓ : ∀ γ ∈ Γ, γ.IsSentence)
    (_hφ : φ.IsSentence) {M : Type w} [L.Structure M] (Φ : Set M → M) (hΦ : Φ ∈ CF M)
    (hM : ∀ γ ∈ Γ, Holds Φ γ) (h : EpsProvable true Γ φ) : Holds Φ φ :=
  holds_of_epsProvable hΦ hM h

/-! ## 定理 45.1：量词由 ε 项表示 -/

/-- 定理 45.1 的证明所用的重言式 `(P → Q) → ((Q → P) → (P ↔ Q))`。 -/
def tautIffIntro : PForm :=
  .bin .imp (.bin .imp (.letter 0) (.letter 1))
    (.bin .imp (.bin .imp (.letter 1) (.letter 0)) (.bin .iff (.letter 0) (.letter 1)))

/-- 定理 45.1 的证明所用：`tautIffIntro` 是重言式。 -/
theorem tautIffIntro_isTaut : tautIffIntro.IsTaut := fun _ h₁ h₂ => ⟨h₁, h₂⟩

/-- 定理 45.1 的证明所用的重言式 `(¬P → ¬Q) → (Q → P)`。 -/
def tautContra : PForm :=
  .bin .imp (.bin .imp (.neg (.letter 0)) (.neg (.letter 1))) (.bin .imp (.letter 1) (.letter 0))

/-- 定理 45.1 的证明所用：`tautContra` 是重言式。验证它要用排中律：`Q` 成立时，`P` 不成立会与 `¬P → ¬Q` 矛盾。 -/
theorem tautContra_isTaut : tautContra.IsTaut := fun _ h hQ =>
  Classical.byContradiction fun hP => h hP hQ

/-- 定理 45.1 的证明所用：由 `φ → ψ` 和 `ψ → φ` 经重言式和分离规则得到 `φ ↔ ψ`。 -/
theorem EpsProvable.iff_intro {ext : Bool} {Γ : Set (EFormula L)} {φ ψ : EFormula L}
    (h₁ : EpsProvable ext Γ (φ →ₑ ψ)) (h₂ : EpsProvable ext Γ (ψ →ₑ φ)) :
    EpsProvable ext Γ (φ ↔ₑ ψ) :=
  .mp h₂ (.mp h₁ (.ax (Or.inl ⟨tautIffIntro, scons φ (scons ψ fun _ => φ), tautIffIntro_isTaut, rfl⟩)))

/-- 定理 45.1 的证明所用：由 `¬φ → ¬ψ` 经重言式 `(¬P → ¬Q) → (Q → P)` 和分离规则得到 `ψ → φ`。 -/
theorem EpsProvable.contra {ext : Bool} {Γ : Set (EFormula L)} {φ ψ : EFormula L}
    (h : EpsProvable ext Γ (¬ₑ φ →ₑ ¬ₑ ψ)) : EpsProvable ext Γ (ψ →ₑ φ) :=
  .mp h (.ax (Or.inl ⟨tautContra, scons φ (scons ψ fun _ => φ), tautContra_isTaut, rfl⟩))

/-- 定理 45.1（量词由 ε 项表示）：对 `L_ε` 的每个公式 `φ(x)`，在不用 ε 外延公理的 ε 演算中可以证明
`∃x φ(x) ↔ φ(εx φ(x))` 和 `∀x φ(x) ↔ φ(εx ¬φ(x))`。`x` 是 `φ` 的变元 `0`。 -/
theorem quantifiers_by_eps (φ : EFormula L) :
    EpsProvable false ∅ ((∃ₑ φ) ↔ₑ φ.inst (εₑ φ)) ∧
      EpsProvable false ∅ ((∀ₑ φ) ↔ₑ φ.inst (εₑ ¬ₑ φ)) := by
  -- `φ'` 是 `φ(x)` 放到多一个变元的位置上：它的变元 `0` 是 `x`，其余变元都加 1。
  set φ' := φ.rename (liftRen Nat.succ) with hφ'
  constructor
  · -- 从左到右：取 `t` 为变元 `x` 的临界公式 `φ(x) → φ(e)`，再用第一条量词规则。
    have hc : EpsProvable false ∅ (φ'.inst (.var 0) →ₑ φ'.inst (εₑ φ')) :=
      .ax (Or.inr (Or.inr (Or.inr (Or.inl ⟨φ', .var 0, rfl⟩))))
    rw [hφ', EFormula.inst_var_zero, show εₑ (φ.rename (liftRen Nat.succ)) = (εₑ φ).lift from rfl,
      EFormula.inst_lift] at hc
    -- 从右到左：量词公理取 `t = e`。
    have h₂ : EpsProvable false ∅ (φ.inst (εₑ φ) →ₑ ∃ₑ φ) :=
      .ax (Or.inr (Or.inr (Or.inl (Or.inl ⟨φ, εₑ φ, rfl⟩))))
    exact EpsProvable.iff_intro (.exRule rfl hc) h₂
  · -- 从左到右：量词公理取 `t = d`，`d = εx ¬φ(x)`。
    have h₁ : EpsProvable false ∅ ((∀ₑ φ) →ₑ φ.inst (εₑ ¬ₑ φ)) :=
      .ax (Or.inr (Or.inr (Or.inl (Or.inr ⟨φ, εₑ ¬ₑ φ, rfl⟩))))
    -- 从右到左：`¬φ(x)` 的临界公式 `¬φ(x) → ¬φ(d)`，逆否得 `φ(d) → φ(x)`，再用第二条量词规则。
    have hc : EpsProvable false ∅ ((¬ₑ φ').inst (.var 0) →ₑ (¬ₑ φ').inst (εₑ ¬ₑ φ')) :=
      .ax (Or.inr (Or.inr (Or.inr (Or.inl ⟨¬ₑ φ', .var 0, rfl⟩))))
    change EpsProvable false ∅ (¬ₑ (φ'.inst (.var 0)) →ₑ ¬ₑ (φ'.inst (εₑ ¬ₑ φ'))) at hc
    rw [hφ', EFormula.inst_var_zero,
      show εₑ ¬ₑ (φ.rename (liftRen Nat.succ)) = (εₑ ¬ₑ φ).lift from rfl, EFormula.inst_lift] at hc
    exact EpsProvable.iff_intro h₁ (.allRule rfl hc.contra)

/-! ## 只有陈述的定理 -/

/-- 定理 45.2（嵌入引理）：设 `Γ` 是 `L_ε` 的句子集合。如果在 ε 演算中（`ext` 表示用或不用 ε 外延公理）
由 `Γ` 推出 `φ`，那么在不含量词的 ε 演算中（相应地用或不用 ε 外延公理）由 `{γ^ε : γ ∈ Γ}` 推出 `φ^ε`。 -/
def EmbeddingLemma : Prop :=
  ∀ (L : Language.{u, v}) (ext : Bool) (Γ : Set (EFormula L)) (φ : EFormula L),
    (∀ γ ∈ Γ, γ.IsSentence) → EpsProvable ext Γ φ → QFProvable ext (EFormula.epsTr '' Γ) φ.epsTr

/-- 定理 45.4（ε 演算的完备性，可数语言）：设 `L` 是可数语言，`Γ` 是 `L_ε` 中不含量词的句子的集合，`σ` 是
这样的一个句子。如果 `σ` 在满足 `Γ` 的每个 ε 结构中成立，那么 `σ` 在不含量词的 ε 演算（含不含量词的
ε 外延公理）中由 `Γ` 推出。ε 结构的论域取在语言所在的那一层类型中。 -/
def CompletenessCountable : Prop :=
  ∀ (L : Language.{u, v}), AC.Sec05.IsCountable L.Symbols →
    ∀ (Γ : Set (EFormula L)) (σ : EFormula L), (∀ γ ∈ Γ, γ.QF ∧ γ.IsSentence) → σ.QF →
      σ.IsSentence →
      (∀ (M : Type (max u v)) [L.Structure M] (Φ : Set M → M), Φ ∈ CF M →
        (∀ γ ∈ Γ, Holds Φ γ) → Holds Φ σ) →
      QFProvable true Γ σ

/-- 定理 45.6（第一 ε 定理）：设 `E` 是语言 `L` 中不含量词的公式。如果 `E` 在不用 ε 外延公理的 ε 演算中可证，
那么 `E` 只用重言式、等词公理和分离规则就可证，证明中的公式都是 `L` 中不含量词的公式。 -/
def FirstEpsilonTheorem : Prop :=
  ∀ (L : Language.{u, v}) (E : EFormula L), E.QF → E.EpsFree → EpsProvable false ∅ E →
    ElemProvable E

/-- 定理 45.7（第二 ε 定理）：设 `Γ` 是语言 `L` 的句子集合，`σ` 是 `L` 的句子，它们都不含 ε 项。如果
`Γ ⊢_ε σ`，那么在一阶逻辑中 `Γ ⊢ σ`。 -/
def SecondEpsilonTheorem : Prop :=
  ∀ (L : Language.{u, v}) (Γ : Set (EFormula L)) (σ : EFormula L),
    (∀ γ ∈ Γ, γ.IsSentence ∧ γ.EpsFree) → σ.IsSentence → σ.EpsFree →
      EpsProvable true Γ σ → FOProvable Γ σ

end AC.Ch45
