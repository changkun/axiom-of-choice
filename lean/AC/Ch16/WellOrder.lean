import AC.Ch16.Hierarchy
import Mathlib.Data.List.Shortlex

/-!
# 可构造宇宙的典范良序（引理 16.2，定理 16.4，定理 16.5 第 1 条）

与 `AC.Ch16.Definable` 一样建立在 Mathlib 的 `ZFSet` 上。

* 引理 16.2：`A` 上的一个定义写成一对 `(m, p)`：`m` 是公式 `φ(v, w₁, …, wₙ)` 连同 `n` 的编号
  （Foundation 的 `Encodable`），`p` 是长度为 `n` 的参数组，`A` 的元素组成的有限序列；`Defines A X (m, p)`
  说这一对定义 `X`。两对先比 `m`，再按例 16.5 的顺序比 `p`：先比长度，长度相同按字典序（Mathlib 的
  `List.Shortlex`），这是 `codeLt`。`defLt A r X Y` 说 `X` 的某个定义排在 `Y` 的每个定义之前，即 `X` 最前面的
  定义排在 `Y` 最前面的定义之前；`X` 最前面的定义就是正文的 `(m(X), p(X))`。这个关系由 `A`、`r` 写出，
  不取任何定义，`defLt_isWellOrder` 证明它是 `Def(A)` 上的良序。正文说这个良序由 `A` 和 `≺` 用一个公式确定，
  这里它是 Lean 中的定义，这一点没有陈述。
* 定理 16.4：沿序数递归定义 `L_α` 上的关系 `wo α`：`wo 0` 是空关系；`wo (α+1)` 先排 `L_α` 的元素，按 `wo α`，
  再排 `Def(L_α)` 中新出现的元素，按 `defLt (L α) (wo α)`；极限处取并。`ltL x y` 说有 `α` 使 `x`、`y` 在
  `wo α` 下有这个顺序。正文中定义 `<_𝐋` 的是集合论语言的公式，这里是 Lean 中的定义。
* 定理 16.5 第 1 条：在 `VEqL` 之下 `ltL` 是全体集合上的良序，每个非空集合有 `ltL` 最小元。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

open FFL FFL.FirstOrder Order

namespace AC.Ch16

universe u

/-! ### 引理 16.2 -/

/-- 引理 16.2 所用：一对 `(m, p)` 是 `A` 上的集合 `X` 的定义：`m` 是公式 `φ(v, w₁, …, wₙ)`（连同 `n`）的编号，
`p` 是参数组 `(a₁, …, aₙ)`，并且 `X = {b ∈ A : (A, ∈) ⊨ φ[b, a₁, …, aₙ]}`。 -/
def Defines (A X : ZFSet.{u}) (c : ℕ × List (A : Set ZFSet.{u})) : Prop :=
  ∃ (n : ℕ) (φ : SetTheorySemisentence (n + 1)) (a : Fin n → (A : Set ZFSet.{u})),
    Encodable.encode (⟨n, φ⟩ : Σ n : ℕ, SetTheorySemisentence (n + 1)) = c.1 ∧
      List.ofFn a = c.2 ∧ X = definedBy A φ a

/-- 引理 16.2 所用：两个定义的顺序：先比公式的编号；编号相同，再按例 16.5 比参数组，先比长度，
长度相同时比第一个不同的位置，参数之间按 `r` 比较。 -/
def codeLt (A : ZFSet.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop) :
    ℕ × List (A : Set ZFSet.{u}) → ℕ × List (A : Set ZFSet.{u}) → Prop :=
  Prod.Lex (· < ·) (List.Shortlex fun a b : (A : Set ZFSet.{u}) => r a b)

/-- 引理 16.2：`X ⊏ Y`：`Y` 有定义，并且 `X` 有一个定义排在 `Y` 的每个定义之前。对 `Def(A)` 的元素，
这就是 `X` 最前面的定义 `(m(X), p(X))` 排在 `Y` 最前面的定义之前。 -/
def defLt (A : ZFSet.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop) (X Y : ZFSet.{u}) : Prop :=
  (∃ d, Defines A Y d) ∧ ∃ c, Defines A X c ∧ ∀ d, Defines A Y d → codeLt A r c d

/-- 引理 16.2 所用：`Def(A)` 的元素恰好是有定义的集合。 -/
theorem mem_Def_iff_defines {A X : ZFSet.{u}} : X ∈ Def A ↔ ∃ c, Defines A X c := by
  rw [mem_Def_iff_definedBy]
  constructor
  · rintro ⟨n, φ, a, rfl⟩
    exact ⟨(Encodable.encode (⟨n, φ⟩ : Σ n : ℕ, SetTheorySemisentence (n + 1)), List.ofFn a),
      n, φ, a, rfl, rfl, rfl⟩
  · rintro ⟨c, n, φ, a, -, -, rfl⟩
    exact ⟨n, φ, a, rfl⟩

/-- 引理 16.2 所用：一对 `(m, p)` 至多定义一个集合：公式的编号确定公式，参数组确定参数。 -/
theorem Defines.unique {A X Y : ZFSet.{u}} {c : ℕ × List (A : Set ZFSet.{u})}
    (hX : Defines A X c) (hY : Defines A Y c) : X = Y := by
  obtain ⟨n, φ, a, h1, h2, rfl⟩ := hX
  obtain ⟨n', φ', a', h1', h2', rfl⟩ := hY
  have he := Encodable.encode_injective (h1.trans h1'.symm)
  obtain ⟨rfl, hφ⟩ := Sigma.mk.inj he
  obtain rfl := eq_of_heq hφ
  obtain rfl := List.ofFn_injective (h2.trans h2'.symm)
  rfl

/-- 引理 16.2 所用：`r` 是 `A` 上的良序时，`codeLt` 是全体定义 `(m, p)` 上的良序（Mathlib 的 `Prod.Lex`
和 `List.Shortlex.wf`）。 -/
theorem codeLt_isWellOrder {A : ZFSet.{u}} {r : ZFSet.{u} → ZFSet.{u} → Prop}
    (hr : IsWellOrder (A : Set ZFSet.{u}) fun a b => r a b) : IsWellOrder _ (codeLt A r) := by
  have : IsWellOrder (List (A : Set ZFSet.{u})) (List.Shortlex fun a b : (A : Set ZFSet.{u}) => r a b) :=
    { wf := List.Shortlex.wf hr.wf }
  unfold codeLt
  infer_instance

/-- 引理 16.2：设 `r` 是集合 `A` 上的良序。则 `defLt A r` 是 `Def(A)` 上的良序。`defLt A r` 由 `A`、`r`
按规则写出：比较的是最前面的定义，定义没有被任意选取。 -/
theorem defLt_isWellOrder (A : ZFSet.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop)
    (hr : IsWellOrder (A : Set ZFSet.{u}) fun a b => r a b) :
    IsWellOrder (Def A : Set ZFSet.{u}) fun X Y => defLt A r X Y := by
  have hc := codeLt_isWellOrder hr
  have hwf : WellFounded (codeLt A r) := hc.wf
  -- 在证明中取每个 `X ∈ Def(A)` 最前面的定义 `m X`。
  have hne : ∀ X : (Def A : Set ZFSet.{u}), {c | Defines A X c}.Nonempty := fun X =>
    mem_Def_iff_defines.1 X.2
  let m : ↥(Def A : Set ZFSet.{u}) → ℕ × List ↥(A : Set ZFSet.{u}) := fun X => hwf.min _ (hne X)
  have hm : ∀ X : (Def A : Set ZFSet.{u}), Defines A X (m X) := fun X => hwf.min_mem _ (hne X)
  have hmin : ∀ (X : (Def A : Set ZFSet.{u})) (c : ℕ × List (A : Set ZFSet.{u})),
      Defines A X c → m X = c ∨ codeLt A r (m X) c := by
    intro X c hXc
    have h : ¬ codeLt A r c (m X) := hwf.not_lt_min _ hXc
    rcases trichotomous_of (codeLt A r) (m X) c with h' | h' | h'
    · exact Or.inr h'
    · exact Or.inl h'
    · exact absurd h' h
  have hle : ∀ (X : (Def A : Set ZFSet.{u})) (c d : ℕ × List (A : Set ZFSet.{u})),
      Defines A X c → codeLt A r d (m X) → codeLt A r d c := by
    intro X c d hXc hd
    rcases hmin X c hXc with h | h
    · rwa [← h]
    · exact _root_.trans hd h
  have hiff : ∀ X Y : (Def A : Set ZFSet.{u}), defLt A r X Y ↔ codeLt A r (m X) (m Y) := by
    intro X Y
    constructor
    · rintro ⟨-, c, hXc, hc⟩
      have h1 := hc (m Y) (hm Y)
      rcases hmin X c hXc with h | h
      · rwa [h]
      · exact _root_.trans h h1
    · intro h
      exact ⟨⟨m Y, hm Y⟩, m X, hm X, fun d hYd => hle Y d (m X) hYd h⟩
  have hinj : Function.Injective m := fun X Y h =>
    Subtype.ext ((hm X).unique (h ▸ hm Y))
  have heq : (fun X Y : (Def A : Set ZFSet.{u}) => defLt A r X Y) = fun X Y => codeLt A r (m X) (m Y) :=
    funext₂ fun X Y => propext (hiff X Y)
  rw [heq]
  exact (RelEmbedding.preimage ⟨m, hinj⟩ (codeLt A r)).isWellOrder

/-! ### 定理 16.4 -/

/-- 定理 16.4 的证明所用：`L_0` 没有元素。 -/
theorem notMem_L_zero (x : ZFSet.{u}) : x ∉ L 0 := by
  rw [L_zero]
  exact ZFSet.notMem_empty x

/-- 定理 16.4 的证明所用：`x ∈ L_{β+1}` 当且仅当 `x ∈ Def(L_β)`。 -/
theorem mem_L_add_one (β : Ordinal.{u}) (x : ZFSet.{u}) : x ∈ L (β + 1) ↔ x ∈ Def (L β) := by
  rw [L_add_one]

/-- 定理 16.4 的证明：`L_α` 上的关系 `≺_α`，沿序数递归定义。`≺_0` 是空关系；`≺_{α+1}` 先排 `L_α` 的元素，
按 `≺_α`，再排 `Def(L_α)` 中新出现的元素，按引理 16.2 由 `≺_α` 得到的 `defLt`；极限处取并。 -/
noncomputable def wo (α : Ordinal.{u}) : ZFSet.{u} → ZFSet.{u} → Prop :=
  Ordinal.limitRecOn (motive := fun _ => ZFSet.{u} → ZFSet.{u} → Prop) α (fun _ _ => False)
    (fun β r x y => (x ∈ L β ∧ y ∈ L β ∧ r x y) ∨ (x ∈ L β ∧ y ∉ L β ∧ y ∈ Def (L β)) ∨
      (x ∉ L β ∧ y ∉ L β ∧ defLt (L β) r x y))
    (fun o _ f x y => ∃ β, ∃ h : β < o, f β h x y)

/-- 定理 16.4 的证明：`≺_0` 是空关系。 -/
theorem wo_zero (x y : ZFSet.{u}) : ¬ wo 0 x y := by
  rw [wo, Ordinal.limitRecOn_zero]
  exact id

/-- 定理 16.4 的证明：`≺_{α+1}` 的三种情形。 -/
theorem wo_add_one (β : Ordinal.{u}) (x y : ZFSet.{u}) :
    wo (β + 1) x y ↔ (x ∈ L β ∧ y ∈ L β ∧ wo β x y) ∨ (x ∈ L β ∧ y ∉ L β ∧ y ∈ Def (L β)) ∨
      (x ∉ L β ∧ y ∉ L β ∧ defLt (L β) (wo β) x y) := by
  rw [wo, Ordinal.limitRecOn_add_one]
  rfl

/-- 定理 16.4 的证明：极限序数 `λ` 处，`x ≺_λ y` 当且仅当有 `β < λ` 使 `x ≺_β y`。 -/
theorem wo_limit {l : Ordinal.{u}} (hl : IsSuccLimit l) (x y : ZFSet.{u}) :
    wo l x y ↔ ∃ β < l, wo β x y := by
  rw [wo, Ordinal.limitRecOn_limit _ _ _ _ hl]
  exact ⟨fun ⟨β, h, hb⟩ => ⟨β, h, hb⟩, fun ⟨β, h, hb⟩ => ⟨β, h, hb⟩⟩

/-- 定理 16.4 的证明中对 `β` 归纳的四条性质。 -/
structure WoInv (β : Ordinal.{u}) : Prop where
  /-- 定理 16.4 的证明：`≺_β` 只比较 `L_β` 的元素。 -/
  field : ∀ x y, wo β x y → x ∈ L β ∧ y ∈ L β
  /-- 定理 16.4 的证明：`≺_β` 是 `L_β` 上的良序。 -/
  wellOrder : IsWellOrder (L β : Set ZFSet.{u}) fun x y => wo β x y
  /-- 定理 16.4 的证明：`α ≤ β` 时 `≺_β` 是 `≺_α` 的延长。 -/
  ext : ∀ α ≤ β, ∀ x y, x ∈ L α → y ∈ L α → (wo α x y ↔ wo β x y)
  /-- 定理 16.4 的证明：`α ≤ β` 时 `L_α` 的元素在 `≺_β` 下排在其余元素之前。 -/
  initial : ∀ α ≤ β, ∀ x y, y ∈ L α → wo β x y → x ∈ L α

/-- 定理 16.4 的证明：四条性质对每个 `β` 成立，对 `β` 归纳。 -/
theorem woInv (β : Ordinal.{u}) : WoInv β := by
  induction β using Ordinal.limitRecOn with
  | zero =>
    refine ⟨fun x y h => absurd h (wo_zero x y), ?_, fun α hα x y hx _ => ?_,
      fun _ _ x y _ h => absurd h (wo_zero x y)⟩
    · refine { trichotomous := fun a _ _ _ => ?_, wf := ⟨fun a => ?_⟩ }
      · exact absurd (show (a : ZFSet.{u}) ∈ L 0 from a.2) (notMem_L_zero _)
      · exact absurd (show (a : ZFSet.{u}) ∈ L 0 from a.2) (notMem_L_zero _)
    · rw [nonpos_iff_eq_zero.1 hα, L_zero] at hx
      exact absurd hx (ZFSet.notMem_empty _)
  | add_one β ih =>
    have hAtr : (L β).IsTransitive := L_transitive_mono.1 β
    have hsub : L β ⊆ Def (L β) := fun x hx => mem_Def_of_mem hAtr hx
    have hL1 : L (β + 1) = Def (L β) := L_add_one β
    have field : ∀ x y, wo (β + 1) x y → x ∈ L (β + 1) ∧ y ∈ L (β + 1) := by
      intro x y h
      rw [hL1]
      rw [wo_add_one] at h
      rcases h with ⟨hx, hy, -⟩ | ⟨hx, -, hy⟩ | ⟨-, -, hd⟩
      · exact ⟨hsub hx, hsub hy⟩
      · exact ⟨hsub hx, hy⟩
      · obtain ⟨hY, c, hc, -⟩ := hd
        exact ⟨mem_Def_iff_defines.2 ⟨c, hc⟩, mem_Def_iff_defines.2 hY⟩
    refine ⟨field, ?_, ?_, ?_⟩
    · -- `≺_{β+1}` 是 `L_β` 与 `Def(L_β)` 上两个良序的有序和在一个单射下的原像。
      have := ih.wellOrder
      have := defLt_isWellOrder (L β) (wo β) ih.wellOrder
      classical
      let f : ↥(L (β + 1) : Set ZFSet.{u}) → ↥(L β : Set ZFSet.{u}) ⊕ ↥(Def (L β) : Set ZFSet.{u}) :=
        fun x => if h : (x : ZFSet.{u}) ∈ L β then Sum.inl ⟨x, h⟩ else
          Sum.inr ⟨x, (mem_L_add_one β _).1 x.2⟩
      have hf : ∀ x y : ↥(L (β + 1) : Set ZFSet.{u}), wo (β + 1) x y ↔
          Sum.Lex (fun a b : ↥(L β : Set ZFSet.{u}) => wo β a b)
            (fun X Y : ↥(Def (L β) : Set ZFSet.{u}) => defLt (L β) (wo β) X Y) (f x) (f y) := by
        intro x y
        rw [wo_add_one]
        by_cases hx : (x : ZFSet.{u}) ∈ L β <;> by_cases hy : (y : ZFSet.{u}) ∈ L β <;>
          simp [f, hx, hy]
        exact (mem_L_add_one β _).1 y.2
      have hinj : Function.Injective f := by
        intro x y hxy
        by_cases hx : (x : ZFSet.{u}) ∈ L β <;> by_cases hy : (y : ZFSet.{u}) ∈ L β <;>
          simp [f, hx, hy] at hxy <;> exact hxy
      have heq : (fun x y : ↥(L (β + 1) : Set ZFSet.{u}) => wo (β + 1) x y) =
          fun x y => Sum.Lex (fun a b : ↥(L β : Set ZFSet.{u}) => wo β a b)
            (fun X Y : ↥(Def (L β) : Set ZFSet.{u}) => defLt (L β) (wo β) X Y) (f x) (f y) :=
        funext₂ fun x y => propext (hf x y)
      rw [heq]
      exact (RelEmbedding.preimage ⟨f, hinj⟩ _).isWellOrder
    · intro α hα x y hx hy
      rcases hα.lt_or_eq with h | rfl
      · have hαβ : α ≤ β := Order.lt_add_one_iff.1 h
        have hxβ := L_transitive_mono.2 α β hαβ hx
        have hyβ := L_transitive_mono.2 α β hαβ hy
        rw [ih.ext α hαβ x y hx hy, wo_add_one]
        simp [hxβ, hyβ]
      · exact Iff.rfl
    · intro α hα x y hy h
      rcases hα.lt_or_eq with h' | rfl
      · have hαβ : α ≤ β := Order.lt_add_one_iff.1 h'
        have hyβ := L_transitive_mono.2 α β hαβ hy
        rw [wo_add_one] at h
        rcases h with ⟨-, -, h⟩ | ⟨-, hy', -⟩ | ⟨-, hy', -⟩
        · exact ih.initial α hαβ x y hy h
        · exact absurd hyβ hy'
        · exact absurd hyβ hy'
      · exact (field x y h).1
  | limit l hl ih =>
    have field : ∀ x y, wo l x y → x ∈ L l ∧ y ∈ L l := by
      intro x y h
      obtain ⟨γ, hγ, h⟩ := (wo_limit hl x y).1 h
      obtain ⟨hx, hy⟩ := (ih γ hγ).field x y h
      exact ⟨(mem_L_limit hl).2 ⟨γ, hγ, hx⟩, (mem_L_limit hl).2 ⟨γ, hγ, hy⟩⟩
    -- 两层 `γ, δ < λ` 中较大的一层。
    have up : ∀ γ < l, ∀ δ < l, ∀ x y, wo γ x y → wo (max γ δ) x y := by
      intro γ hγ δ hδ x y h
      obtain ⟨hx, hy⟩ := (ih γ hγ).field x y h
      exact ((ih (max γ δ) (max_lt hγ hδ)).ext γ (le_max_left _ _) x y hx hy).1 h
    have ext : ∀ α ≤ l, ∀ x y, x ∈ L α → y ∈ L α → (wo α x y ↔ wo l x y) := by
      intro α hα x y hx hy
      rcases hα.lt_or_eq with hα | rfl
      · rw [wo_limit hl]
        refine ⟨fun h => ⟨α, hα, h⟩, fun ⟨γ, hγ, h⟩ => ?_⟩
        have h' := up γ hγ α hα x y h
        exact ((ih (max γ α) (max_lt hγ hα)).ext α (le_max_right _ _) x y hx hy).2 h'
      · exact Iff.rfl
    refine ⟨field, ?_, ext, ?_⟩
    · refine { trichotomous := fun a b hab hba => ?_, wf := ?_ }
      · obtain ⟨γ, hγ, ha⟩ := (mem_L_limit hl).1 a.2
        obtain ⟨δ, hδ, hb⟩ := (mem_L_limit hl).1 b.2
        have hε : max γ δ < l := max_lt hγ hδ
        have ha' := L_transitive_mono.2 γ (max γ δ) (le_max_left _ _) ha
        have hb' := L_transitive_mono.2 δ (max γ δ) (le_max_right _ _) hb
        have := (ih _ hε).wellOrder
        have := trichotomous_of (fun x y : ↥(L (max γ δ) : Set ZFSet.{u}) => wo (max γ δ) x y)
          ⟨a, ha'⟩ ⟨b, hb'⟩
        rcases this with h | h | h
        · exact absurd ((wo_limit hl a b).2 ⟨_, hε, h⟩) hab
        · exact Subtype.ext (congrArg (fun z : ↥(L (max γ δ) : Set ZFSet.{u}) => (z : ZFSet.{u})) h)
        · exact absurd ((wo_limit hl b a).2 ⟨_, hε, h⟩) hba
      · rw [WellFounded.wellFounded_iff_has_min]
        intro S ⟨s, hs⟩
        obtain ⟨γ, hγ, hsγ⟩ := (mem_L_limit hl).1 s.2
        have := (ih γ hγ).wellOrder
        -- `S` 与 `L_γ` 的交中按 `≺_γ` 最小的元素 `m`。
        let T : Set ↥(L γ : Set ZFSet.{u}) := {t | ∃ h : (t : ZFSet.{u}) ∈ L l, ⟨t.1, h⟩ ∈ S}
        obtain ⟨m, ⟨hml, hmS⟩, hmin⟩ :=
          (IsWellOrder.wf (r := fun x y : ↥(L γ : Set ZFSet.{u}) => wo γ x y)).has_min T
            ⟨⟨s, hsγ⟩, s.2, hs⟩
        refine ⟨⟨m, hml⟩, hmS, fun t ht htm => ?_⟩
        obtain ⟨δ, hδ, h⟩ := (wo_limit hl t m).1 htm
        have h' := up δ hδ γ hγ t m h
        have htγ : (t : ZFSet.{u}) ∈ L γ :=
          (ih (max δ γ) (max_lt hδ hγ)).initial γ (le_max_right _ _) t m m.2 h'
        have hγ' : wo γ t m :=
          ((ih (max δ γ) (max_lt hδ hγ)).ext γ (le_max_right _ _) t m htγ m.2).2 h'
        exact hmin ⟨t, htγ⟩ ⟨t.2, ht⟩ hγ'
    · intro α hα x y hy h
      rcases hα.lt_or_eq with hα | rfl
      · obtain ⟨γ, hγ, h⟩ := (wo_limit hl x y).1 h
        have h' := up γ hγ α hα x y h
        exact (ih (max γ α) (max_lt hγ hα)).initial α (le_max_right _ _) x y hy h'
      · exact (field x y h).1

/-- 定理 16.4：可构造集之间的关系 `x <_𝐋 y`：有 `α` 使 `x ≺_α y`。由 `woInv`，对每个同时含有 `x`、`y` 的
`L_α` 都是这样。 -/
def ltL (x y : ZFSet.{u}) : Prop := ∃ α : Ordinal.{u}, wo α x y

/-- 定理 16.4 的证明：`x`、`y ∈ L_α` 时，`x <_𝐋 y` 当且仅当 `x ≺_α y`（"对某个因而对每个"）。 -/
theorem ltL_iff_wo {α : Ordinal.{u}} {x y : ZFSet.{u}} (hx : x ∈ L α) (hy : y ∈ L α) :
    ltL x y ↔ wo α x y := by
  refine ⟨fun ⟨γ, h⟩ => ?_, fun h => ⟨α, h⟩⟩
  obtain ⟨hxγ, hyγ⟩ := (woInv γ).field x y h
  have h' := ((woInv (max γ α)).ext γ (le_max_left _ _) x y hxγ hyγ).1 h
  exact ((woInv (max γ α)).ext α (le_max_right _ _) x y hx hy).2 h'

/-- 定理 16.4 的证明：`<_𝐋` 只比较可构造集。 -/
theorem ltL_constructible {x y : ZFSet.{u}} (h : ltL x y) :
    x ∈ Constructible.{u} ∧ y ∈ Constructible.{u} := by
  obtain ⟨α, h⟩ := h
  obtain ⟨hx, hy⟩ := (woInv α).field x y h
  exact ⟨⟨α, hx⟩, ⟨α, hy⟩⟩

/-- 定理 16.4 第 2 条：如果 `y ∈ L_α` 并且 `x <_𝐋 y`，那么 `x ∈ L_α`。特别地，排在 `y` 前面的可构造集组成
一个集合。 -/
theorem ltL_initial :
    (∀ (α : Ordinal.{u}) (x y : ZFSet.{u}), y ∈ L α → ltL x y → x ∈ L α) ∧
      ∀ y ∈ Constructible.{u}, ∃ s : ZFSet.{u}, ∀ x, x ∈ s ↔ ltL x y := by
  have h1 : ∀ (α : Ordinal.{u}) (x y : ZFSet.{u}), y ∈ L α → ltL x y → x ∈ L α := by
    rintro α x y hy ⟨γ, h⟩
    obtain ⟨hxγ, hyγ⟩ := (woInv γ).field x y h
    have h' := ((woInv (max γ α)).ext γ (le_max_left _ _) x y hxγ hyγ).1 h
    exact (woInv (max γ α)).initial α (le_max_right _ _) x y hy h'
  refine ⟨h1, fun y ⟨α, hy⟩ => ⟨(L α).sep fun x => ltL x y, fun x => ?_⟩⟩
  rw [ZFSet.mem_sep]
  exact ⟨fun h => h.2, fun h => ⟨h1 α x y hy h, h⟩⟩

/-- 定理 16.4 第 1 条：`<_𝐋` 是可构造宇宙 `𝐋` 上的良序：严格线序，并且 `𝐋` 的每个非空子集有极小元。 -/
theorem ltL_isWellOrder : IsWellOrder (Constructible.{u}) fun x y => ltL x y := by
  refine { trichotomous := fun a b hab hba => ?_, wf := ?_ }
  · obtain ⟨γ, ha⟩ := a.2
    obtain ⟨δ, hb⟩ := b.2
    have ha' := L_transitive_mono.2 γ (max γ δ) (le_max_left _ _) ha
    have hb' := L_transitive_mono.2 δ (max γ δ) (le_max_right _ _) hb
    have := (woInv (max γ δ)).wellOrder
    rcases trichotomous_of (fun x y : ↥(L (max γ δ) : Set ZFSet.{u}) => wo (max γ δ) x y)
      ⟨a, ha'⟩ ⟨b, hb'⟩ with h | h | h
    · exact absurd ⟨_, h⟩ hab
    · exact Subtype.ext (congrArg (fun z : ↥(L (max γ δ) : Set ZFSet.{u}) => (z : ZFSet.{u})) h)
    · exact absurd ⟨_, h⟩ hba
  · rw [WellFounded.wellFounded_iff_has_min]
    intro S ⟨s, hs⟩
    obtain ⟨γ, hsγ⟩ := s.2
    have := (woInv γ).wellOrder
    let T : Set ↥(L γ : Set ZFSet.{u}) := {t | ∃ h : (t : ZFSet.{u}) ∈ Constructible.{u}, ⟨t.1, h⟩ ∈ S}
    obtain ⟨m, ⟨hmL, hmS⟩, hmin⟩ :=
      (IsWellOrder.wf (r := fun x y : ↥(L γ : Set ZFSet.{u}) => wo γ x y)).has_min T
        ⟨⟨s, hsγ⟩, s.2, hs⟩
    refine ⟨⟨m, hmL⟩, hmS, fun t ht htm => ?_⟩
    have htγ : (t : ZFSet.{u}) ∈ L γ := ltL_initial.1 γ t m m.2 htm
    exact hmin ⟨t, htγ⟩ ⟨t.2, ht⟩ ((ltL_iff_wo htγ m.2).1 htm)

/-- 定理 16.4 第 1 条：每个由可构造集组成的非空集合有 `<_𝐋` 最小元，由公式描述的非空的类也有。
`S` 是 `ZFSet` 的任意子集，集合和类都是它的特殊情形。 -/
theorem ltL_least (S : Set ZFSet.{u}) (hS : S.Nonempty) (hSL : S ⊆ Constructible.{u}) :
    ∃ m ∈ S, ∀ x ∈ S, x ≠ m → ltL m x := by
  have := ltL_isWellOrder.{u}
  obtain ⟨s, hs⟩ := hS
  obtain ⟨⟨m, hmL⟩, hmS, hmin⟩ :=
    (IsWellOrder.wf (r := fun x y : Constructible.{u} => ltL x y)).has_min
      {t : Constructible.{u} | (t : ZFSet.{u}) ∈ S} ⟨⟨s, hSL hs⟩, hs⟩
  refine ⟨m, hmS, fun x hx hxm => ?_⟩
  rcases trichotomous_of (fun x y : Constructible.{u} => ltL x y) ⟨m, hmL⟩ ⟨x, hSL hx⟩ with
    h | h | h
  · exact h
  · exact absurd (congrArg Subtype.val h).symm hxm
  · exact absurd h (hmin ⟨x, hSL hx⟩ hx)

/-! ### 定理 16.5 第 1 条 -/

/-- 定理 16.5 第 1 条：设每个集合都可构造（`VEqL`）。则定理 16.4 的 `<_𝐋` 是全体集合上的良序，
每个非空集合 `x` 恰有一个 `<_𝐋` 最小元；"取最小元"给出选择函数。 -/
theorem ltL_wellOrder_of_VEqL (h : VEqL.{u}) :
    IsWellOrder ZFSet.{u} ltL ∧
      ∀ x : ZFSet.{u}, x ≠ ∅ → ∃! m, m ∈ x ∧ ∀ y ∈ x, y ≠ m → ltL m y := by
  have hw := ltL_isWellOrder.{u}
  have hinj : Function.Injective fun x : ZFSet.{u} => (⟨x, h x⟩ : Constructible.{u}) :=
    fun x y hxy => congrArg Subtype.val hxy
  refine ⟨(RelEmbedding.preimage ⟨_, hinj⟩ fun x y : Constructible.{u} => ltL x y).isWellOrder,
    fun x hx => ?_⟩
  obtain ⟨m, hm, hmin⟩ := ltL_least (x : Set ZFSet.{u}) (by
    by_contra hne
    exact hx (ZFSet.ext fun z => ⟨fun hz => absurd ⟨z, hz⟩ hne,
      fun hz => absurd hz (ZFSet.notMem_empty z)⟩)) fun z _ => h z
  refine ⟨m, ⟨hm, hmin⟩, fun m' ⟨hm', hmin'⟩ => ?_⟩
  by_contra hne
  have h1 := hmin m' hm' hne
  have h2 := hmin' m hm (Ne.symm hne)
  have := ltL_isWellOrder.{u}
  exact asymm_of (fun x y : Constructible.{u} => ltL x y) (a := ⟨m, h m⟩) (b := ⟨m', h m'⟩) h1 h2

end AC.Ch16
