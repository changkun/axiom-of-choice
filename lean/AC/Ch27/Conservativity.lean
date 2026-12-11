import AC.Ch27.Arithmetic
import AC.Ch27.Consistency

/-!
# 关于算术句子和解析层级前两层的保守性（定理 27.3 第 1、2 句，定理 27.5 第 2 句，只有陈述）

27.4 节把算术句子 `σ` 翻译成 `∃ w ∃ a ∃ p (θ_ℕ(w) ∧ θ_+(a, w) ∧ θ_×(p, a, w) ∧ σ*(w, a, p))`，`σ*` 是有界
公式。`arithSentence ψ` 是这个形式的句子，`ψ` 取任意的有界公式（Foundation 的 `ℬ[∈, ℒₛₑₜ].Closure`），
`θ_ℕ`、`θ_+`、`θ_×` 是 `AC.Ch27.Arithmetic` 中的有界公式。

`ConservativeArithmetic` 说：对每个有界公式 `ψ`，`𝗭𝗙𝗖` 加上 `gch` 证明 `arithSentence ψ` 时，`𝗭𝗙` 也证明它。
这比正文的说法更一般：正文的句子与 `ψ = σ*` 的情形只差 `θ_×` 的写法，`θ_+(a, w)` 成立时 `thetaMul` 对
`a(p(m, n), m)` 的读法就是正文的读法，所以 ZF 证明两者等价。定理 27.2 和 27.3 的证明只用到 `σ*` 是有界公式，
所以它们证明的正是这个命题。它是一个值为命题的定义，没有证明：缺的是推论 27.1，即写成 `ℒₛₑₜ` 公式的
可构造宇宙 `𝐋`，由它在 `𝗭𝗙` 的任意模型 `𝓜` 中取出 `𝐋^𝓜`，并证明 `𝐋^𝓜` 是 `𝗭𝗙𝗖` 加 `gch` 的模型、`𝓜` 中
属于它的元素的元素仍属于它。第 16 章只在 `ZFSet` 中定义 `𝐋`。
`𝗭𝗙𝗖` 证明的句子 `𝗭𝗙𝗖` 加上 `gch` 也证明，所以"特别地"一句由它得到。照字面写出定理本身，还要用把算术
句子 `σ` 译成 `σ*` 的翻译，Foundation 没有把算术语言解释在 `𝗭𝗙` 中的实例。

定理 27.5 的第 2 句（"特别地"一句）照同样的办法写成 `ConservativeSigma12`。`sigma12Sentence k m ψ` 是
`arithSentence` 用于这样的公式所得的句子：`k` 个存在量词、再 `m` 个全称量词，每个都只取遍 `w` 的子集
（`exSubsets`、`allSubsets`），后面是有界公式 `ψ`；`pi12Sentence k m ψ` 交换两组量词；
`IsSigma12OrPi12Sentence φ` 说句子 `φ` 是这两种形状之一。27.2 节把 `Σ¹₂`、
`Π¹₂` 句子译成集合论语言时，集合量词限制在 `𝒫(ℕ)` 中，算术部分照 27.4 节译成有界公式，所得的句子与这两种
句子的实例在 ZF 中等价。`ψ` 可以是任意有界公式，比正文更一般：集合变元都是 `w` 的子集时，这样的有界公式
在 ZF 中与一个以它们为参数的算术公式等价，所以定理 27.5 对它同样成立。缺的是推论 27.1 和定理 27.4 的
"等价地"一句：`𝗭𝗙` 的任意模型 `𝓜` 中的 `𝐋^𝓜`，以及这样的句子在 `𝓜` 与 `𝐋^𝓜` 中同真同假。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace AC.Ch27

/-- 定理 27.3 所用（27.4 节）：句子 `∃ w ∃ a ∃ p (θ_ℕ(w) ∧ θ_+(a, w) ∧ θ_×(p, a, w) ∧ ψ(w, a, p))`；
`ψ` 是有界公式 `σ*` 时，它就是算术句子 `σ` 在集合论中的翻译。 -/
def arithSentence (ψ : SetTheorySemisentence 3) : SetTheorySentence :=
  “∃ w a p, !thetaNat w ∧ !thetaAdd a w ∧ !thetaMul p a w ∧ !ψ w a p”

/-- 定理 27.3 第 1、2 句的陈述，对每个有界公式 `ψ`：如果 `𝗭𝗙𝗖` 加上 `gch` 证明 `arithSentence ψ`，
那么 `𝗭𝗙` 证明它。只有陈述，没有证明。 -/
def ConservativeArithmetic : Prop :=
  ∀ ψ : SetTheorySemisentence 3, ℬ[∈, ℒₛₑₜ].Closure ψ →
    insert gch 𝗭𝗙𝗖 ⊢ arithSentence ψ → 𝗭𝗙 ⊢ arithSentence ψ

/-- 定理 27.5 所用：在公式 `φ` 前面加上 `k` 个存在量词，每个量词取遍自由变元 `&0`（表示 `w`）的子集，
即 `∃ X (X ⊆ w ∧ …)`。 -/
def exSubsets : (k : ℕ) → {n : ℕ} → SetTheorySemiformula ℕ (n + k) → SetTheorySemiformula ℕ n
  | 0, _, φ => φ
  | k + 1, _, φ => exSubsets k (∃¹ ((“#0 ⊆ &0” : SetTheorySemiformula ℕ _) ⋏ φ))

/-- 定理 27.5 所用：在公式 `φ` 前面加上 `k` 个全称量词，每个量词取遍自由变元 `&0`（表示 `w`）的子集，
即 `∀ Y (Y ⊆ w → …)`。 -/
def allSubsets : (k : ℕ) → {n : ℕ} → SetTheorySemiformula ℕ (n + k) → SetTheorySemiformula ℕ n
  | 0, _, φ => φ
  | k + 1, _, φ => allSubsets k (∀¹ ((“#0 ⊆ &0” : SetTheorySemiformula ℕ _) 🡒 φ))

/-- 定理 27.5 所用（27.2 节）：`Σ¹₂` 句子的翻译的形状
`∃ w a p (θ_ℕ(w) ∧ θ_+(a, w) ∧ θ_×(p, a, w) ∧ ∃ X₁ ⊆ w ⋯ ∃ X_k ⊆ w ∀ Y₁ ⊆ w ⋯ ∀ Y_m ⊆ w ψ)`，`ψ` 是有界公式。 -/
def sigma12Sentence (k m : ℕ) (ψ : SetTheorySemisentence (3 + k + m)) : SetTheorySentence :=
  arithSentence (Rew.rewrite (fun _ => #0) ▹ exSubsets k (allSubsets m (Rewriting.emb ψ)))

/-- 定理 27.5 所用（27.2 节）：`Π¹₂` 句子的翻译的形状，两组集合量词的次序与 `sigma12Sentence` 相反。 -/
def pi12Sentence (k m : ℕ) (ψ : SetTheorySemisentence (3 + k + m)) : SetTheorySentence :=
  arithSentence (Rew.rewrite (fun _ => #0) ▹ allSubsets k (exSubsets m (Rewriting.emb ψ)))

/-- 定理 27.5 所用（27.2 节）：句子 `φ` 是 `Σ¹₂` 句子或 `Π¹₂` 句子的翻译的形状，即有 `k`、`m` 和有界公式 `ψ`，
使 `φ` 是 `sigma12Sentence k m ψ` 或 `pi12Sentence k m ψ`。 -/
def IsSigma12OrPi12Sentence (φ : SetTheorySentence) : Prop :=
  ∃ (k m : ℕ) (ψ : SetTheorySemisentence (3 + k + m)), ℬ[∈, ℒₛₑₜ].Closure ψ ∧
    (φ = sigma12Sentence k m ψ ∨ φ = pi12Sentence k m ψ)

/-- 定理 27.5 第 2 句的陈述：如果 `𝗭𝗙𝗖` 加上 `gch` 证明一个 `IsSigma12OrPi12Sentence` 形状的句子，
那么 `𝗭𝗙` 证明它。只有陈述，没有证明。 -/
def ConservativeSigma12 : Prop :=
  ∀ φ : SetTheorySentence, IsSigma12OrPi12Sentence φ → insert gch 𝗭𝗙𝗖 ⊢ φ → 𝗭𝗙 ⊢ φ

end AC.Ch27
