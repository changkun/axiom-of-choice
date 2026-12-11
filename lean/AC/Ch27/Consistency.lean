import AC.Ch16.Consistency

/-!
# 相对相容性（推论 27.2）

推论 27.2 是第 16 章定理 16.7 的"特别地"一句：如果 ZF 相容，那么 ZFC 加 GCH 相容。它的陈述
`AC.Ch16.RelativeConsistencyGCH`（只有陈述），以及广义连续统假设的句子 `AC.Ch16.gch` 和它所用的公式
`AC.Ch16.equinum.dfn`、`AC.Ch16.cardLe.dfn`、`AC.Ch16.isFinite.dfn`，都在第 16 章的 `AC.Ch16.GCH` 和
`AC.Ch16.Consistency` 中。本文件导入它们，并用 `export` 让命名空间 `AC.Ch27` 中的 `gch` 指向 `AC.Ch16.gch`：
定理 27.3 的陈述（`AC.Ch27.Conservativity`）写作 `insert gch 𝗭𝗙𝗖`。

本文件建立在 Mathlib 和 Foundation 上，它们到处使用 Lean 内置的选择公理 `Classical.choice`，
所以这里 Lean 没有检查选择公理的使用。
-/

namespace AC.Ch27

export AC.Ch16 (gch)

end AC.Ch27
