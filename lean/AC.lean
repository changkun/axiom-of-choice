import AC.Defs
import AC.Sec01
import AC.Sec02
import AC.Sec03
import AC.Sec04
import AC.Sec05
import AC.Sec06
import AC.Ch01
import AC.Ch02
import AC.Ch03
import AC.Ch04
import AC.Ch05
import AC.Ch06
import AC.Ch07
import AC.Ch08
import AC.Ch09
import AC.Ch10
import AC.Ch11
import AC.Ch12
import AC.Ch13
import AC.Ch14
import AC.Ch15
import AC.Ch16
import AC.Ch17
import AC.Ch18
import AC.Ch19
import AC.Ch20
import AC.Ch21
import AC.Ch22
import AC.Ch23
import AC.Ch24
import AC.Ch25
import AC.Ch26
import AC.Ch27
import AC.Ch28
import AC.Ch29
import AC.Ch30
import AC.Ch31
import AC.Ch32
import AC.Ch33
import AC.Ch34
import AC.Ch35
import AC.Ch36
import AC.Ch37
import AC.Ch38
import AC.Ch39
import AC.Ch40
import AC.Ch41
import AC.Ch42
import AC.Ch43
import AC.Ch44
import AC.Ch45
import AC.Ch46

/-!
# 库 `AC`

本库建立在 Mathlib 和 Foundation 上，收录各节各章中不在严格检查清单上的 Lean 声明，
每个单元一个文件或一个目录（`AC.Sec05` 是第 0.5 节，`AC.Ch06` 是第 6 章，目录 `AC/Ch06/`
中的文件由 `AC/Ch06.lean` 导入），几章共用的选择原理的陈述在 `AC.Defs` 中。
Mathlib 到处使用 Lean 内置的选择公理 `Classical.choice`，
所以在这个库中 Lean 没有检查选择公理的使用。声明分两种：

* 有证明的 `theorem`：引用 Mathlib 或 Foundation 中的定理，或者按书中的论证写出；
  证明用到的弱选择原理写成显式的假设。
* 只写陈述：`def 名字 : Prop := …`，只写出命题，不断言它成立；正文写"尚无 Lean 形式化证明"。
-/
