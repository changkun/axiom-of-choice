# 附录九 Lean 说明

组装一件家具，说明书的每一步都写明用哪几个零件；装好以后对一遍零件清单，就知道哪些零件用上了。本书的定理也有这样的清单。各节各章的"Lean 形式化"一节把正文的定理尽量写成证明助手 Lean（第 31 章）能读的陈述，写出的证明由 Lean 逐步检查；对检查过的证明，Lean 还能列出它直接或间接用到的公理。除第 1 章那一节还讲全书共用的读法外，这样的一节只说明本单元的定理。本附录说明全书共同的部分：读这些陈述要用到的 Lean，代码怎样组织，用的是哪个版本，怎样自己编译代码、查看一个证明用到的公理，以及全书形式化的规模。

## 读陈述要用到的 Lean

第 1 章的"Lean 形式化"一节讲了读 Lean 陈述的基础。它介绍本书的两个库：`AC` 建立在 Lean 的数学库 Mathlib 上，`ACStrict` 只依赖 Lean 本身。它说明类型和命题（`x : α`、`P : Prop`）：`theorem` 陈述并证明一个命题，`def` 给一个对象或命题起名字。它还讲参数和假设的写法，类型的层 `Type u`，以及各表"公理报告"一栏的读法。读任何一节的表之前，先读那一节。下表列出全书反复出现的写法和说明它们的地方。

| 正文中的对象 | Lean 中的写法 | 说明见 |
| --- | --- | --- |
| 命题 | `P : Prop` | 第 1 章 |
| 集合 | 类型 `α : Type u` | 第 1 章 |
| 子集、集合族 | `AC` 中子集是 `Set α`，集合族是 `S : I → Set α` 或 `Set (Set α)`；`ACStrict` 中是谓词，如 `S : I → α → Prop` | 第 1 章 |
| 函数 | `AC` 中是 Lean 的函数 `f : α → β`；`ACStrict` 中是图像 `F : α → β → Prop` | 第 1 章 |
| 单射、双射 | `X ↪ Y`、`X ≃ Y`，等势是 `Nonempty (X ≃ Y)` | 第 0.5 节 |
| 有限、可数 | `Finite X`、`AC.Sec05.IsCountable X` | 第 0.5 节 |
| 选择原理 | `AC.AxiomOfChoice`、`AC.ZornLemma`、`AC.CountableChoice` 等 | 第 1、6、7 章 |
| 序数、基数 | Mathlib 的 `Ordinal`（序型）、`Cardinal.mk X` | 第 5 章 |
| ZFC 的一个模型 | Mathlib 的 `ZFSet` | 第 5 章 |
| 语言、句子、理论 | `L : Language`、`Sentence L`、`Theory L`（数理逻辑库 Foundation 的写法；有的章用 Mathlib 的 `FirstOrder.Language`，例如第 12 章） | 第 0.1 节 |
| 可证、相容 | `T ⊢ σ`、`Entailment.Consistent T` | 第 0.1 节 |
| 集合论的语言、ZF | `ℒₛₑₜ`、`𝗭𝗙` | 第 0.2 节 |
| ZFC | `𝗭𝗙𝗖` | 第 23 章 |
| ε 演算的项、公式、可证性 | `ETerm L`、`EFormula L`、`EpsProvable` | 第 45 章 |

按所谈的对象，书中的 Lean 陈述分三种，三种说的是不同的事。

第一种关于 Lean 的类型，全书大多数声明是这一种。集合写成类型，子集写成 `Set α` 或谓词，定理对每一层的每个类型成立。它是 Lean 的逻辑中的定理，而这个逻辑带有选择公理 `Classical.choice`：在 `AC` 中每个类型都有良序（第 6 章的 `AC.Ch06.wellOrdering`）。所以这样的陈述成立，本身不说明它在 ZF 中成立；证明用了哪些公理，要看下面说的公理报告。

第二种关于 `ZFSet`。Mathlib 在 Lean 中造出了 ZFC 的一个模型，它的集合组成类型 `ZFSet`，其中属于关系是良基的，选择公理成立。第 5、15、16、18、19、23 至 27、37 章的一些定理写成这一种，例如关于 von Neumann 序数、累积层级、传递模型和力迫的定理。第 34 章用 `ZFSet` 说明它的论证的假设能够满足。第 17 章照同样的办法造出带原子的宇宙 `Obj A`，那里的定理也这样读。Lean 证实的是陈述在这一个模型中成立；这还不等于 ZF 证明了它。

第三种关于形式理论中的可证性，建立在数理逻辑库 Foundation 上。`𝗭𝗙 ⊢ σ` 说 Foundation 的理论 `𝗭𝗙` 证明集合论语言的句子 `σ`。`𝗭𝗙` 与正文的 ZF 证明同样的句子（这一点由第 0.2 节的论证得到，没有 Lean 证明），它的公理中没有选择公理。所以这样的一行由陈述本身就证实了标注〔ZF〕，即使公理报告含 `Classical.choice`：这条公理用在 Lean 这一层的论证中，`𝗭𝗙` 的公理中没有它。相容写成 `Entailment.Consistent T`。Foundation 在 Lean 中造出 ZFC 的模型，由此证明了 `𝗭𝗙` 和 `𝗭𝗙𝗖` 相容（`zf_consistent`、`zfc_consistent`，第 16 章）。所以前提恰是"ZF 相容"或"ZFC 相容"时，前提在 Lean 中已经成立，以它为前提的蕴含说的只是结论（第 15、16、27 章）。前提是 ZF 加上别的句子相容时不是这样（第 46 章）。这样的蕴含也不是定义 15.2 的相对相容性：定义 15.2 要求一个对形式证明的变换，Lean 的陈述只说蕴含（第 15、16 章）。第 45 章是唯一自己写出语法和演算的单元。ε 演算有约束变元的造项规则，现有的库都没有这样的规则，所以它的项、公式、演算和语义在 `lean/AC/Ch45/` 中写出。其余单元的语言、理论和可证性都建立在库中的语法上。

## 代码的组织

表中链接到的文件可以在本书的网页上直接阅读：表中的每个链接打开那个文件。编译和检查代码则要有整个代码仓库的一份副本。这个仓库公开在 github.com/changkun/axiom-of-choice，用版本管理程序 git 取得一份副本的命令是：

```
git clone https://github.com/changkun/axiom-of-choice
```

本书的 Lean 代码是这个仓库中目录 `lean/` 里的一个 Lake 项目。Lake 是 Lean 的构建工具，随 Lean 一起安装，它按 `lean/lakefile.toml` 编译代码。这个文件声明本书的两个库 `ACStrict` 和 `AC`，以及两个依赖库 Mathlib 和 Foundation。Lean 的一个文件是一个模块，`lean/AC/Ch06/Zorn.lean` 的模块名是 `AC.Ch06.Zorn`，文件开头的 `import` 导入别的模块。

两个库的区别在于依赖什么。`ACStrict` 只依赖 Lean 核心，不导入自身以外的任何模块。它收录少数几个定理，选它们是因为证明不用选择公理。这些定理是：有限次选择（定理 1.1）；选择公理与"非空集合的乘积非空"、与"每个满射有右逆"等价（定理 1.3、定理 6.3）；Cantor 定理和 Cantor–Bernstein 定理（定理 0.5.7、定理 0.5.8）；良序定理推出选择公理、Zorn 引理推出选择公理（定理 6.1、定理 6.2 的反方向）；Diaconescu 定理（定理 30.1）。它的九个文件中，`ACStrict/Basic.lean` 定义函数的图像、选择函数和选择公理，其余每个文件一个题目，例如 `ACStrict/Zorn.lean`。声明的名字形如 `ACStrict.ac_of_zorn`，不带单元名。

`AC` 建立在 Mathlib 和 Foundation 上，收录其余的声明，每节每章一个文件或一个目录。第 0.1 节是 `AC/Sec01.lean`，第 1 章是 `AC/Ch01.lean`。有的单元是一个目录，例如第 5 章按题目分成 `AC/Ch05/Ordinals.lean`、`AC/Ch05/Cardinals.lean` 等几个文件；与目录同名的文件 `AC/Ch05.lean` 导入它们，并列出每个文件对应哪些定理。与目录同名的文件一般只导入别的文件，第 3、37 章的这个文件也写有声明。一个单元的声明以 `AC.Ch05.`、`AC.Sec01.` 这样的前缀开头，同一目录中的文件共用这个前缀。各章 Lean 题的解答的名字中带 `Exercises`，例如 `AC.Ch01.Exercises.least_is_choice`。单元是一个文件时，解答在这个文件中；单元是目录时，一般在其中的 `Exercises.lean` 中，第 37 章的在 `AC/Ch37.lean` 中。几章共用的陈述在 [AC/Defs.lean](../lean/AC/Defs.lean) 中。它们是第 1、6、7 章的选择原理，例如 `AC.AxiomOfChoice`，名字不带单元名。

两个根文件把全部文件连起来：[AC.lean](../lean/AC.lean) 先导入 `AC.Defs`，再按阅读顺序导入各节各章；[ACStrict.lean](../lean/ACStrict.lean) 导入九个文件，并列出每个文件对应的定理。每个文件开头有一段说明，每个声明前有一段文档注释，写在 `/--` 和 `-/` 之间，说明它对应正文的什么。

从正文找到代码，看表中的一行即可。"Lean 声明"一栏写出全名，开头说明它在哪个库、属于哪个单元；"文件"一栏链接到它所在的文件。文件中的声明写在 `namespace AC.Ch06` 与 `end AC.Ch06` 之间，这样的一段称为命名空间，其中的名字省去前缀：`AC.Ch06.transfinite_recursion` 在 [AC/Ch06/Lemmas.lean](../lean/AC/Ch06/Lemmas.lean) 中写作 `theorem transfinite_recursion`。一个定理已在别的单元证明时，这一行写那个单元的声明和文件，例如第 5 章的定理 5.7 就是引理 6.1，表中写的就是这个声明。一节的陈述也可以用别的单元的声明，那一节写明它出自哪个单元，例如第 21 章用第 7 章的 `AC.Ch07.RealsWellOrderable`。

## 版本

`lean/lean-toolchain` 只有一行 `leanprover/lean4:v4.35.0`，即本书用 Lean 4.35.0。`lean/lakefile.toml` 要求 Mathlib 的版本 `v4.35.0`，它与这个 Lean 版本配套；对 Foundation 则直接指定一次提交。提交是 git 记下的代码的一个版本，用一串十六进制数标识。`lean/lake-manifest.json` 记下实际取用的提交：

| 库 | `lakefile.toml` 中的要求 | `lake-manifest.json` 中的提交 |
| --- | --- | --- |
| Mathlib | `v4.35.0` | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Foundation | 同一次提交 | `fbcfee52cb4a892087fa978366282a9ebd844f29` |

这个文件还记下两者所依赖的各个库的提交，这就把版本固定下来了。Lake 的说明（github.com/leanprover/lean4 中的 src/lake/README.md）说，取用的提交记在 `lake-manifest.json` 中，以保证以后的编译用同一个版本；已经确定的依赖只由 `lake update` 更新，别的命令不更新它们。Lean 本身由安装工具 elan 管理，它按 `lean-toolchain` 选用这个版本，需要时自动下载（elan 的说明，github.com/leanprover/elan）。所以以后编译这份代码，用的仍是这些版本。不要运行 `lake update`：它用来更新已经确定的依赖，可能改变上面记下的版本。各表中的声明、所引的 Mathlib 和 Foundation 的定理和公理报告，都是对这些版本说的。

## 编译代码

在代码仓库的一份副本中，照 elan 的说明装好 elan 以后，在目录 `lean/` 中运行：

```
lake exe cache get
lake build
```

第一条命令下载预先编译好的文件，省去在本机编译 Mathlib 的时间；这些文件由 Mathlib 的自动流程编译。这份缓存只有 Mathlib 和它所依赖的库，没有依赖 Mathlib 的项目自己的编译结果（Mathlib 的说明：github.com/leanprover-community/mathlib4 的 README，leanprover-community.github.io/install/project.html，以及 Mathlib 维基的"Using mathlib4 as a dependency"一页）。第二条命令编译 `lakefile.toml` 中的默认目标，即本书的两个库。Foundation 和这两个库不在缓存中，都在本机编译。按 Lake 自带的说明（`lake help build`），编译时不更新依赖。只要 `ACStrict` 这一个库时，运行 `lake build ACStrict`。

仓库根目录下的检查脚本做同样的编译，再把代码和正文对照：

```
./scripts/check.sh lean
```

它需要 Python 3.11 或更新的版本，还需要 git：脚本用 git 列出仓库中的文件。它检查下面几件事。`lean/AC`、`lean/ACStrict` 和两个根文件中不出现 `sorry`（Lean 中代替还没写出的证明的占位符），也没有 `axiom` 声明。`ACStrict` 不导入自身以外的模块。仓库中这两个目录下的每个文件都由上一层中与它所在目录同名的文件导入，因而都参与编译。`lake build` 通过。每节每章的每个定理在表中有一行。表中的每个声明存在，有证明的是 `theorem`，"尚无 Lean 形式化证明"的是值为命题的 `def`。Lean 报告的公理与"公理报告"一栏相符：这一栏写"不依赖任何公理"或列出公理名时，两者完全相同；写"含 `Classical.choice`"时，报告中有这条公理。表中任何声明的报告含 `sorryAx` 时，检查都不通过。表中 `ACStrict` 的声明都不依赖 `Classical.choice`。本附录末尾的表与各节各章的表一致。

## 查看一个证明用到的公理

Lean 的命令 `#print axioms` 后面写一个声明的名字，列出这个声明直接或间接用到的全部公理，各表"公理报告"一栏就是它的结果。命令写在导入了声明所在模块的文件中。例如把下面的内容存成文件 `Axioms.lean`：

```lean
import ACStrict.Zorn
import AC.Ch06.Zorn

#print axioms ACStrict.ac_of_zorn
#print axioms AC.Ch06.zorn_of_wellOrdering
```

先像上一节那样编译两个库，再在 `lean/` 中运行 `lake env lean`，后面写这个文件的路径，例如文件放在仓库根目录下时是 `lake env lean ../Axioms.lean`。`lake env` 在 Lake 为这个项目设好的环境中运行后面的命令，Lean 由此找到已编译的模块；它本身不编译。Lean 输出：

```
'ACStrict.ac_of_zorn' depends on axioms: [propext, Quot.sound]
'AC.Ch06.zorn_of_wellOrdering' depends on axioms: [propext, Classical.choice, Quot.sound]
```

两个声明都在第 6 章的表中：前一个是定理 6.2 的反方向，Zorn 引理推出选择公理，在 `ACStrict` 中；后一个是定理 6.2，良序定理推出 Zorn 引理，在 `AC` 中。报告中出现的是 Lean 的三条标准公理：命题外延性 `propext`，商构造的公理 `Quot.sound`，Lean 内置的选择公理 `Classical.choice`。它们各说什么，第 1 章的"Lean 形式化"一节逐条说明，31.8 节说明它们在 Lean 中的地位。Lean 的排中律由这三条推出，用的是定理 30.1 的论证。所以前一个证明没有用 Lean 内置的选择公理，它要用的排中律是写成假设的 `em`（第 6 章）。后一个报告含 `Classical.choice`。这条公理随 Mathlib 而来，不说明定理是否需要选择公理；Lean 证实的是论证的每一步成立。Lean 的参考手册（lean-lang.org/doc/reference/latest/Axioms/）在这三条之外还列出 `sorryAx`。它随占位符 `sorry` 进入证明，可以证明任何命题，不应出现在完成的证明中。上面的检查保证本书的代码中没有 `sorry`，各表的声明也不依赖 `sorryAx`。

`ACStrict` 中每个定理之后把它的报告固定下来，例如 [ACStrict/Cantor.lean](../lean/ACStrict/Cantor.lean) 中 Cantor 定理之后是：

```lean
/-- info: 'ACStrict.cantor' does not depend on any axioms -/
#guard_msgs in #print axioms cantor
```

注释写下预期的报告，实际的报告与它不同时编译失败，所以 `lake build` 通过，这些报告就没有变。

报告说明什么、不说明什么，第 1 章的那一节有完整的讨论。要点有三条。第一，报告中没有 `Classical.choice`，证实的是证明没有用 Lean 内置的选择公理。这个要求在排中律这一点上比 ZF 更严。证明没有用这条公理，是定理在 ZF 中可证的有力证据，但还不是形式证明。第二，报告含它时，不说明定理是否需要选择公理。第三，报告不检查 Lean 的陈述是不是正文的定理。`AC` 中也有不含 `Classical.choice` 的报告，例如第 30、31 章的证明不引用 Mathlib 的定理，那里的报告与 `ACStrict` 中的一样有意义。

假设或结论是选择原理的行照第 1 章说的方式读。`AC` 中选择原理都可以证明，所以这样的一行证实的是文件中写出的论证正确，不说明假设是必需的。有的假设在 Lean 中还可以驳倒：决定性公理与选择公理矛盾，在 Lean 中不成立（第 24 章）；"$\mathbb{R}$ 不能良序化"也是这样（第 21 章）。以它们为假设的定理都能靠驳倒假设得证。第 21、24、38 章有证明的这类行像正文一样使用假设，不驳倒它。写不出像正文那样用到假设的证明时，这样的定理只记下命题，表中写"尚无 Lean 形式化证明"：不用假设的证明在 Lean 中总能写出，它说明不了什么（第 6、24 章）。

表中另有两种写法。"尚无 Lean 形式化证明"的声明是只写出陈述、不断言它成立的 `def … : Prop`（第 1 章），正文用一句话说明缺的是什么。"只有数学陈述"的行没有 Lean 声明，正文说明原因。多数这样的行，陈述要用到现有的库没有的定义，例如在 ZF 内部给公式编码、定义满足关系（第 15、16 章），或者把算术的句子译成集合论语言（第 27 章）。也有几行写成 Lean 的陈述会说明不了什么，例如前提或结论已是 Foundation 的定理（第 15、39 章）。

## 形式化的规模

下表按部分统计各节各章表中的声明。"有证明的声明"是有证明的 `theorem`，"其中不含 `Classical.choice`"是其中报告没有这条公理的声明，"只有陈述的声明"是写作"尚无 Lean 形式化证明"的 `def`。这三栏数的是声明，不是定理：一个定理可以有几个声明，表中定义和习题的行也计入；几个单元都列出的声明只计一次，算在阅读顺序中第一个列出它的单元所在的部分。最后一栏是"只有数学陈述"的行数，每行是一个定理或定理的一部分（例如一条、一句或一个方向）。

| 部分 | 有证明的声明 | 其中不含 `Classical.choice` | 只有陈述的声明 | 只有数学陈述的行 |
|---|---|---|---|---|
| 第零部分 | 87 | 9 | 0 | 0 |
| 第一部分 | 49 | 6 | 0 | 0 |
| 第二部分 | 93 | 5 | 5 | 0 |
| 第三部分 | 147 | 1 | 6 | 0 |
| 第四部分 | 139 | 1 | 37 | 21 |
| 第五部分 | 131 | 3 | 41 | 2 |
| 第六部分 | 43 | 1 | 11 | 33 |
| 第七部分 | 102 | 48 | 7 | 2 |
| 第八部分 | 53 | 1 | 4 | 9 |
| 第九部分 | 95 | 6 | 21 | 4 |
| 合计 | 939 | 81 | 132 | 71 |

第零至第三部分的定理几乎都有证明。不含 `Classical.choice` 的证明集中在第七部分：第 30、31 章的证明不引用 Mathlib，第 34 章以概括实例为假设的论证大多也不用 Lean 的公理。在本书的库中没有证明的定理集中在第四至第六部分，即可构造宇宙、力迫、大基数、决定性公理、描述集合论、绝对性和反推数学这些题目。其中有的陈述写得出来，证明却要很长的论证。例如 Borel 决定性定理（第 24 章）的证明要用 Martin 的展开和对 Borel 集复杂程度的超限归纳，本书的库中没有这两样。这样的定理只有陈述。有的陈述要用现有的库没有的定义，例如把算术的句子译成集合论语言（第 27 章），或者二阶算术中带条件的概括模式（第 28 章）。这样的定理只有数学陈述。
