# 第 0.1 节 一阶逻辑

排队的人默认三条规矩：没有人排在自己前面；甲在乙前面、乙在丙前面，甲就在丙前面；两个不同的人，总有一个在另一个前面。只凭这三条，能不能断定队伍里有一个排在最前面的人？平常的队伍当然有。可是设想一支向前无尽延伸的队伍，每个人前面都还有人。它同样遵守这三条规矩，却没有排在最前面的人。所以由这三条规矩既推不出"有最前面的人"，也推不出"没有最前面的人"。

集合论里有同样的情形。第 1 章的选择公理说，不论有多少个非空集合，都能同时从每个集合中各取一个元素。由集合论的其他公理（第 0.2 节）既推不出它，也推不出它的否定，前提是那些公理本身不矛盾。第四部分证明这一点。要把"推得出"和"推不出"说准确，需要回答三个问题。命题用什么符号写成？由公理推出一个命题是什么意思？遵守公理的一支"队伍"在数学上是什么？数理逻辑对这三个问题的标准处理叫**一阶逻辑**（first-order logic）。

## 语言、公式与句子

写命题用的符号分两类。一类是各个数学分支共用的逻辑符号。另一类是某个分支专用的符号，例如集合论的 $\in$，序理论的 $<$。

::: {.definition label="定义 0.1.1" title="语言"}
一个**语言**（language）$L$ 是一个由非逻辑符号组成的集合。每个非逻辑符号或者是**关系符号**（relation symbol），或者是**函数符号**（function symbol），并带有一个自然数，称为它的**元数**（arity）。元数为 $0$ 的函数符号称为**常元**（constant symbol）。自然数 $0,1,2,\dots$ 在这里照常使用，它们作为集合的构造在第 0.4 节。

所有语言共用下面的逻辑符号：变元 $v_0,v_1,v_2,\dots$（下文也写作 $x,y,z,u$ 等），联结词 $\neg$（非）、$\wedge$（且）、$\vee$（或）、$\to$（蕴含）、$\leftrightarrow$（当且仅当），量词 $\forall$（对每个）和 $\exists$（存在），等号 $=$，以及括号。
:::

这里的关系符号和函数符号只是符号，还没有任何意思。关系和函数本身的定义在第 0.3 节。

::: {.example label="例 0.1.1" title="三个语言"}
集合论的语言只有一个非逻辑符号 $\in$，它是二元关系符号。序的语言也只有一个二元关系符号 $<$。算术的语言有常元 $0$，一元函数符号 $S$（后继），二元函数符号 $+$ 和 $\cdot$。
:::

::: {.definition label="定义 0.1.2" title="项与公式"}
设 $L$ 是语言。$L$ 的**项**（term）这样得到：变元和常元是项；如果 $F$ 是 $n$ 元函数符号，$t_1,\dots,t_n$ 是项，那么 $F(t_1,\dots,t_n)$ 是项。

形如 $t_1=t_2$ 和 $R(t_1,\dots,t_n)$ 的符号串称为**原子公式**（atomic formula），其中 $t_i$ 是项，$R$ 是 $n$ 元关系符号。二元关系符号习惯写在中间，例如 $x\in y$。

$L$ 的**公式**（formula）这样得到：原子公式是公式；如果 $\varphi$ 和 $\psi$ 是公式，$x$ 是变元，那么
$$
\neg\varphi,\quad (\varphi\wedge\psi),\quad (\varphi\vee\psi),\quad (\varphi\to\psi),\quad (\varphi\leftrightarrow\psi),\quad \forall x\,\varphi,\quad \exists x\,\varphi
$$
都是公式。
:::

每个公式都是一个有限长的符号串，由原子公式经有限多步得到。集合论的语言没有函数符号和常元，项只有变元，原子公式只有 $x=y$ 和 $x\in y$ 两种。

::: {.example label="例 0.1.2" title="x 是 y 的子集"}
公式
$$
\forall z\,(z\in x\to z\in y)
$$
说 $x$ 的每个元素都是 $y$ 的元素，也就是 $x$ 是 $y$ 的子集（子集的定义和记号见第 0.2 节）。它分三步得到：原子公式 $z\in x$ 和 $z\in y$；用 $\to$ 连成 $(z\in x\to z\in y)$；前面加上 $\forall z$。
:::

书写公式时有几条约定。量词只管紧跟在它后面的那一个公式；为了易读，常给这个公式加上括号，例如把 $\exists z\,z\in y$ 写成 $\exists z\,(z\in y)$。最外层的括号省略。常用的缩写有：$x\neq y$ 代表 $\neg\,x=y$，$x\notin y$ 代表 $\neg\,x\in y$，$\forall x\in y\,\varphi$ 代表 $\forall x\,(x\in y\to\varphi)$，$\exists x\in y\,\varphi$ 代表 $\exists x\,(x\in y\wedge\varphi)$。把 $x\subseteq y$ 当作一个新符号的做法在本节最后讲。

"一阶"指量词的范围。$\forall x$ 和 $\exists x$ 中的 $x$ 取遍所讨论的对象，不取遍对象的子集，也不取遍对象的性质。在集合论里，讨论的对象是集合，一个集合的子集仍是集合，所以"对 $X$ 的每个子集"仍然可以写成一阶公式 $\forall y\,(y\subseteq X\to\cdots)$，其中 $y\subseteq X$ 是例 0.1.2 中公式的缩写。

一个公式说的事情是否成立，可能取决于其中某些变元代表什么。

::: {.definition label="定义 0.1.3" title="自由变元、约束变元与句子"}
变元 $x$ 在公式 $\varphi$ 中的一次出现，如果位于 $\varphi$ 的某个形如 $\forall x\,\psi$ 或 $\exists x\,\psi$ 的部分之内，就称为**约束出现**（bound occurrence），否则称为**自由出现**（free occurrence）。在 $\varphi$ 中有自由出现的变元称为 $\varphi$ 的**自由变元**（free variable），有约束出现的变元称为**约束变元**（bound variable）。没有自由变元的公式称为**句子**（sentence）。

记号 $\varphi(x_1,\dots,x_n)$ 表示 $\varphi$ 的自由变元都在 $x_1,\dots,x_n$ 之中。这时 $\varphi(t_1,\dots,t_n)$ 表示把每个 $x_i$ 的自由出现换成项 $t_i$ 所得的公式。如果 $t_i$ 中的某个变元会因此被某个量词约束，就先把这个量词的变元，连同它约束的出现，一起改成别的字母。
:::

![图 0.1.1 例 0.1.3 中公式的构造树。树根是最后加上的全称量词，两片叶子是原子公式。y 在两片叶子中的两次出现和 z 在叶子中的一次出现，各有一条青色曲线连到约束它们的量词。x 的出现没有量词可连，加下划线标出，它是这个公式唯一的自由变元。](../figures/svg/sec01-parse-tree.svg)

::: {.example label="例 0.1.3" title="自由出现与约束出现"}
公式
$$
\varphi(x):\quad \forall y\,(y\in x\to\exists z\,(z\in y))
$$
说 $x$ 的每个元素都有元素。图 0.1.1 画出它的构造。看原子公式中的出现：$y$ 出现两次，都在 $\forall y$ 的范围内；$z$ 出现一次，在 $\exists z$ 的范围内；它们都是约束出现。$x$ 出现一次，不在任何 $\forall x$ 或 $\exists x$ 之内，是自由出现。所以 $\varphi$ 唯一的自由变元是 $x$，$\varphi$ 是否成立取决于 $x$ 是哪个集合。

句子 $\exists x\,\forall y\,\neg\,y\in x$ 说"存在一个没有元素的集合"。它没有自由变元，不需要先问某个变元代表什么。

同一个变元可以在一个公式中既有约束出现又有自由出现。在 $\bigl(\exists y\,(y\in x)\bigr)\wedge y\in x$ 中，$\exists y$ 只管 $(y\in x)$，$y$ 在原子公式中出现两次：第一次在 $\exists y$ 的范围内，是约束出现；第二次不在任何量词的范围内，是自由出现。所以这个公式的自由变元是 $x$ 和 $y$。把约束的 $y$ 改名，写成 $\bigl(\exists z\,(z\in x)\bigr)\wedge y\in x$，意思不变，也不再容易看错。
:::

## 证明、理论与相容性

::: {.definition label="定义 0.1.4" title="理论与形式证明"}
语言 $L$ 中的一个**理论**（theory）是 $L$ 的一个句子集合，其中的句子称为这个理论的公理。

固定一组逻辑公理和推理规则，例如"由 $\varphi$ 和 $\varphi\to\psi$ 得到 $\psi$"。理论 $T$ 中的一个**形式证明**（formal proof）是一个有限的公式序列，其中每个公式或者是逻辑公理，或者是 $T$ 的公理，或者由序列中排在它前面的公式按一条推理规则得到。如果有一个形式证明的最后一个公式是 $\varphi$，就说 $T$ 证明 $\varphi$，或 $\varphi$ 在 $T$ 中**可证**（provable），记作 $T\vdash\varphi$；否则记作 $T\nvdash\varphi$。
:::

逻辑公理和推理规则有几种通行的选法。上面的定义是**公理化演算**（Hilbert-style system）的写法：逻辑公理多，推理规则少，证明是一列公式。**自然演绎**（natural deduction）和**矢列演算**（sequent calculus）几乎没有逻辑公理，规则多，证明中可以先作一个假设，推出结论后再撤去这个假设。几种选法证明出的句子相同，理由在定理 0.1.2 之后。无论哪一种，形式证明都有三个性质，后面反复用到：

1. 一个形式证明是有限长的符号串。
2. 给定一个公式序列，它是不是 $T$ 中的形式证明可以机械地逐行检查，只要能辨认哪些句子是 $T$ 的公理。
3. 一个形式证明只用到 $T$ 的有限多条公理。所以 $T\vdash\varphi$ 当且仅当 $T$ 有某个有限子集 $T_0$ 使得 $T_0\vdash\varphi$；有限集和无穷集的定义见第 0.5 节。

把句子 $\sigma$ 加到理论 $T$ 中得到的理论记作 $T+\sigma$。集合论的公理系统 ZF 是集合论语言中的一个理论，它的公理在第 0.2 节列出。其中的分离模式和替换模式对每个公式各有一条公理，所以 ZF 有无穷多条公理。$\mathrm{ZFC}$ 是 $\mathrm{ZF}+\mathrm{AC}$，AC 是第 1 章的选择公理写成的句子。

本书每个定理的标题末尾都有标注，写的是已知足以证明它的最弱的选择原理。标注共五种：〔ZF〕、〔可数选择〕、〔依赖选择〕、〔超滤子引理〕、〔选择公理〕。〔ZF〕说的是 $\mathrm{ZF}\vdash\sigma$，其中 $\sigma$ 是把定理写成集合论语言所得的句子，这时不需要任何选择原理。〔超滤子引理〕说的是 ZF 加上超滤子引理证明 $\sigma$，〔可数选择〕和〔依赖选择〕同理。这三条原理都在第 7 章陈述，"可数"的含义见第 0.5 节。〔选择公理〕说的是 $\mathrm{ZFC}\vdash\sigma$。标注本身并不说更弱的原理不够。不知道更弱的原理够不够时，标注写所引的证明用到的那一种，所在的章说明这一点。与选择公理等价的命题标注〔选择公理 · 等价〕，含义见第 1 章。

::: {.example label="例 0.1.4" title="序的三条公理"}
开头的三条排队规矩，用序的语言写出来是三个句子：
$$
\begin{aligned}
&(\mathrm{O1})\quad \forall x\,\neg\,x<x,\\
&(\mathrm{O2})\quad \forall x\,\forall y\,\forall z\,\bigl((x<y\wedge y<z)\to x<z\bigr),\\
&(\mathrm{O3})\quad \forall x\,\forall y\,(x<y\vee x=y\vee y<x).
\end{aligned}
$$
记 $T_<$ 为由它们组成的理论。满足这三条的关系，第 0.3 节称为严格线序。

$T_<$ 证明 $\forall x\,\forall y\,(x<y\to\neg\,y<x)$。论证如下：设 $x<y$ 并且 $y<x$，由 (O2) 得 $x<x$，与 (O1) 矛盾。这个论证用自然语言写成，它的每一步都可以展开成形式证明中的若干行。数学中写出的证明都是这样的论证。
:::

第 1 章所说的存在量词消去，是自然演绎的一条推理规则。设已经证明了 $\exists x\,\varphi(x)$，又在假设 $\varphi(c)$ 之下推出了 $\psi$，其中 $c$ 是一个新的名字，不出现在 $\varphi(x)$、$\psi$ 和其余假设中。那么就证明了 $\psi$，假设 $\varphi(c)$ 随之撤去。在公理化演算中它不是原有的规则，但可以由公理和规则导出。

::: {.definition label="定义 0.1.5" title="相容"}
如果没有一个句子 $\sigma$ 使得 $T\vdash\sigma$ 并且 $T\vdash\neg\sigma$，就称理论 $T$ 是**相容**（consistent）的，否则称 $T$ 不相容。
:::

由 $\sigma$ 和 $\neg\sigma$ 能推出任何句子，所以不相容的理论证明每一个句子。因此 $T$ 相容，当且仅当有某个句子不能由 $T$ 证明。例如 $T_<+\exists x\,(x<x)$ 不相容：由 (O1) 可以证明 $\neg\exists x\,(x<x)$，它是新加的句子的否定。

相容与可证之间有一个常用的换算：$T\nvdash\sigma$ 当且仅当 $T+\neg\sigma$ 相容。如果 $T\vdash\sigma$，那么 $T+\neg\sigma$ 同时证明 $\sigma$ 和 $\neg\sigma$，不相容。反过来，如果 $T+\neg\sigma$ 不相容，也就是由假设 $\neg\sigma$ 推出了矛盾，按反证法，$T\vdash\sigma$。反证法在自然演绎中是一条推理规则，在公理化演算中可以导出。

## 结构与模型

开头的一支队伍，是一群人连同"谁排在谁前面"这个关系。一般地，一个语言的结构是一个集合连同对每个非逻辑符号的解释；使一个理论的公理全部成立的结构，是这个理论的模型。

::: {.definition label="定义 0.1.6" title="结构"}
语言 $L$ 的一个**结构**（structure）$\mathcal{M}$ 由一个非空集合 $M$ 和下面这些解释组成：每个 $n$ 元关系符号 $R$ 解释为 $M$ 上的一个 $n$ 元关系 $R^{\mathcal{M}}\subseteq M^n$；每个 $n$ 元函数符号 $F$ 解释为一个函数 $F^{\mathcal{M}}\colon M^n\to M$；每个常元 $c$ 解释为一个元素 $c^{\mathcal{M}}\in M$。集合 $M$ 称为 $\mathcal{M}$ 的**论域**（domain of a structure）。等号总是解释为 $M$ 上的相等。
:::

其中 $M^n$ 是 $M$ 的元素组成的全体 $n$ 元组，关系和函数的定义见第 0.3 节。语言只有有限多个符号时，把结构写成论域和各个解释并列的形式，例如序的语言的结构 $(\{1,2,3\},<)$ 和 $(\mathbb{Z},<)$，其中 $\mathbb{Z}$ 是全体整数组成的集合，$<$ 是通常的小于关系。整数的构造在第 0.4 节，这里只用它们的大小。一个结构不必满足任何公理，$(\{1,2,3\},\le)$ 也是序的语言的结构。

![图 0.1.2 集合论语言的两个结构，画成有向图，从 p 到 q 的箭头表示在这个结构中 p 属于 q。左边的结构有三个点，点 0 没有箭头指入，它在这个结构中没有元素。右边的结构只有一个点，箭头从它指回它自己。句子"存在没有元素的元素"在左边成立，在右边不成立。](../figures/svg/sec01-membership-graphs.svg)

::: {.example label="例 0.1.5" title="集合论语言的结构"}
集合论语言的一个结构由一个非空集合 $M$ 和 $M$ 上的一个二元关系 $E$ 组成，符号 $\in$ 解释为 $E$。$E$ 不必是真正的属于关系。图 0.1.2 把这样的结构画成有向图，$(p,q)\in E$ 时从 $p$ 画一个箭头到 $q$。左边的结构 $\mathcal{M}_1$ 的论域是 $\{0,1,2\}$，$E=\{(0,1),(0,2),(1,2)\}$。右边的结构 $\mathcal{M}_2$ 的论域是 $\{a\}$，$E=\{(a,a)\}$，在其中 $a$ 属于自己。

自然数集和它的小于关系 $(\mathbb{N},<)$ 也是集合论语言的一个结构。在这个结构中，$x\in y$ 的意思是 $x<y$，于是 $n$ 的"元素"恰好是比 $n$ 小的自然数。
:::

::: {.definition label="定义 0.1.7" title="满足"}
设 $\mathcal{M}$ 是 $L$ 的结构，$\varphi(x_1,\dots,x_n)$ 是公式，$a_1,\dots,a_n\in M$。先定义项的值：$x_i$ 的值是 $a_i$，常元 $c$ 的值是 $c^{\mathcal{M}}$，$F(t_1,\dots,t_k)$ 的值是 $F^{\mathcal{M}}$ 在各个 $t_j$ 的值处的函数值。再对公式的构造递归地定义 $\mathcal{M}\models\varphi[a_1,\dots,a_n]$，读作 $\mathcal{M}$ 在 $a_1,\dots,a_n$ 处**满足**（satisfaction）$\varphi$，或 $\varphi$ 在 $\mathcal{M}$ 中对 $a_1,\dots,a_n$ 成立：

1. $t_1=t_2$ 成立，当且仅当两个项的值相等；$R(t_1,\dots,t_k)$ 成立，当且仅当各项的值组成的 $k$ 元组属于 $R^{\mathcal{M}}$。
2. $\neg\varphi$ 成立当且仅当 $\varphi$ 不成立；$\varphi\wedge\psi$ 成立当且仅当两者都成立；$\varphi\vee\psi$ 成立当且仅当至少一个成立；$\varphi\to\psi$ 成立当且仅当 $\varphi$ 不成立或 $\psi$ 成立；$\varphi\leftrightarrow\psi$ 成立当且仅当两者同时成立或同时不成立。
3. $\forall y\,\varphi$ 成立，当且仅当对每个 $b\in M$，让 $y$ 取值 $b$ 时 $\varphi$ 成立；$\exists y\,\varphi$ 成立，当且仅当有某个 $b\in M$ 使得让 $y$ 取值 $b$ 时 $\varphi$ 成立。

句子没有自由变元，不需要给变元取值。句子 $\sigma$ 在 $\mathcal{M}$ 中成立记作 $\mathcal{M}\models\sigma$。
:::

第 3 条是"一阶"的含义所在：量词只取遍论域 $M$ 的元素。

在图 0.1.2 的 $\mathcal{M}_1$ 中，句子 $\exists x\,\forall y\,\neg\,y\in x$ 成立：取 $x$ 为 $0$，三个点都没有指向 $0$ 的箭头。在 $\mathcal{M}_2$ 中它不成立，唯一的点 $a$ 有一个指向自己的箭头。在 $(\mathbb{N},<)$ 中它成立，取 $x$ 为 $0$。例 0.1.3 的公式 $\varphi(x)$ 在 $\mathcal{M}_1$ 中对 $0$ 成立：$0$ 没有元素，没有什么要检查，条件空洞地满足。它对 $1$ 和 $2$ 不成立，因为它们都有元素 $0$，而 $0$ 没有元素。

::: {.definition label="定义 0.1.8" title="模型与逻辑推论"}
如果理论 $T$ 的每条公理都在结构 $\mathcal{M}$ 中成立，就称 $\mathcal{M}$ 是 $T$ 的**模型**（model）。如果句子 $\sigma$ 在 $T$ 的每个模型中都成立，就称 $\sigma$ 是 $T$ 的**逻辑推论**（logical consequence），记作 $T\models\sigma$。
:::

同一个符号 $\models$ 有两种用法。左边是结构时，它说一个句子在这个结构中成立；左边是理论时，它说一个句子在这个理论的每个模型中成立。

图 0.1.3 画出序的三条公理的两个模型：三个数 $1$、$2$、$3$，和全体整数。

![图 0.1.3 序的三条公理的两个模型。左边是三个点 1、2、3，从左到右由小到大排成一列，青色的点 1 前面没有点。右边是全体整数，向两端无尽延伸，每个点前面都还有点。两个结构都满足三条公理。句子"有一个元素，没有元素比它小"在左边成立，在右边不成立。](../figures/svg/sec01-two-models.svg)

::: {.example label="例 0.1.6" title="序的公理的模型"}
$(\{1,2,3\},<)$ 和 $(\mathbb{Z},<)$ 都是例 0.1.4 中 $T_<$ 的模型。$(\{1,2,3\},\le)$ 不是，因为 $1\le 1$，(O1) 不成立。

句子 $\sigma_{\min}:\ \exists x\,\forall y\,\neg\,y<x$ 说"有一个元素，没有元素比它小"。它在 $(\{1,2,3\},<)$ 中成立，取 $x$ 为 $1$。它在 $(\mathbb{Z},<)$ 中不成立，因为对每个整数 $x$ 都有 $x-1<x$。这两个模型就是开头的两支队伍，画在图 0.1.3 中。
:::

ZF 的模型是一个非空集合 $M$ 连同 $M$ 上的一个二元关系 $E$，使得 ZF 的每条公理都在 $(M,E)$ 中成立。第四部分的论证要用到这样的模型，以及只满足其中有限多条公理的结构（第 15 章）。

## 完备性定理与紧致性定理

$T\vdash\sigma$ 说的是存在一个有限的符号串，即 $\sigma$ 的一个形式证明。$T\models\sigma$ 说的是 $\sigma$ 在 $T$ 的每个模型中成立，而模型可以有无穷多个，一个模型的论域也可以有无穷多个元素。两者的定义完全不同。下面的定理说，对一阶逻辑它们是同一回事。

下面几个定理的标题带有〔ZF〕和〔超滤子引理〕。这些定理谈的是公式、形式证明和结构，它们同样可以写成集合论语言的句子。语言、理论和结构本来就是集合。公式和形式证明是有限的符号串：把每个符号用一个集合代表，符号串就是由这些集合排成的有限序列，也是集合。所以可以问 ZF 能不能证明这些定理。

先看一个方向：能证明的句子，在每个模型中都成立。

::: {.theorem label="定理 0.1.1" title="可靠性定理〔ZF〕"}
设 $T$ 是理论，$\sigma$ 是句子。如果 $T\vdash\sigma$，那么 $T\models\sigma$。特别地，有模型的理论是相容的。
:::

这个定理称为**可靠性定理**（soundness theorem）。

**证明思路**。沿着形式证明逐行归纳。形式证明中的公式可以有自由变元，说这样的公式成立，是指它对变元的每一组取值都成立。每条逻辑公理在每个结构中成立，$T$ 的每条公理在 $T$ 的每个模型中成立，每条推理规则把"在 $T$ 的每个模型中成立"从前提传给结论。第二句话由第一句得到：如果 $\mathcal{M}$ 是 $T$ 的模型，$T$ 又同时证明 $\sigma$ 和 $\neg\sigma$，那么 $\sigma$ 和 $\neg\sigma$ 都在 $\mathcal{M}$ 中成立，这不可能。证明中没有任何选取。

反方向说，在 $T$ 的每个模型中都成立的句子，$T$ 都能证明。证明它要不要用选择原理，与语言的大小有关。非逻辑符号只有有限个或可数无穷个的语言称为**可数语言**（countable language），可数的定义见第 0.5 节。集合论的语言和例 0.1.1 中的语言都是可数的。

::: {.theorem label="定理 0.1.2" title="完备性定理，可数语言〔ZF〕"}
设 $L$ 是可数语言。$L$ 中每个相容的理论都有模型。等价的说法是：对 $L$ 中的每个理论 $T$ 和每个句子 $\sigma$，如果 $T\models\sigma$，那么 $T\vdash\sigma$。
:::

::: {.theorem label="定理 0.1.3" title="完备性定理，任意语言〔超滤子引理〕"}
设 $L$ 是任意语言。$L$ 中每个相容的理论都有模型。等价的说法是：对 $L$ 中的每个理论 $T$ 和每个句子 $\sigma$，如果 $T\models\sigma$，那么 $T\vdash\sigma$。
:::

这两个定理称为**完备性定理**（completeness theorem）。两种说法等价，因为 $T\models\sigma$ 说的是 $T+\neg\sigma$ 没有模型，而按前面的换算，$T\vdash\sigma$ 说的是 $T+\neg\sigma$ 不相容。所以把第一种说法用于 $T+\neg\sigma$，就得到第二种。反过来，如果 $T$ 没有模型，那么每个句子都是 $T$ 的逻辑推论，由第二种说法，$T$ 证明每个句子，所以 $T$ 不相容。

**证明思路**。分三步。第一步，给语言添加新常元：对每个形如 $\exists x\,\varphi(x)$ 的句子添加一个专属于它的新常元 $c$，作为存在的见证，并加入公理 $\exists x\,\varphi(x)\to\varphi(c)$。新语言中又有新的存在句，于是重复这样做，共做可数无穷多轮。每个新常元由它所见证的句子确定，这一步没有任意的选取，并且保持相容。第二步，把所得的理论扩张为一个相容的**完全理论**（complete theory），即对每个句子，它或它的否定属于这个理论。第三步，造出模型：论域的元素是不含变元的项，理论证明相等的两个项看作同一个元素，一个原子句子成立当且仅当它属于这个理论。再对公式的构造归纳，证明一个句子在这个结构中成立当且仅当它属于这个理论。

语言可数时，全部句子可以排成一列 $\sigma_0,\sigma_1,\sigma_2,\dots$，第二步按这个顺序逐个决定：加入 $\sigma_n$ 后仍然相容，就加入 $\sigma_n$，否则加入 $\neg\sigma_n$。每一步都由规则确定，所以定理 0.1.2 在 ZF 中可证。语言不可数时，句子排不成这样一列，第二步一般要用到超滤子引理。在 ZF 中，定理 0.1.3 与超滤子引理等价，超滤子引理在第 7 章讲。

由定理 0.1.1 和定理 0.1.2，对可数语言中的理论，$T\vdash\sigma$ 与 $T\models\sigma$ 是同一回事，"$T$ 相容"与"$T$ 有模型"也是同一回事。通行的几种形式系统都满足这两个定理，所以对可数语言，它们证明出的句子相同，都恰好是 $T$ 的逻辑推论。语言不可数时结论不变，因为一个形式证明只含有限多个符号，可以放到这些符号组成的有限语言中比较。

形式证明只用到有限多条公理。由这一点和完备性定理得到，一个理论有没有模型，只取决于它的有限子集。下面两个定理说的就是这个结论。

::: {.theorem label="定理 0.1.4" title="紧致性定理，可数语言〔ZF〕"}
设 $L$ 是可数语言，$T$ 是 $L$ 中的理论。如果 $T$ 的每个有限子集都有模型，那么 $T$ 有模型。
:::

::: {.theorem label="定理 0.1.5" title="紧致性定理，任意语言〔超滤子引理〕"}
设 $L$ 是任意语言，$T$ 是 $L$ 中的理论。如果 $T$ 的每个有限子集都有模型，那么 $T$ 有模型。
:::

这两个定理称为**紧致性定理**（compactness theorem）。

**证明思路**。它们由完备性定理得到：如果 $T$ 没有模型，由完备性定理 $T$ 不相容；推出矛盾的形式证明只用到有限多条公理，它们组成一个不相容的有限子集，由可靠性定理这个子集没有模型。在 ZF 中，定理 0.1.5 也与超滤子引理（第 7 章）等价。

::: {.example label="例 0.1.7" title="有限不能用句子表达"}
取没有非逻辑符号的语言，只有等号可用。对 $n\ge 2$，句子
$$
\sigma_n:\quad \exists x_1\cdots\exists x_n\bigwedge_{1\le i<j\le n}x_i\neq x_j
$$
说论域至少有 $n$ 个元素，其中 $\bigwedge$ 表示把所列的有限多个公式用 $\wedge$ 连起来。理论 $\{\sigma_2,\sigma_3,\dots\}$ 的模型恰好是论域有无穷多个元素的结构。

但是没有一个句子集合 $\Lambda$ 恰好在论域有限的那些结构中成立。假设有这样的 $\Lambda$。理论 $\Lambda\cup\{\sigma_2,\sigma_3,\dots\}$ 的每个有限子集只含有限多个 $\sigma_n$，设其中最大的下标是 $N$（不含 $\sigma_n$ 时取 $N=2$）。论域恰有 $N$ 个元素的结构满足 $\Lambda$，也满足这些 $\sigma_n$，是这个子集的模型。由定理 0.1.4，整个理论有模型。这个模型的论域有无穷多个元素，却满足 $\Lambda$，矛盾。语言是可数的，所以这个论证在 ZF 中进行。
:::

完备性定理是 Gödel 在 1929 年的博士论文中证明的。他 1930 年发表的论文给出同一个定理，并且写出了可数情形的紧致性定理。Mal'cev 在 1936 年把紧致性定理推广到符号任意多的情形。上面的证明思路来自 Henkin 1949 年的论文，它用语言自己的符号造出模型。

## 独立性

::: {.definition label="定义 0.1.9" title="独立"}
设 $T$ 是理论，$\sigma$ 是句子。如果 $T\nvdash\sigma$ 并且 $T\nvdash\neg\sigma$，就称 $\sigma$ **独立于**（independent of）$T$。
:::

按前面的换算，第一个条件 $T\nvdash\sigma$ 说的是 $T+\neg\sigma$ 相容，第二个条件 $T\nvdash\neg\sigma$ 说的是 $T+\neg\neg\sigma$ 相容。$\neg\neg\sigma$ 与 $\sigma$ 可证等价，所以第二个条件就是 $T+\sigma$ 相容。于是 $\sigma$ 独立于 $T$，当且仅当 $T+\neg\sigma$ 和 $T+\sigma$ 都相容。不相容的理论证明每一个句子，所以如果有某个句子独立于 $T$，$T$ 本身一定相容。

要说明一个句子独立于一个理论，最直接的办法是给出这个理论的两个模型：句子在一个中成立，在另一个中不成立。

::: {.theorem label="定理 0.1.6" title="用两个模型证明独立〔ZF〕"}
设 $T$ 是理论，$\sigma$ 是句子。

1. 如果 $T$ 有一个模型使 $\sigma$ 成立，又有一个模型使 $\neg\sigma$ 成立，那么 $\sigma$ 独立于 $T$。
2. 如果 $T$ 的语言可数，并且 $\sigma$ 独立于 $T$，那么这样的两个模型存在。
:::

::: {.proof}
(1) 设 $\mathcal{M}\models\sigma$，$\mathcal{N}\models\neg\sigma$，两者都是 $T$ 的模型。如果 $T\vdash\sigma$，由定理 0.1.1，$\sigma$ 在 $\mathcal{N}$ 中成立，与 $\neg\sigma$ 在 $\mathcal{N}$ 中成立矛盾。所以 $T\nvdash\sigma$。同样，如果 $T\vdash\neg\sigma$，那么 $\neg\sigma$ 在 $\mathcal{M}$ 中成立，矛盾。所以 $T\nvdash\neg\sigma$。

(2) 由定义 0.1.9 之后的说明，$T+\neg\sigma$ 和 $T+\sigma$ 都相容。由定理 0.1.2，两者各有一个模型，它们都是 $T$ 的模型，第一个使 $\neg\sigma$ 成立，第二个使 $\sigma$ 成立。
:::

::: {.example label="例 0.1.8" title="最前面的人"}
例 0.1.6 给出了 $T_<$ 的两个模型：$\sigma_{\min}$ 在 $(\{1,2,3\},<)$ 中成立，$\neg\sigma_{\min}$ 在 $(\mathbb{Z},<)$ 中成立，见图 0.1.3。由定理 0.1.6，$\sigma_{\min}$ 独立于 $T_<$。这就是开头那个问题的答案：三条排队规矩回答不了有没有排在最前面的人。
:::

按定义 0.1.9，"选择公理独立于 ZF"说的是 $\mathrm{ZF}+\mathrm{AC}$ 和 $\mathrm{ZF}+\neg\mathrm{AC}$ 都相容，由此推出 ZF 本身相容。第四部分证明的是带前提的结论：如果 ZF 相容，那么选择公理独立于 ZF。在 ZF 中证明时，这个前提去不掉，原因是 Gödel 第二不完全性定理。设集合论语言中的理论 $T$ 包含 ZF 的全部公理，并且哪些句子是 $T$ 的公理可以机械地辨认。定理说，如果 $T$ 相容，那么 $T$ 不能证明"$T$ 相容"这句话在集合论语言中的通常写法。ZF 和 ZFC，以及它们再加上有限多条句子所得的理论，都满足这两个条件。取 $T$ 为 ZF：ZF 如果相容，就不能证明"ZF 相容"，因而也不能不带前提地证明选择公理独立于 ZF。本书不证明这个定理，出处见文献注记。

集合论的语言是可数的，由定理 0.1.1 和定理 0.1.2，"相容"可以换成"有模型"，所以第四部分的结论也可以说成：ZF 有模型时，$\mathrm{ZF}+\mathrm{AC}$ 和 $\mathrm{ZF}+\neg\mathrm{AC}$ 都有模型。证明却不是从 ZF 的一个现成的模型直接造出这两个模型。它把由新理论推出矛盾的形式证明，按确定的办法变成由 ZF 推出矛盾的形式证明。其中第 16 章用的是由一个公式给出的类（第 0.2 节），第 18 章用的是只满足有限多条公理的模型。这样的相对相容性证明到底证明了什么，第 15 章细讲。

## 定义性扩张

集合论的语言只有一个符号 $\in$，可是书中随时写 $\subseteq$、$\varnothing$、$\{a,b\}$、$\bigcup\mathcal{A}$、$\mathcal{P}(X)$，它们的含义在第 0.2 节给出。这些记号都可以作为新的符号加进语言，加进来以后，理论能证明的旧语言的句子不变。

::: {.example label="例 0.1.9" title="子集与空集"}
子集和空集在第 0.2 节定义，这里把它们的记号加进语言。先加入二元关系符号 $\subseteq$，公理为
$$
\forall x\,\forall y\,\bigl(x\subseteq y\leftrightarrow\forall z\,(z\in x\to z\in y)\bigr).
$$

再加入常元 $\varnothing$。这需要先知道 ZF 证明恰有一个集合没有元素。存在性由空集公理得到，唯一性由外延公理得到：两个都没有元素的集合有相同的元素，所以相等（两条公理见第 0.2 节）。$\varnothing$ 的公理为 $\forall y\,\neg\,y\in\varnothing$。

新语言中的句子 $\forall x\,(\varnothing\subseteq x)$ 可以译回只含 $\in$ 的句子，例如
$$
\forall x\,\exists u\,\bigl(\forall y\,\neg\,y\in u\wedge\forall z\,(z\in u\to z\in x)\bigr).
$$
:::

"恰有一个"写作 $\exists!$：$\exists!y\,\psi(y)$ 是 $\exists y\,\bigl(\psi(y)\wedge\forall y'\,(\psi(y')\to y'=y)\bigr)$ 的缩写，其中 $y'$ 是不在 $\psi$ 中出现的变元。

::: {.definition label="定义 0.1.10" title="定义性扩张"}
设 $T$ 是语言 $L$ 中的理论。新符号有两种加法。

第一种，设 $\varphi(x_1,\dots,x_n)$ 是 $L$ 的公式，$R$ 是一个新的 $n$ 元关系符号。$R$ 的**定义公理**（defining axiom）是
$$
\forall x_1\cdots\forall x_n\,\bigl(R(x_1,\dots,x_n)\leftrightarrow\varphi(x_1,\dots,x_n)\bigr).
$$

第二种，设 $\psi(x_1,\dots,x_n,y)$ 是 $L$ 的公式，并且 $T\vdash\forall x_1\cdots\forall x_n\,\exists!y\,\psi(x_1,\dots,x_n,y)$，$F$ 是一个新的 $n$ 元函数符号（$n=0$ 时是常元）。$F$ 的定义公理是
$$
\forall x_1\cdots\forall x_n\,\psi\bigl(x_1,\dots,x_n,F(x_1,\dots,x_n)\bigr).
$$

在 $L$ 中加入一个这样的新符号，在 $T$ 中加入它的定义公理，得到语言 $L'$ 中的理论 $T'$。由 $T$ 经有限步或可数无穷步这样的添加得到的理论，称为 $T$ 的**定义性扩张**（definitional extension），每一步可以用到前面已经加入的符号。
:::

下面的定理说，这样加入的新符号只带来书写上的方便：旧语言中能证明的句子不增不减，含新符号的公式都可以改写成不含它的公式。

::: {.theorem label="定理 0.1.7" title="定义性扩张不增加强度〔ZF〕"}
设 $L$ 是可数语言，$T'$ 由 $L$ 中的理论 $T$ 按定义 0.1.10 加入一个新符号得到。

1. 对 $L$ 的每个句子 $\sigma$，$T'\vdash\sigma$ 当且仅当 $T\vdash\sigma$。特别地，$T'$ 相容当且仅当 $T$ 相容。
2. 对 $L'$ 的每个公式 $\theta'$，有 $L$ 的一个公式 $\theta$，它与 $\theta'$ 的自由变元相同，并且 $T'$ 证明 $\theta'$ 与 $\theta$ 等价。
:::

第 1 条说 $T'$ 是 $T$ 的**保守扩张**（conservative extension）：新理论证明的旧语言句子，旧理论都能证明。第 2 条说新符号总可以消去。

**证明思路**。第 1 条中"当"的方向成立是因为 $T$ 的公理都是 $T'$ 的公理。另一方向，把 $T$ 的每个模型 $\mathcal{M}$ 扩张为 $L'$ 的结构 $\mathcal{M}'$：$R$ 解释为 $\varphi$ 在 $\mathcal{M}$ 中定义的关系；$F$ 在 $(a_1,\dots,a_n)$ 处的值解释为使 $\psi$ 成立的那个唯一的 $b$，由定理 0.1.1，$\mathcal{M}$ 中确实恰有一个这样的 $b$。$\mathcal{M}'$ 是 $T'$ 的模型。如果 $T'\vdash\sigma$，由定理 0.1.1，$\sigma$ 在 $\mathcal{M}'$ 中成立；$\sigma$ 不含新符号，所以 $\sigma$ 在 $\mathcal{M}$ 中成立。于是 $T\models\sigma$，由定理 0.1.2，$T\vdash\sigma$。

第 2 条对关系符号的做法是把 $R(t_1,\dots,t_n)$ 换成 $\varphi(t_1,\dots,t_n)$。对函数符号，把含有 $F(t_1,\dots,t_n)$ 的原子公式 $\chi(F(t_1,\dots,t_n))$，从最里层的 $F$ 开始，换成 $\exists z\,\bigl(\psi(t_1,\dots,t_n,z)\wedge\chi(z)\bigr)$，其中 $z$ 是一个没有用过的变元。两种情形下，代入之前都先给约束变元改名，使它们不与各个 $t_i$ 中的变元相同。如果定义所用的公式不含某个 $x_i$，再并上 $t_i=t_i$，使自由变元不减少。

定理假设语言可数，是为了在第 1 条的证明中直接引用定理 0.1.2。这个假设可以去掉：定理有不经过模型的证明，对任意语言都成立，出处见文献注记。逐步加入多个符号时，逐步使用这个定理；步数无穷时，一个形式证明只用到有限多条定义公理，归结为有限步的情形。

唯一性用在第 2 条。如果只知道 $T\vdash\forall x_1\cdots\forall x_n\,\exists y\,\psi$，加入 $F$ 和公理 $\forall x_1\cdots\forall x_n\,\psi(x_1,\dots,x_n,F(x_1,\dots,x_n))$ 仍然得到保守扩张，但 $F$ 一般消不去。这时使 $\psi$ 成立的 $y$ 可以不止一个。$\chi(F(t_1,\dots,t_n))$ 说的是其中由 $F$ 指定的那一个满足 $\chi$，$\exists z\,\bigl(\psi(t_1,\dots,t_n,z)\wedge\chi(z)\bigr)$ 说的是其中有一个满足 $\chi$，两者不再等价。有了唯一性，$F$ 的值由公式 $\psi$ 确定，含 $F$ 的句子都可以用 $\psi$ 改写。

第 0.2 节的公理中，配对公理、并集公理、幂集公理、分离模式、替换模式给出的集合都由公式唯一确定。例如 ZF 证明 $\forall a\,\forall b\,\exists!p\,\forall z\,(z\in p\leftrightarrow z=a\vee z=b)$，所以可以按定义 0.1.10 的第二种加法引入二元函数符号 $\{a,b\}$。有的记号带着前提：替换模式给出的集合要求所给的公式为每个元素恰好确定一个对象，第 0.2 节的 $\bigcap\mathcal{A}$ 要求 $\mathcal{A}$ 非空。这样的记号只在前提成立的地方使用。为了套用定义 0.1.10，可以规定前提不成立时它表示 $\varnothing$，这样，定义 0.1.10 要求的"恰有一个"就对每一组参数都成立。这个规定不影响任何用到这个记号的定理。

由定理 0.1.7，用这些记号写成的定理都可以译回只含 $\in$ 的句子，ZF 能证明的只含 $\in$ 的句子也不因此增多。第 1 章的选择公理只断言选择函数存在，没有给出唯一确定它的公式。所以选择函数得不到一个可以这样消去的记号。

## Lean 形式化

本节的七个定理都有 Lean 证明。陈述建立在 Lean 的数理逻辑库 Foundation 上，下面提到它的名字时省去开头的 `FFL.FirstOrder.` 或 `FFL.`。语言是 `L : Language`，句子是 `Sentence L`，理论 `Theory L` 是句子的集合。`T ⊢ σ` 是 Foundation 的矢列演算中的可证性，相容和独立是 `Entailment.Consistent T` 和 `Entailment.Independent T σ`。Foundation 把相容定义为有某个句子不能证明，定义 0.1.5 之后说明了这与正文的定义等价。Lean 中每个对象属于一个类型，类型可以看作集合。结构的论域是一个非空类型 `M`，符号的解释是 `Tarski.Structure L M`。`M↓[L] ⊧ σ` 说 $\sigma$ 在这个结构中成立，`M↓[L] ⊧* T` 说它是 $T$ 的模型。

陈述与正文有三处写法不同。第一，Foundation 的形式系统不把等号算作逻辑符号。陈述让语言带一个等号符号（`[L.Eq]`），只考虑把它解释为相等的结构（`[Tarski.Structure.Eq L M]`），正文的理论对应证明等号公理 `𝗘𝗤 L` 的理论（`[𝗘𝗤 L ⪯ T]`）。完备性定理、定理 0.1.6 第 2 条和定理 0.1.7 带着这个假设，其余各条对任何理论成立。第二，可数语言写成 `[L.Encodable]`，它为每个元数的符号给出一个到自然数的编码，这些编码合起来就给出全部非逻辑符号的一个编码，与正文的可数语言相当。第三，Lean 的类型分成 `Type 0`、`Type 1`、…许多层。结论中的模型在语言的符号所在的那一层 `Type u`。可靠性定理对任何一层的模型成立，紧致性定理和定理 0.1.6 第 1 条的假设中的模型可以在任何一层。完备性定理的第二种说法只要求 $\sigma$ 在 `Type u` 的每个模型中成立，假设比正文弱，陈述因此更强。下面是定理 0.1.2 和定理 0.1.6 第 1 条的陈述。

```lean
theorem completeness_countable [L.Encodable] (T : Theory L) [𝗘𝗤 L ⪯ T]
    (hT : Entailment.Consistent T) :
    ∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure L M) (_ : Tarski.Structure.Eq L M),
      M↓[L] ⊧* T

theorem independent_of_models (T : Theory L) (σ : Sentence L)
    (hσ : ∃ (M : Type v) (_ : Nonempty M) (_ : Tarski.Structure L M)
      (_ : Tarski.Structure.Eq L M), M↓[L] ⊧* T ∧ M↓[L] ⊧ σ)
    (hnσ : ∃ (N : Type w) (_ : Nonempty N) (_ : Tarski.Structure L N)
      (_ : Tarski.Structure.Eq L N), N↓[L] ⊧* T ∧ N↓[L] ⊧ ∼σ) :
    Entailment.Independent T σ
```

定理 0.1.7 中，新符号取自只有这一个符号的语言 `RelSymbol n` 或 `FuncSymbol n`。函数符号的第 1 条如下。

```lean
theorem conservative_function [L.Encodable] (T : Theory L) [𝗘𝗤 L ⪯ T] (n : ℕ)
    (ψ : Semisentence L (n + 1)) (hψ : T ⊢ ∀¹* (∃¹! ψ)) :
    let ι := Language.Hom.add₁ L (FuncSymbol.{u} n)
    let F : Semiterm (L.add (FuncSymbol.{u} n)) Empty n :=
      Semiterm.func ((Language.Hom.add₂ L (FuncSymbol.{u} n)).func ⟨⟨rfl⟩⟩) (fun i => #i)
    let T' : Theory (L.add (FuncSymbol.{u} n)) :=
      insert (∀¹* (Semiformula.lMap ι ψ).subst (F :> fun i => #i)) (T.lMap ι ∪ 𝗘𝗤 _)
    (∀ σ : Sentence L, T' ⊢ Semiformula.lMap ι σ ↔ T ⊢ σ) ∧
      (Entailment.Consistent T' ↔ Entailment.Consistent T)
```

Foundation 用编号 `#0`、`#1`、…表示要由外层量词约束的变元，`Semisentence L k` 是只含这样 $k$ 个变元的公式。$\psi(x_1,\dots,x_n,y)$ 写成 `Semisentence L (n + 1)`，其中 $y$ 是 `#0`，`∀¹* (∃¹! ψ)` 就是 $\forall x_1\cdots\forall x_n\,\exists!y\,\psi$。`ι` 把 $L$ 的句子看作新语言的句子，`F` 是新符号作用于 $x_1,\dots,x_n$。`(Semiformula.lMap ι ψ).subst (F :> fun i => #i)` 把 $\psi$ 中的 $y$（`#0`）换成 $F(x_1,\dots,x_n)$，并把 $x_j$ 的编号由 `#j` 改为 `#(j-1)`，所以插入 $T'$ 的那个句子就是定义公理 $\forall x_1\cdots\forall x_n\,\psi(x_1,\dots,x_n,F(x_1,\dots,x_n))$。$T'$ 由 $T$、这条定义公理和新语言的等号公理组成。第 2 条 `eliminable_function` 对新语言的每个公式 `φ'` 给出 $L$ 的一个公式 `φ₀`，两者的自由变元相同，并且 $T'$ 证明在两者的等价式前面对全部自由变元加上全称量词所得的句子。关系符号的两个声明与此相同。

定理 0.1.1 至定理 0.1.5 引用 Foundation 的定理：可靠性定理是 `Theory.Proof.sound`，完备性定理是 `Theory.satisfiable_iff_consistent` 和 `Theory.Proof.complete`，紧致性定理是 `compact`，再由 `satisfiable_iff_eq` 和 `consequence_iff_eq` 换到把等号解释为相等的模型。紧致性定理的假设中任何一层的模型，先由可靠性定理和完备性定理换到 `Type u`。Foundation 证明完备性定理和紧致性定理的路线与正文不同：它先对单个句子造出模型，再用超积（第 12 章）证明紧致性定理，由此得到任意理论的完备性定理。可数语言也走这条路，陈述中的假设 `[L.Encodable]` 在证明中都不起作用。定理 0.1.6 的两条按正文的证明。定理 0.1.7 第 1 条中由 $T'\vdash\sigma$ 推出 $T\vdash\sigma$ 的一步按正文把 $T$ 的模型扩张为 $T'$ 的模型；$F$ 的值是那个唯一的 $b$，Lean 要把存在性的证明变成函数，用的是由内置的选择公理定义的 `Classical.epsilon`。反方向也经过模型和完备性定理，不像正文那样直接得到。第 2 条用 Foundation 的译法 `DirectTranslation`。它先用新的约束变元给每个子项命名，再换掉原子公式，与正文从最里层的 $F$ 开始的替换不同。译文与原公式等价，先在每个模型中验证，再由完备性定理回到可证。

公理报告是 Lean 的命令 `#print axioms` 列出的、一个证明直接或间接用到的全部公理，它的读法见第 1 章的"Lean 形式化"一节。表中每个声明的报告都含 `Classical.choice`，证明中没有任何选取的可靠性定理也是如此：它来自 Mathlib 和 Foundation 的定义和引理，定理 0.1.7 的证明也直接用到它。所以无论 Foundation 的证明走哪条路，报告都分不出标注〔ZF〕的定理 0.1.2、定理 0.1.4 和标注〔超滤子引理〕的定理 0.1.3、定理 0.1.5，也不能说明哪个定理需要选择公理。定理 0.1.3 和定理 0.1.5 的 Lean 陈述没有把超滤子引理写成假设。在 Foundation 的证明中，这样的假设只能代替取超滤子的那一步。同一条路上还要为每个有限子集取一个模型，在超积的每个坐标中取见证，这两处用的是 Lean 内置的选择公理。写上这个假设，会让人以为证明只用到超滤子引理。Lean 证实的是陈述成立，标注的根据是正文的证明思路和文献注记中的出处。

正文中的 Gödel 第二不完全性定理没有编号，也没有 Lean 陈述。Foundation 证明的第二不完全性定理 `Arithmetic.consistent_unprovable` 说的是 Foundation 的算术语言中的理论，这个语言的非逻辑符号是 $0$、$1$、$+$、$\cdot$、$<$ 和等号，与例 0.1.1 的算术语言不同。定理要求理论相容，能证明 Foundation 中名为 $\mathrm{I}\Sigma_1$ 的一组算术公理，并且它的公理由一个特定形式的算术公式给出。这个公式有两种写法，其中一种在自然数中恰好定义全部公理的编号，$\mathrm{I}\Sigma_1$ 证明两种写法等价。因此它的公理可以机械地辨认。正文说的是集合论语言中包含 ZF 的理论，要陈述它，需要在集合论语言中写出"$T$ 相容"这句话，也就是用集合给公式和形式证明编码，Foundation 没有这样的定义。

| 正文 | Lean 声明 | 文件 | 公理报告 |
| --- | --- | --- | --- |
| 定理 0.1.1 | `AC.Sec01.soundness`，`AC.Sec01.consistent_of_model` | [AC/Sec01.lean](../lean/AC/Sec01.lean) | 含 `Classical.choice` |
| 定理 0.1.2 | `AC.Sec01.completeness_countable`，`AC.Sec01.provable_of_consequence_countable` | [AC/Sec01.lean](../lean/AC/Sec01.lean) | 含 `Classical.choice` |
| 定理 0.1.3 | `AC.Sec01.completeness`，`AC.Sec01.provable_of_consequence` | [AC/Sec01.lean](../lean/AC/Sec01.lean) | 含 `Classical.choice` |
| 定理 0.1.4 | `AC.Sec01.compactness_countable` | [AC/Sec01.lean](../lean/AC/Sec01.lean) | 含 `Classical.choice` |
| 定理 0.1.5 | `AC.Sec01.compactness` | [AC/Sec01.lean](../lean/AC/Sec01.lean) | 含 `Classical.choice` |
| 定理 0.1.6 第 1 条 | `AC.Sec01.independent_of_models` | [AC/Sec01.lean](../lean/AC/Sec01.lean) | 含 `Classical.choice` |
| 定理 0.1.6 第 2 条 | `AC.Sec01.models_of_independent` | [AC/Sec01.lean](../lean/AC/Sec01.lean) | 含 `Classical.choice` |
| 定理 0.1.7 第 1 条 | `AC.Sec01.conservative_relation`，`AC.Sec01.conservative_function` | [AC/Sec01.lean](../lean/AC/Sec01.lean) | 含 `Classical.choice` |
| 定理 0.1.7 第 2 条 | `AC.Sec01.eliminable_relation`，`AC.Sec01.eliminable_function` | [AC/Sec01.lean](../lean/AC/Sec01.lean) | 含 `Classical.choice` |

## 文献注记

完整证明的出处：

- 语言、公式、结构和满足：R. Zach, *Sets, Logic, Computation: An Open Introduction to Metalogic*, Open Logic Project, 2025 年秋季版，第 6 章 "Syntax of First-Order Logic"、第 7 章 "Semantics of First-Order Logic"、第 8 章 "Theories and Their Models"。书中的语言只有可数多个符号。
- 形式证明与定理 0.1.1：同书第 9 章 "Derivation Systems" 介绍几种形式系统，第 10 章 "The Sequent Calculus" 和第 11 章 "Natural Deduction" 各自证明可靠性定理。
- 定理 0.1.2 和定理 0.1.4：同书第 12 章 "The Completeness Theorem"，按本节所说的三步证明完备性定理，再推出紧致性定理。例 0.1.7 取自该章讲紧致性定理的一节。
- 定理 0.1.1、定理 0.1.2 和定理 0.1.4 的另一种写法：*Stanford Encyclopedia of Philosophy* 的条目 "Classical Logic"（S. Shapiro, T. Kouri Kissel），第 3 节用自然演绎定义形式证明，第 5 节 "Meta-theory" 证明可靠性定理，给出完备性定理和紧致性定理的证明概要。定理 0.1.6 的证明用到的各步都在该节中。
- 定理 0.1.3 和定理 0.1.5 的强度：*Stanford Encyclopedia of Philosophy* 的条目 "The Axiom of Choice"（J. L. Bell）列出了与布尔素理想定理等价的命题，其中有一阶逻辑的紧致性定理和完备性定理。布尔素理想定理与超滤子引理等价，陈述见 L. J. Halbeisen, *Combinatorial Set Theory: With a Gentle Introduction to Forcing*（Springer，2012）第 5 章 "The Prime Ideal Theorem and Related Statements" 一节的 Theorem 5.15。这里读的是作者主页上日期为 2011 年 11 月 17 日的稿本，编号以它为准。
- 由超滤子引理证明任意语言的紧致性定理：A. C. Paseau, R. Leek, "The Compactness Theorem", *Internet Encyclopedia of Philosophy*，第 4b 节。证明按本节所说的办法添加常元、造出模型，最后的验证只给了概要。
- 由任意语言的紧致性定理推出超滤子引理：M. Bodirsky, *Model Theory*（TU Dresden 课程讲义，2026 年 6 月稿）第 2.6 节。
- 定理 0.1.7：M. Hoyois, *The Syntax of First-Order Logic*（EPFL 讲义，2015）第 II 章第 2 节 "Extensions by definitions"，对新的关系符号和函数符号各给出完整证明。证明是语法的，不经过模型，对任意语言成立。同章第 4.4 节证明只有存在性时扩张仍然保守。用模型扩张证明保守性的写法见 S. Buss 在 UCSD 的课程 Math 260A 的学生笔记，2012 年冬季 3 月 5 日和 3 月 7 日两讲。两条标准的含义见 *Stanford Encyclopedia of Philosophy* 的条目 "Definitions"（A. Gupta, S. Mackereth），第 2.3 节 "Conservativeness and eliminability" 和第 2.4 节 "Definitions in normal form"。
- 第二不完全性定理：*Stanford Encyclopedia of Philosophy* 的条目 "Gödel's Incompleteness Theorems"（P. Raatikainen）第 1.1 节。它对 ZF 的应用见 Hoyois 同一讲义第 V 章第 6 节。

原始文献：

- A. Malcev (Mal'cev), "Untersuchungen aus dem Gebiete der mathematischen Logik", *Recueil Mathématique* (Mat. Sbornik), N.S. 1(43) (1936), 323–336。第 1 节对任意多个命题公式证明紧致性，第 4 节把一阶公式系统化归为命题公式系统。
