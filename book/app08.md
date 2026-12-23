# 附录八 记号表

读到书的中间，遇到一个记不清的符号，例如 $\operatorname{cf}(\alpha)$、$M[G]$ 或 $\boldsymbol{\Sigma}^1_2$，往回找它第一次出现的地方，常常要翻很多页。下面的表把全书固定使用的记号收在一起，对每个记号写出它的意思和第一次说明它的地方。

## 怎样读这些表

记号按学科分成十一组，依次是逻辑；集合；关系、函数与序；数；集合的大小；序数与基数；选择原理；代数、拓扑与测度；模型与力迫；描述集合论；其他基础。记号较多的三组（逻辑；代数、拓扑与测度；其他基础）又按题目分成几张表。归组只看学科，不看记号出自哪一章：例如第 41 章的概率 $\Pr$ 在"测度与概率"一表中，第 34 章的恒假公式 $\bot$ 在逻辑一组中。同一张表中，记号按引入的先后排列。

每张表有三列。"记号"一列照正文的写法写出记号，其中的字母代表合适的对象：$\aleph(X)$ 中的 $X$ 可以是任何集合，$\mathcal{M}$ 是结构，$T$ 是理论，$\varphi$ 是公式；正文换用别的字母时，意思不变。"含义"一列是简短的说明，较长的说明写在表下的注中，每条注以它所说的记号开头。"引入处"一列是第一次说明这个记号的节或章，那里有它的定义或说明。

字体的区别有意义。粗体的 $\mathbf{V}$ 和 $\mathbf{L}$ 是类，不加粗的 $V_\alpha$ 和 $L_\alpha$ 是它们的层。不加粗的 $L$ 也表示语言，如 $L_{\mathbb{R}}$ 和 $L_\varepsilon$；不加粗的 $V$ 也表示向量空间。粗体的 $\boldsymbol{\Sigma}^1_n$、$\boldsymbol{\Pi}^1_n$ 是集合的层级，允许实数参数。不加粗的 $\Sigma^0_n$、$\Sigma^1_n$ 称为细体，是公式的层级，也指由这样的公式不带参数定义的集合。黑板粗体的 $\mathbb{P}$ 只表示力迫偏序，概率写作 $\Pr$。Lebesgue 测度记作 $m$。

表中每个记号只有一个意思，例外有四处。前三处在第 0.4 节说明。第一处，$(a,b)$ 表示有序对，只在正文写明"区间"的地方表示开区间；无界区间 $(a,\infty)$ 和 $(-\infty,b)$ 也只在这样的地方使用。第二处，竖线 $|x|$ 对写明是实数或复数的 $x$ 表示绝对值，对集合表示大小。第三处，尖括号在正文说到 Hilbert 空间或内积的地方表示内积 $\langle x,y\rangle$，在其余地方表示有限序列 $\langle a_0,\dots,a_{n-1}\rangle$；中间有竖线的 $\langle G\mid R\rangle$ 是第 33 章由生成元和关系给出的框架。第四处是 $\wedge$ 和 $\vee$：在两个公式之间是联结词"且"和"或"（第 0.1 节），在布尔代数或格的两个元素之间是下确界和上确界（第 7 章、第 33 章）。所以两端有限的开区间没有单列一行，它写在有序对一行的注中。$\lvert x\rvert$ 和 $\lvert X\rvert$ 各占一行，前一行在"数"一组，后一行在"集合的大小"一组。

## 逻辑

### 公式、证明与模型

| 记号 | 含义 | 引入处 |
| --- | --- | --- |
| $\in$ | 属于：集合论语言唯一的非逻辑符号 | 第 0.1 节 |
| $\neg$ | 联结词"非" | 第 0.1 节 |
| $\wedge$ | 联结词"且"；布尔代数或格中是下确界 | 第 0.1 节 |
| $\vee$ | 联结词"或"；布尔代数或格中是上确界 | 第 0.1 节 |
| $\to$ | 联结词"蕴含" | 第 0.1 节 |
| $\leftrightarrow$ | 联结词"当且仅当" | 第 0.1 节 |
| $\forall$ | 全称量词"对每个" | 第 0.1 节 |
| $\exists$ | 存在量词"存在" | 第 0.1 节 |
| $=$ | 等号，所有语言共用的逻辑符号 | 第 0.1 节 |
| $x\neq y$ | $\neg\,x=y$ 的缩写 | 第 0.1 节 |
| $x\notin y$ | $\neg\,x\in y$ 的缩写 | 第 0.1 节 |
| $\forall x\in y\,\varphi$ | $\forall x\,(x\in y\to\varphi)$ 的缩写 | 第 0.1 节 |
| $\exists x\in y\,\varphi$ | $\exists x\,(x\in y\wedge\varphi)$ 的缩写 | 第 0.1 节 |
| $\varphi(x_1,\dots,x_n)$ | 公式 $\varphi$，自由变元都在 $x_1,\dots,x_n$ 之中 | 第 0.1 节 |
| $T\vdash\varphi$ | 理论 $T$ 证明公式 $\varphi$ | 第 0.1 节 |
| $T\nvdash\varphi$ | 理论 $T$ 不证明公式 $\varphi$ | 第 0.1 节 |
| $T+\sigma$ | 理论 $T$ 加入句子 $\sigma$ 得到的理论 | 第 0.1 节 |
| $R^{\mathcal{M}}$ | 符号 $R$ 在结构 $\mathcal{M}$ 中的解释 | 第 0.1 节 |
| $\mathcal{M}\models\varphi[a_1,\dots,a_n]$ | $\mathcal{M}$ 在 $a_1,\dots,a_n$ 处满足 $\varphi$ | 第 0.1 节 |
| $\mathcal{M}\models\sigma$ | 句子 $\sigma$ 在结构 $\mathcal{M}$ 中成立 | 第 0.1 节 |
| $T\models\sigma$ | 句子 $\sigma$ 是理论 $T$ 的逻辑推论 | 第 0.1 节 |
| $\bigwedge$ | 有限多个公式的合取 | 第 0.1 节 |
| $\exists!$ | 恰有一个 | 第 0.1 节 |
| $\Sigma^0_n$ | 算术层级：$n$ 组交替量词，以 $\exists$ 开头 | 第 0.6 节 |
| $\Pi^0_n$ | 算术层级：$n$ 组交替量词，以 $\forall$ 开头 | 第 0.6 节 |
| $f\sim_{\mathcal{U}}g$ | $f$ 与 $g$ 模超滤子 $\mathcal{U}$ 等价 | 第 12 章 |
| $\iff$ | 元语言的"当且仅当" | 第 12 章 |
| $\prod_{i\in I}\mathcal{M}_i/\mathcal{U}$ | 结构族 $(\mathcal{M}_i)$ 对超滤子 $\mathcal{U}$ 的超积 | 第 12 章 |
| $\mathcal{M}^I/\mathcal{U}$ | 结构 $\mathcal{M}$ 对 $I$ 上的超滤子 $\mathcal{U}$ 的超幂 | 第 12 章 |
| $\mathcal{M}\equiv\mathcal{N}$ | $\mathcal{M}$ 与 $\mathcal{N}$ 初等等价：满足同样的句子 | 第 12 章 |
| $L_{\mathbb{R}}$ | 每个实数、实函数和实数上的关系各有符号的语言 | 第 12 章 |
| $\mathrm{Con}$ | $\mathrm{Con}(T)$：理论 $T$ 相容 | 第 15 章 |
| $\Sigma^1_n$ | 解析层级：二阶算术公式，以 $\exists$ 开头 | 第 27 章 |
| $\Pi^1_n$ | 解析层级：二阶算术公式，以 $\forall$ 开头 | 第 27 章 |
| $\bot$ | 恒假的公式 | 第 34 章 |
| $\mathrm{PA}$ | Peano 算术 | 第 46 章 |

- $\wedge$：在两个公式之间是联结词；在布尔代数或格的两个元素之间是下确界（第 7 章、第 33 章）。
- $\vee$：在两个公式之间是联结词；在布尔代数或格的两个元素之间是上确界（第 7 章、第 33 章）。
- $\to$：函数的箭头见 $f\colon X\to Y$。
- $\Sigma^0_n$：开头有 $n$ 组交替的量词、第一组是存在量词、其余部分只含有界量词的算术公式；细体，也指由这样的公式不带参数定义的谓词。
- $\Pi^0_n$：开头有 $n$ 组交替的量词、第一组是全称量词、其余部分只含有界量词的算术公式；细体，也指由这样的公式不带参数定义的谓词。
- $f\sim_{\mathcal{U}}g$：使 $f(i)=g(i)$ 的指标 $i$ 组成的集合属于 $\mathcal{U}$。
- $\iff$：连接两个关于结构或集合的陈述，不是公式中的联结词 $\leftrightarrow$。
- $\Sigma^1_n$：前面有 $n$ 组交替的集合量词、以存在量词开头、其余部分是算术公式 $\theta$ 的二阶算术公式，$\theta$ 可以含有自由的集合变元（定义 27.2）；细体，也指由这样的公式不带参数定义的集合和关系。
- $\Pi^1_n$：前面有 $n$ 组交替的集合量词、以全称量词开头、其余部分是算术公式 $\theta$ 的二阶算术公式，$\theta$ 可以含有自由的集合变元（定义 27.2）；细体，也指由这样的公式不带参数定义的集合和关系。
- $\mathrm{PA}$：基本公理，加上对算术语言的每个公式的归纳公理。

### 可计算性与 ε 演算

| 记号 | 含义 | 引入处 |
| --- | --- | --- |
| $\vec n$ | 元组 $(n_1,\dots,n_k)$ 的简写 | 第 0.6 节 |
| $\varepsilon x\,\varphi(x)$ | Hilbert 的 ε 项：一个满足 $\varphi$ 的 $x$ | 第 32 章 |
| $\tau_x(R)$ | Bourbaki 的 τ 项，即 Hilbert 的 ε 项 | 第 32 章 |
| $\varphi_e$ | 第 $e$ 个程序计算的部分可计算函数 | 第 43 章 |
| $\varphi^{\mathrm{S}}$ | 前束句子 $\varphi$ 的 Skolem 化 | 第 43 章 |
| $W_e$ | 使 $\varphi_e(n)$ 有定义的 $n$ 组成的集合 | 第 43 章 |
| $L_\varepsilon$ | 语言 $L$ 加入 ε 项得到的语言 | 第 45 章 |
| $\vdash_{\varepsilon}$ | 在 ε 演算中可证 | 第 45 章 |
| $\varphi^{\varepsilon}$ | 公式 $\varphi$ 的 ε 翻译 | 第 45 章 |
| $\mathrm{CF}(E)$ | $E$ 上全体外延选择函数组成的集合 | 第 45 章 |
| $(\mathcal{M},\Phi)$ | ε 结构：结构 $\mathcal{M}$ 连同外延选择函数 $\Phi$ | 第 45 章 |
| $\mathrm{ZF}_\varepsilon$ | ε 演算加上 ZF 的公理 | 第 45 章 |
| $\hat f(A)$ | Winter 的写法：由 $f(A)$ 生成的主超滤子 | 第 45 章 |

- $\vec n$：分量可以是任何对象，例如第 12 章的 $\vec a$。
- $\vdash_{\varepsilon}$：这里的 ε 演算含 ε 外延公理。
- $\varphi^{\varepsilon}$：量词换成 ε 项，得到不含量词的公式。
- $\mathrm{CF}(E)$：$E$ 是非空集合，外延选择函数是从 $\mathcal{P}(E)$ 到 $E$ 的函数 $\Phi$。
- $(\mathcal{M},\Phi)$：$\Phi$ 是 $\mathcal{M}$ 的论域上的外延选择函数。
- $\mathrm{ZF}_\varepsilon$：ZF 的分离模式和替换模式只取不含 ε 项的公式的那些实例。
- $\hat f(A)$：$A$ 是空集时，$\hat f(A)$ 是空集。

## 集合

| 记号 | 含义 | 引入处 |
| --- | --- | --- |
| $x\subseteq y$ | $x$ 是 $y$ 的子集 | 第 0.2 节 |
| $x\subsetneq y$ | $x$ 是 $y$ 的真子集 | 第 0.2 节 |
| $\varnothing$ | 空集 | 第 0.2 节 |
| $\{a,b\}$ | $a$ 与 $b$ 的无序对 | 第 0.2 节 |
| $\{a\}$ | $a$ 的单元素集 | 第 0.2 节 |
| $\bigcup\mathcal{A}$ | $\mathcal{A}$ 的并集：$\mathcal{A}$ 的元素的元素 | 第 0.2 节 |
| $a\cup b$ | $a$ 与 $b$ 的并集 | 第 0.2 节 |
| $\{a_1,\dots,a_n\}$ | 元素恰好是 $a_1,\dots,a_n$ 的集合 | 第 0.2 节 |
| $\mathcal{P}(X)$ | $X$ 的幂集，元素是 $X$ 的全部子集 | 第 0.2 节 |
| $\{x\in X:\varphi(x)\}$ | 由分离模式从 $X$ 中分出的集合 | 第 0.2 节 |
| $a\cap b$ | $a$ 与 $b$ 的交集 | 第 0.2 节 |
| $a\setminus b$ | 差集：$a$ 中不属于 $b$ 的元素 | 第 0.2 节 |
| $\bigcap\mathcal{A}$ | 非空集合 $\mathcal{A}$ 的交集 | 第 0.2 节 |
| $\{F(x):x\in X\}$ | 由替换模式得到的集合，元素是各个 $F(x)$ | 第 0.2 节 |
| $\mathrm{ZF}$ | Zermelo–Fraenkel 集合论 | 第 0.2 节 |
| $R_A$ | $A$ 中不属于自己的元素组成的集合 | 第 0.2 节 |
| $\{x:\varphi(x)\}$ | 由公式 $\varphi$ 给出的类 | 第 0.2 节 |
| $[X]^n$ | $X$ 的全体 $n$ 元子集，$n$ 是正整数 | 第 13 章 |
| $h\triangle c$ | 对称差 $(h\setminus c)\cup(c\setminus h)$ | 第 44 章 |
| $[X]^{<\omega}$ | $X$ 的全体有限子集组成的集合 | 第 44 章 |

- $\{x\in X:\varphi(x)\}$：元素是 $X$ 中满足 $\varphi$ 的元素。

## 关系、函数与序

| 记号 | 含义 | 引入处 |
| --- | --- | --- |
| $(a,b)$ | $a$ 与 $b$ 的有序对 $\{\{a\},\{a,b\}\}$ | 第 0.3 节 |
| $(a_1,\dots,a_n)$ | 以 $a_1,\dots,a_n$ 为分量的 $n$ 元组 | 第 0.3 节 |
| $A\times B$ | $A$ 与 $B$ 的笛卡尔积 | 第 0.3 节 |
| $A_1\times\cdots\times A_n$ | $A_1,\dots,A_n$ 的笛卡尔积 | 第 0.3 节 |
| $M^n$ | $M$ 的元素组成的全体 $n$ 元组 | 第 0.3 节 |
| $x\,R\,y$ | $(x,y)$ 属于关系 $R$ | 第 0.3 节 |
| $\operatorname{dom}R$ | 关系 $R$ 的定义域 | 第 0.3 节 |
| $\operatorname{ran}R$ | 关系 $R$ 的值域 | 第 0.3 节 |
| $<$ | 严格偏序；用于数时是通常的小于 | 第 0.3 节 |
| $f(x)$ | 函数 $f$ 在 $x$ 处的值 | 第 0.3 节 |
| $f\colon X\to Y$ | $f$ 是定义域为 $X$、值都属于 $Y$ 的函数 | 第 0.3 节 |
| $x\mapsto F(x)$ | 由公式给出的对应限制在一个集合上所得的函数 | 第 0.3 节 |
| $Y^X$ | 从 $X$ 到 $Y$ 的全体函数组成的集合 | 第 0.3 节 |
| $f[A]$ | $A$ 在函数 $f$ 下的像 | 第 0.3 节 |
| $f^{-1}[B]$ | $B$ 在函数 $f$ 下的原像 | 第 0.3 节 |
| $f^{-1}$ | 双射 $f$ 的逆函数 | 第 0.3 节 |
| $g\circ f$ | 复合：先作用 $f$，再作用 $g$ | 第 0.3 节 |
| $\mathrm{id}_X$ | $X$ 上的恒等函数 | 第 0.3 节 |
| $f\restriction A$ | 函数 $f$ 在 $A$ 上的限制 | 第 0.3 节 |
| $[x]$ | $x$ 的等价类 | 第 0.3 节 |
| $x\sim y$ | $x$ 与 $y$ 在等价关系 $\sim$ 下等价 | 第 0.3 节 |
| $A/{\sim}$ | $A$ 对等价关系 $\sim$ 的商集 | 第 0.3 节 |
| $(A_i)_{i\in I}$ | 以 $I$ 为指标集的集合族 | 第 0.3 节 |
| $\bigcup_{i\in I}A_i$ | 集合族 $(A_i)_{i\in I}$ 各项的并集 | 第 0.3 节 |
| $\prod_{i\in I}A_i$ | 集合族的乘积，即全体选择函数的集合 | 第 0.3 节 |
| $\le$ | 偏序；用于数时是通常的小于等于 | 第 0.3 节 |
| $(P,\le)$ | 集合 $P$ 与其上的偏序 $\le$ 组成的偏序集 | 第 0.3 节 |
| $\chi_A$ | $A$ 的特征函数：在 $A$ 上取 $1$，在别处取 $0$ | 第 0.5 节 |
| $\langle a_0,\dots,a_{n-1}\rangle$ | 依次取值 $a_0,\dots,a_{n-1}$ 的有限序列 | 第 14 章 |
| $M^{<\mathbb{N}}$ | $M$ 的元素组成的全体有限序列，含空序列 | 第 14 章 |
| $s^\frown t$ | 有限序列 $s$ 后面接上 $t$ 得到的序列 | 第 24 章 |
| $\mathrm{LO}(X)$ | 有限集 $X$ 上全体严格线序（偏好） | 第 42 章 |
| $I_P(x,y)$ | 偏好组合 $P$ 中认为 $x$ 优于 $y$ 的选民 | 第 42 章 |
| $\mathcal{D}_F$ | 社会福利函数 $F$ 的全体决定性联盟 | 第 42 章 |
| $F_{\mathcal{U}}$ | 由超滤子 $\mathcal{U}$ 给出的社会福利函数 | 第 42 章 |
| $\hat s$ | 有限序列 $s$ 后面补上无穷多个 $0$ | 第 43 章 |
| $\bigsqcup_n d_n$ | 递增序列 $d_0\sqsubseteq d_1\sqsubseteq\cdots$ 的最小上界 | 第 43 章 |

- $(a,b)$：只在正文写明"区间"的地方，$(a,b)$ 表示开区间 $\{x\in\mathbb{R}:a<x<b\}$（第 0.4 节）。
- $A_1\times\cdots\times A_n$：即 $(A_1\times\cdots\times A_{n-1})\times A_n$，元素是第 $k$ 个分量属于 $A_k$ 的 $n$ 元组。
- $M^n$：$n$ 是正整数；这时 $M^n$ 不读作从 $n$ 到 $M$ 的函数的集合。
- $<$：严格偏序是反自反、传递的关系。
- $Y^X$：上标 $X$ 是集合；上标是正整数时见 $M^n$。
- $\le$：偏序是自反、反对称、传递的关系。
- $\langle a_0,\dots,a_{n-1}\rangle$：它是定义在 $\{0,\dots,n-1\}$ 上的函数；空序列记作 $\langle\rangle$。正文说到 Hilbert 空间或内积时，尖括号表示内积（第 0.4 节）。
- $s^\frown t$：$t$ 是有限序列或一招。
- $F_{\mathcal{U}}$：$\mathcal{U}$ 是选民集合上的超滤子；$I_P(x,y)$ 属于 $\mathcal{U}$ 时，集体认为 $x$ 优于 $y$。

## 数

| 记号 | 含义 | 引入处 |
| --- | --- | --- |
| $S(x)$ | $x$ 的后继 $x\cup\{x\}$ | 第 0.4 节 |
| $\mathbb{N}$ | 自然数集，最小的归纳集；含 $0$ | 第 0.4 节 |
| $\mathbb{Z}$ | 整数集 | 第 0.4 节 |
| $x\mid y$ | 整数 $x$ 整除 $y$ | 第 0.4 节 |
| $\mathbb{Q}$ | 有理数集 | 第 0.4 节 |
| $a/b$ | 有理数：$(a,b)$ 所在的等价类，$b\neq 0$ | 第 0.4 节 |
| $\mathbb{R}$ | 实数集：全体 Dedekind 分割 | 第 0.4 节 |
| $\lvert x\rvert$ | 实数或复数 $x$ 的绝对值 | 第 0.4 节 |
| $\sqrt{2}$ | 负有理数和平方小于 $2$ 的有理数组成的实数 | 第 0.4 节 |
| $\sup A$ | 实数集 $A$ 的上确界 | 第 0.4 节 |
| $\inf A$ | 实数集 $A$ 的下确界：下界中的最大元 | 第 0.4 节 |
| $[a,b]$ | 闭区间：满足 $a\le x\le b$ 的实数 $x$ | 第 0.4 节 |
| $[a,b)$ | 半开区间：满足 $a\le x<b$ 的实数 $x$ | 第 0.4 节 |
| $(a,b]$ | 半开区间：满足 $a<x\le b$ 的实数 $x$ | 第 0.4 节 |
| $(a,\infty)$ | 区间 $\{x\in\mathbb{R}:a<x\}$ | 第 0.4 节 |
| $\mathbb{C}$ | 复数集 | 第 0.4 节 |
| $a+bi$ | 复数 $(a,b)$，其中 $i=(0,1)$ | 第 0.4 节 |
| $[0,\infty]$ | 非负实数，加上比它们都大的 $\infty$ | 第 0.6 节 |
| $\lfloor w\rfloor$ | 不超过实数 $w$ 的最大整数 | 第 8 章 |
| $\liminf$ | 有界实数列的下极限 | 第 9 章 |
| $\limsup$ | 有界实数列的上极限 | 第 9 章 |
| $\lim_nx_n$ | 收敛序列 $(x_n)$ 的极限 | 第 9 章 |
| $e^z$ | 复指数函数 $\exp z$ 的另一种写法 | 第 11 章 |
| ${}^*\mathbb{R}$ | 超实数集 | 第 12 章 |
| ${}^*f$ | 实函数 $f$ 在超实数上的延拓 | 第 12 章 |
| $\operatorname{st}(x)$ | 有限超实数 $x$ 的标准部分 | 第 12 章 |
| $\operatorname{Re}$ | 复数的实部 | 第 22 章 |
| $\bar t$ | 复数 $t$ 的共轭复数 | 第 22 章 |
| $\exp z$ | 复指数函数 $\sum_k z^k/k!$ | 第 29 章 |
| $\log x$ | 正实数 $x$ 的自然对数 | 第 29 章 |
| $x^{-s}$ | $\exp(-s\log x)$，$x$ 是正实数，$s$ 是复数 | 第 29 章 |
| $\zeta(s)$ | ζ 函数在 $s$ 处的值 | 第 29 章 |
| $\eta(s)$ | η 函数在 $s$ 处的值 | 第 29 章 |
| $\operatorname{Im}s$ | 复数 $s$ 的虚部 | 第 29 章 |
| $\sigma(n)$ | 正整数 $n$ 的全部正因数之和 | 第 29 章 |
| $H_n$ | 第 $n$ 个调和数 $1+1/2+\cdots+1/n$ | 第 29 章 |
| $\lceil y\rceil$ | 不小于实数 $y$ 的最小整数 | 第 41 章 |
| $s_n(x)$ | 效用流 $x$ 的前 $n+1$ 项之和 | 第 42 章 |

- $|x|$：只对写明是实数或复数的 $x$ 使用；集合的大小见 $\lvert X\rvert$。
- $(a,\infty)$：$[a,\infty)$、$(-\infty,b)$、$(-\infty,b]$ 同样定义，$\infty$ 和 $-\infty$ 只是记号；第 0.6 节的 $[0,\infty]$ 另把 $\infty$ 作为一个元素加入。同 $(a,b)$ 一样，只在写明"区间"的地方这样读。
- $\liminf$：$\liminf_n x_n=\sup_N\inf_{n\ge N}x_n$。
- $\limsup$：$\limsup_n x_n=\inf_N\sup_{n\ge N}x_n$。
- ${}^*\mathbb{R}$：$L_{\mathbb{R}}$ 结构 $\mathbb{R}$ 对 $\mathbb{N}$ 上一个非主超滤子的超幂。
- ${}^*f$：即 $f$ 的符号在 ${}^*\mathbb{R}$ 中的解释。
- $\operatorname{st}(x)$：与 $x$ 无穷接近的唯一实数。
- $\operatorname{Re}$：$\operatorname{Re}z$ 是复数 $z$ 的实部。
- $\bar t$：较长的式子上画长横线，如 $\overline{y_n}$。
- $\zeta(s)$：$\operatorname{Re}s>1$ 时 $\zeta(s)=\sum_n n^{-s}$。
- $\eta(s)$：$\operatorname{Re}s>0$ 时是交错级数 $\sum_n(-1)^{n-1}n^{-s}$ 的和。

## 集合的大小

| 记号 | 含义 | 引入处 |
| --- | --- | --- |
| $X\approx Y$ | $X$ 与 $Y$ 等势：有从 $X$ 到 $Y$ 的双射 | 第 0.5 节 |
| $\lvert X\rvert\le\lvert Y\rvert$ | 存在从 $X$ 到 $Y$ 的单射 | 第 0.5 节 |
| $\lvert X\rvert<\lvert Y\rvert$ | 有从 $X$ 到 $Y$ 的单射，而两者不等势 | 第 0.5 节 |
| $J(m,n)$ | 配对函数 $(m+n)(m+n)+n$，$\mathbb{N}\times\mathbb{N}\to\mathbb{N}$ 的单射 | 第 0.5 节 |
| $\mathrm{CH}$ | 连续统假设 | 第 0.5 节 |
| $\lvert X\rvert$ | 集合 $X$ 的基数 | 第 5 章 |
| $\mathrm{GCH}$ | 广义连续统假设 | 第 16 章 |
| $\le^*$ | 满射比较 | 第 20 章 |

- $\le^*$：$\lvert X\rvert\le^*\lvert Y\rvert$ 指 $X$ 是空集，或者存在从 $Y$ 到 $X$ 的满射。

## 序数与基数

| 记号 | 含义 | 引入处 |
| --- | --- | --- |
| $W_{\prec w}$ | 良序集 $W$ 中排在 $w$ 前面的元素组成的前段 | 第 3 章 |
| $\omega$ | 最小的无穷序数，即作为序数的自然数集 | 第 5 章 |
| $\cong$ | 两个良序集序同构 | 第 5 章 |
| $\mathrm{Ord}$ | 全体序数组成的类 | 第 5 章 |
| $\alpha+1$ | 序数 $\alpha$ 的后继 $S(\alpha)$ | 第 5 章 |
| $\omega\cdot 2$ | $\omega$ 之后的第一个极限序数 $\omega+\omega$ | 第 5 章 |
| $V_\alpha$ | 累积层级的第 $\alpha$ 层 | 第 5 章 |
| $\mathbf{V}$ | 集合宇宙：全体集合组成的类 | 第 5 章 |
| $\operatorname{rank}(x)$ | $x$ 的秩：使 $x\subseteq V_\alpha$ 的最小 $\alpha$ | 第 5 章 |
| $\aleph(X)$ | $X$ 的 Hartogs 数 | 第 5 章 |
| $\omega_1$ | 最小的不可数序数 | 第 5 章 |
| $\omega_\alpha$ | 第 $\alpha$ 个无穷初始序数 | 第 5 章 |
| $\aleph_\alpha$ | 第 $\alpha$ 个无穷基数，即 $\omega_\alpha$ | 第 5 章 |
| $\aleph_0$ | 可数无穷集的基数，等于 $\omega$ | 第 5 章 |
| $\aleph_1$ | 最小的不可数基数，等于 $\omega_1$ | 第 5 章 |
| $2^{\aleph_0}$ | $\mathcal{P}(\mathbb{N})$ 的基数，也是 $\mathbb{R}$ 的基数 | 第 5 章 |
| $2^{\aleph_\alpha}$ | $\mathcal{P}(\aleph_\alpha)$ 的基数，即 $\lambda=\aleph_\alpha$ 时的 $2^\lambda$ | 第 16 章 |
| $\operatorname{cf}$ | 共尾度 | 第 19 章 |
| $2^\lambda$ | $\mathcal{P}(\lambda)$ 的基数（定义 5.11） | 第 19 章 |
| $\operatorname{crit}$ | 初等嵌入的临界点 | 第 23 章 |

- $V_\alpha$：$V_0$ 是空集，后继一步取幂集，极限处取并集。
- $\omega_\alpha$：$\omega_0=\omega$，后继处取 Hartogs 数，极限处取并集。
- $2^{\aleph_\alpha}$：有选择公理时它是大于 $\aleph_\alpha$ 的阿列夫。
- $\operatorname{cf}$：$\operatorname{cf}(\alpha)$ 是 $\alpha$ 的共尾子集的序型中最小的一个。
- $2^\lambda$：$\mathcal{P}(\lambda)$ 可以良序化时它是阿列夫，有选择公理时总是如此。第 34 章的 NF 中，$2^{\kappa}$ 只对形如 $\kappa=\mathrm{T}(\lvert B\rvert)=\lvert\mathcal{P}_1(B)\rvert$ 的基数定义，这时 $2^{\kappa}=\lvert\mathcal{P}(B)\rvert$。
- $\operatorname{crit}$：$\operatorname{crit}(j)$ 是使 $j(\alpha)\neq\alpha$ 的最小序数 $\alpha$。

## 选择原理

| 记号 | 含义 | 引入处 |
| --- | --- | --- |
| $\mathrm{ZFC}$ | ZF 加上选择公理 | 第 0.1 节 |
| $\mathrm{AC}$ | 选择公理写成集合论语言的句子 | 第 0.1 节 |
| $\mathrm{AC}_\omega$ | 可数选择公理 | 第 7 章 |
| $\mathrm{AC}_\omega(\mathbb{R})$ | 实数的非空子集组成的可数族有选择函数 | 第 7 章 |
| $\mathrm{DC}$ | 依赖选择公理 | 第 7 章 |

## 代数、拓扑与测度

### 代数

| 记号 | 含义 | 引入处 |
| --- | --- | --- |
| $x^{-1}$ | 群中 $x$ 的逆元；域中非零元素的乘法逆元 | 第 0.6 节 |
| $F_X$ | 集合 $X$ 上的自由群，元素是约化字 | 第 0.6 节 |
| $(a)$ | 交换环中由 $a$ 生成的理想 $\{ra:r\in R\}$ | 第 0.6 节 |
| $\mathbb{Z}/n$ | 整数模 $n$ 的等价类组成的交换环 | 第 0.6 节 |
| $K[x]$ | 系数属于交换环 $K$ 的多项式组成的环 | 第 8 章 |
| $\operatorname{span}$ | 张成的子空间 | 第 8 章 |
| $G/N$ | 阿贝尔群 $G$ 对子群 $N$ 的商群 | 第 8 章 |
| $n\mathbb{Z}$ | $n$ 的整数倍组成的集合 $\{nk:k\in\mathbb{Z}\}$ | 第 8 章 |
| $\overline{\mathbb{Q}}$ | 复数中全体代数数组成的域 | 第 8 章 |
| $K(a_0,\dots,a_n)$ | 包含域 $K$ 和 $a_0,\dots,a_n$ 的最小子域 | 第 8 章 |
| $Gx$ | 点 $x$ 在群 $G$ 作用下的轨道 | 第 11 章 |
| $\mathrm{Isom}(\mathbb{R}^n)$ | $\mathbb{R}^n$ 的全体等距变换组成的群 | 第 11 章 |
| $\mathrm{SO}(3)$ | 三维空间中绕过原点的轴的旋转组成的群 | 第 11 章 |
| $S^2$ | 三维空间中的单位球面 | 第 11 章 |
| $A\sim_G B$ | $A$ 与 $B$ 在群 $G$ 的作用下分解等价 | 第 11 章 |
| $F_2$ | 两个生成元的自由群 | 第 11 章 |

- $\operatorname{span}$：$\operatorname{span}T$ 由向量集 $T$ 中向量的全体有限线性组合组成。
- $\overline{\mathbb{Q}}$：它是 $\mathbb{Q}$ 的一个代数闭包。
- $K(a_0,\dots,a_n)$：在一个扩域中取。

### 拓扑与泛函分析

| 记号 | 含义 | 引入处 |
| --- | --- | --- |
| $\operatorname{cl}A$ | $A$ 的闭包 | 第 0.6 节 |
| $\operatorname{int}A$ | $A$ 的内部 | 第 0.6 节 |
| $N_s$ | 以有限序列 $s$ 开头的序列组成的基本开集 | 第 0.6 节 |
| $B(x,r)$ | 以 $x$ 为中心、$r$ 为半径的开球 | 第 0.6 节 |
| $\lVert x\rVert$ | 赋范空间中向量 $x$ 的范数 | 第 0.6 节 |
| $\langle x,y\rangle$ | 向量 $x$ 与 $y$ 的内积 | 第 0.6 节 |
| $\ell^2$ | 平方和收敛的实数列组成的 Hilbert 空间 | 第 0.6 节 |
| $V^*$ | 赋范空间 $V$ 的对偶空间 | 第 0.6 节 |
| $\bar B(x,r)$ | 以 $x$ 为中心、$r$ 为半径的闭球 | 第 7 章 |
| $\beta X$ | 拓扑空间 $X$ 的 Stone–Čech 紧化 | 第 9 章 |
| $\ell^\infty$ | 有界实数列组成的 Banach 空间 | 第 9 章 |
| $\mathbf{1}$ | 常数序列 $(1,1,1,\dots)$ | 第 9 章 |
| $c_{00}$ | 只有有限多项不为 $0$ 的实数列 | 第 9 章 |
| $\operatorname{diam}$ | 非空集合的直径，可以是 $\infty$ | 第 22 章 |
| $d(x,C)$ | 点 $x$ 到非空集合 $C$ 的距离 | 第 22 章 |
| $\ell^1$ | 各项绝对值之和有限的实数列 | 第 22 章 |
| $c_0$ | 收敛到 $0$ 的实数列组成的 $\ell^\infty$ 的闭子空间 | 第 22 章 |
| $\ell^\infty/c_0$ | $\ell^\infty$ 对 $c_0$ 的商空间 | 第 22 章 |
| $\mathcal{B}(H)$ | Hilbert 空间 $H$ 上全体有界线性算子 | 第 27 章 |
| $T^{*}$ | 有界线性算子 $T$ 的伴随算子 | 第 27 章 |
| $\mathcal{K}(H)$ | $H$ 上全体紧算子，$\mathcal{B}(H)$ 的双边理想 | 第 27 章 |
| $\mathcal{Q}(H)$ | Calkin 代数 $\mathcal{B}(H)/\mathcal{K}(H)$ | 第 27 章 |
| $\ell^2_{\mathbb{C}}$ | 平方和收敛的复数列组成的 Hilbert 空间 | 第 40 章 |
| $D(A)$ | Hilbert 空间中的线性算子 $A$ 的定义域 | 第 40 章 |
| $H\otimes K$ | Hilbert 空间 $H$ 与 $K$ 的张量积 | 第 40 章 |
| $\bigotimes_{n\in\mathbb{N}}Q_n$ | Hilbert 空间 $Q_0,Q_1,\dots$ 的无穷张量积 | 第 40 章 |
| $\sigma^z_n$ | 测量第 $n$ 个磁针朝向的算子 | 第 40 章 |
| $\sigma^x_n$ | 翻转第 $n$ 个磁针的算子 | 第 40 章 |
| $\Delta_l$ | $l$ 种商品的价格单纯形 | 第 42 章 |

- $N_s$：第 0.6 节对 $\{0,1\}^{\mathbb{N}}$ 中的 0-1 串定义，第 24、25 章对一般的有限序列沿用。
- $\langle x,y\rangle$：尖括号只在正文说到 Hilbert 空间或内积时表示内积，其余地方表示有限序列（第 0.4 节）。
- $\bar B(x,r)$：$\bar B(x,r)=\{y:d(x,y)\le r\}$。
- $\beta X$：$X$ 是 $\mathbb{N}$ 时写作 $\beta\mathbb{N}$。
- $\ell^\infty$：范数是上确界范数。
- $c_{00}$：范数是上确界范数。
- $\operatorname{diam}$：$\operatorname{diam}C$ 是 $C$ 中两点距离的上确界。
- $d(x,C)$：即 $d(x,y)$（$y\in C$）的下确界。
- $\ell^1$：这是 Banach 空间，范数是 $\lVert a\rVert_1=\sum_n\lvert a_n\rvert$。
- $\ell^\infty/c_0$：元素是等价类 $x+c_0$，范数是 $\limsup_n\lvert x_n\rvert$。
- $T^{*}$：稠定算子（第 40 章）和 Calkin 代数中元素的伴随也这样记。
- $\bigotimes_{n\in\mathbb{N}}Q_n$：即 von Neumann 的完全直积。
- $\sigma^z_n$：作用在无穷多个磁针的状态空间上；$\sigma^x_n$ 同。
- $\Delta_l$：分量非负、和为 $1$ 的价格向量组成的集合。

### 测度与概率

| 记号 | 含义 | 引入处 |
| --- | --- | --- |
| $m^*(A)$ | 集合 $A$ 的 Lebesgue 外测度 | 第 0.6 节 |
| $m(A)$ | 集合 $A$ 的 Lebesgue 测度 | 第 0.6 节 |
| $A+x$ | 实数集 $A$ 平移 $x$：$\{a+x:a\in A\}$ | 第 0.6 节 |
| $x\oplus t$ | $x\in[0,1)$ 与实数 $t$ 之和的小数部分 | 第 25 章 |
| $\int_E f\,dm$ | $f$ 在可测集 $E$ 上的 Lebesgue 积分 | 第 26 章 |
| $\int_0^1 F\,dm$ | 集值映射 $F$ 的 Aumann 积分 | 第 26 章 |
| $m_2$ | 平面 $\mathbb{R}^2$ 上的 Lebesgue 测度 | 第 38 章 |
| $\Pr$ | 概率空间中的概率，即一个概率测度 | 第 41 章 |
| $d_n(A)$ | $A\subseteq\mathbb{N}$ 在前 $n$ 个自然数中的比例 | 第 41 章 |
| $\mu^n$ | 概率测度 $\mu$ 的 $n$ 重乘积测度 | 第 44 章 |
| $\mathcal{H}$ | 假设类：$X$ 上一族可测子集 | 第 44 章 |
| $\operatorname{VC}(\mathcal{H})$ | 假设类 $\mathcal{H}$ 的 VC 维 | 第 44 章 |
| $\nu_{\bar x}(h)$ | 样本 $\bar x$ 中落在 $h$ 里的点所占的比例 | 第 44 章 |

- $x\oplus t$：把 $[0,1)$ 看成圆周时，$x\oplus t$ 是把 $x$ 转过 $t$ 所到的点。
- $\int_0^1 F\,dm$：$F$ 从 $[0,1]$ 映到 $\mathbb{R}^n$ 的子集，积分是 $F$ 的全体可积选择函数的积分组成的集合。
- $\Pr$：黑板粗体 $\mathbb{P}$ 不表示概率。
- $\mu^n$：即 $n$ 次独立抽取的联合分布。
- $\mathcal{H}$：每个成员把它的元素标为 $1$，其余元素标为 $0$。
- $\operatorname{VC}(\mathcal{H})$：被 $\mathcal{H}$ 打散的有限集的元素个数的最大值，没有最大值时为无穷。

## 模型与力迫

| 记号 | 含义 | 引入处 |
| --- | --- | --- |
| $a_E$ | 结构 $(M,E)$ 中 $a$ 的元素组成的集合 | 第 4 章 |
| $\varphi^M$ | 公式 $\varphi$ 相对于类 $M$ 的相对化 | 第 15 章 |
| $\mathrm{ZF}^-$ | 去掉正则公理的 ZF | 第 15 章 |
| $\mathrm{WF}$ | 良基集组成的类：属于某个 $V_\alpha$ 的集合 | 第 15 章 |
| $\mathrm{Def}(A)$ | 集合 $A$ 上全体可定义集组成的集合 | 第 16 章 |
| $L_\alpha$ | 可构造层级的第 $\alpha$ 层 | 第 16 章 |
| $\mathbf{L}$ | 可构造宇宙 | 第 16 章 |
| $\rho_{\mathbf{L}}(x)$ | 可构造集 $x$ 第一次出现的层 | 第 16 章 |
| $\mathbf{V}=\mathbf{L}$ | 可构造性公理：每个集合都可构造 | 第 16 章 |
| $<_{\mathbf{L}}$ | 可构造集之间的典范良序 | 第 16 章 |
| $\mathrm{ZFA}$ | 带原子的集合论 | 第 17 章 |
| $\mathcal{P}^\alpha(X)$ | 带原子的集合论中从 $X$ 出发的第 $\alpha$ 层 | 第 17 章 |
| $\operatorname{sym}_G(x)$ | 置换群 $G$ 中不移动 $x$ 的元素组成的子群 | 第 17 章 |
| $\operatorname{fix}_G(E)$ | $G$ 中不动 $E$ 的每个元素的置换组成的子群 | 第 17 章 |
| $\mathbb{P}$ | 力迫偏序 | 第 18 章 |
| $0_{\mathbb{P}}$ | $\mathbb{P}$ 的最小元，最弱的条件 | 第 18 章 |
| $\operatorname{Fn}(I,2)$ | 从 $I$ 到 $\{0,1\}$ 的有限部分函数组成的力迫偏序 | 第 18 章 |
| $\tau_G$ | 名称 $\tau$ 在滤子 $G$ 下的值 | 第 18 章 |
| $\check{x}$ | 集合 $x$ 的标准名称 | 第 18 章 |
| $M[G]$ | $M$ 由脱殊滤子 $G$ 得到的脱殊扩张 | 第 18 章 |
| $\Vdash$ | 力迫关系：$p\Vdash\varphi$ 读作 $p$ 力迫 $\varphi$ | 第 18 章 |
| $\pi\tau$ | 自同构 $\pi$ 作用在名称 $\tau$ 上所得的名称 | 第 18 章 |
| $\operatorname{sym}(\tau)$ | 使 $\pi\tau=\tau$ 的自同构 $\pi$ 组成的子群 | 第 18 章 |
| $\operatorname{fix}(e)$ | 固定有限集 $e$ 的每个元素的自同构组成的子群 | 第 18 章 |
| $\mathrm{HS}$ | 基础模型中的遗传对称名称组成的集合 | 第 18 章 |
| $\Vdash_{\mathrm{HS}}$ | 说对称扩张中真假的力迫关系 | 第 18 章 |
| $\mathbf{L}[a]$ | 包含实数 $a$ 的最小内模型 | 第 19 章 |
| $\mathrm{OD}$ | 序数可定义集组成的类 | 第 23 章 |
| $\mathrm{HOD}$ | 遗传序数可定义集组成的类 | 第 23 章 |
| $\mathbf{L}^{\mathcal{M}}$ | ZF 的模型 $\mathcal{M}$ 自己的可构造宇宙 | 第 27 章 |
| $\mathrm{TA}$ | Todorcevic 公理，又称开着色公理 | 第 27 章 |
| $\mathcal{V}_M$ | 由 ZFC 的可数传递模型 $M$ 生成的脱殊多宇宙 | 第 37 章 |

- $\varphi^M$：把量词限制在 $M$ 中。
- $\rho_{\mathbf{L}}(x)$：即使 $x\in L_\alpha$ 的最小序数 $\alpha$。
- $\mathcal{P}^\alpha(X)$：第 $0$ 层是 $X$，后继一步并上前一层的幂集，极限处取并集。
- $\operatorname{Fn}(I,2)$：按包含关系排序。
- $\check{x}$：$\check{x}=\{(\check{y},0_{\mathbb{P}}):y\in x\}$，它在任何滤子下的值都是 $x$。
- $\pi\tau$：$\pi\tau=\{(\pi\sigma,\pi p):(\sigma,p)\in\tau\}$。
- $\operatorname{sym}(\tau)$：即第 17 章的 $\operatorname{sym}_G$；第 18 章的群固定为 $\mathcal{G}$，所以省去下标。
- $\operatorname{fix}(e)$：用于基本 Cohen 模型：自同构由 $\omega$ 的置换给出。即第 17 章的 $\operatorname{fix}_G$，群固定为 $\mathcal{G}$，所以省去下标。
- $\Vdash_{\mathrm{HS}}$：名称取在 $\mathrm{HS}$ 中，量词只取遍 $\mathrm{HS}$。
- $\mathbf{L}[a]$：把 $a$ 当作已知的集合，照可构造宇宙的办法逐层构造。

## 描述集合论

| 记号 | 含义 | 引入处 |
| --- | --- | --- |
| $G(A)$ | 以 $A$ 为 I 的获胜集的无穷博弈 | 第 14 章 |
| $\sigma*y$ | I 服从策略 $\sigma$、II 依次出 $y$ 各项的对局 | 第 14 章 |
| $x*\tau$ | I 依次出 $x$ 各项、II 服从策略 $\tau$ 的对局 | 第 14 章 |
| $E_0$ | $\{0,1\}^{\mathbb{N}}$ 上只差有限多项的等价关系 | 第 14 章 |
| $\mathrm{AD}$ | 决定性公理 | 第 24 章 |
| $G^{**}(B)$ | 以 $B$ 为 I 的获胜集的 Banach–Mazur 博弈 | 第 24 章 |
| $\mathbf{L}(\mathbb{R})$ | 包含全体实数的最小的传递内模型 | 第 24 章 |
| $L_\alpha(\mathbb{R})$ | $\mathbf{L}(\mathbb{R})$ 的第 $\alpha$ 层 | 第 24 章 |
| $\boldsymbol{\Sigma}^0_\xi$ | Borel 层级第 $\xi$ 层的 Σ 类 | 第 25 章 |
| $\boldsymbol{\Pi}^0_\xi$ | Borel 层级第 $\xi$ 层的 Π 类 | 第 25 章 |
| $\boldsymbol{\Sigma}^1_n$ | 射影层级第 $n$ 层的 Σ 类 | 第 25 章 |
| $\boldsymbol{\Pi}^1_n$ | 射影层级第 $n$ 层的 Π 类 | 第 25 章 |
| $\boldsymbol{\Delta}^1_n$ | 同属 $\boldsymbol{\Sigma}^1_n$ 和 $\boldsymbol{\Pi}^1_n$ 的集合 | 第 25 章 |
| $P_x$ | $P\subseteq X\times Y$ 在 $x$ 处的截线 | 第 26 章 |
| $P^y$ | $P\subseteq X\times Y$ 在 $y$ 处的水平截线 | 第 38 章 |

- $G^{**}(B)$：两方轮流出非空有限序列，接起来属于 $B$ 时 I 胜。
- $L_\alpha(\mathbb{R})$：第 $0$ 层是 $V_{\omega+1}$，后继一步取可定义子集，极限处取并集。
- $\boldsymbol{\Sigma}^0_\xi$：$\xi=1$ 时是开集，$\xi>1$ 时是较低层 Π 类集合的可数并。
- $\boldsymbol{\Pi}^0_\xi$：由 $\boldsymbol{\Sigma}^0_\xi$ 集合的补集组成。
- $\boldsymbol{\Sigma}^1_n$：允许实数参数；$n=1$ 时是解析集。
- $\boldsymbol{\Pi}^1_n$：$n=1$ 时是余解析集。
- $\boldsymbol{\Delta}^1_n$：$n=1$ 时是 Borel 集。
- $P_x$：$P_x=\{y:(x,y)\in P\}$。
- $P^y$：$P^y=\{x:(x,y)\in P\}$。

## 其他基础

### 二阶算术与反推数学

| 记号 | 含义 | 引入处 |
| --- | --- | --- |
| $(Z)_n$ | 集合 $Z$ 的第 $n$ 列 $\{m:J(m,n)\in Z\}$ | 第 28 章 |
| $\mathrm{Z}_2$ | 二阶算术 | 第 28 章 |
| $\mathrm{REC}$ | 全体可计算的自然数集合组成的族 | 第 28 章 |
| $\Delta^0_1$ | 同时能用 $\Sigma^0_1$ 公式和 $\Pi^0_1$ 公式定义的 | 第 28 章 |
| $\mathrm{RCA}_0$ | 二阶算术的基础系统 | 第 28 章 |
| $\mathrm{WKL}_0$ | $\mathrm{RCA}_0$ 加上弱 Kőnig 引理 | 第 28 章 |
| $\mathrm{ACA}_0$ | 基本公理、归纳公理和算术概括 | 第 28 章 |
| $\mathrm{ATR}_0$ | $\mathrm{ACA}_0$ 加上算术超限递归 | 第 28 章 |
| $\Pi^1_1\text{-}\mathrm{CA}_0$ | 基本公理、归纳公理和 $\Pi^1_1$ 公式的概括 | 第 28 章 |
| $\Sigma^1_k\text{-}\mathrm{AC}_0$ | $\mathrm{ACA}_0$ 加上 $\Sigma^1_k$ 选择模式 | 第 28 章 |
| $\Delta^1_2\text{-}\mathrm{CA}_0$ | $\mathrm{RCA}_0$ 加上 $\Delta^1_2$ 概括 | 第 28 章 |
| $f\le_{\mathrm{W}}g$ | 问题 $f$ 可以 Weihrauch 归约到问题 $g$ | 第 28 章 |
| $\mathrm{LPO}$ | 判断自然数序列中有没有 $0$ 的问题 | 第 28 章 |
| $\mathrm{LLPO}$ | 指出偶数位或奇数位上全为 $0$ 的问题 | 第 28 章 |
| $\mathrm{C}_{\mathbb{N}}$ | 离散选择：求 $\mathbb{N}$ 的非空子集的一个元素 | 第 28 章 |
| $\mathrm{C}_{\mathrm{I}}$ | 区间选择：求 $[0,1]$ 的非空闭区间中一点 | 第 28 章 |
| $\mathrm{C}_{\mathrm{K}}$ | 紧选择：求 $[0,1]$ 的非空紧子集中一点 | 第 28 章 |
| $f<_{\mathrm{W}}g$ | $f\le_{\mathrm{W}}g$，而 $g$ 不能归约到 $f$ | 第 28 章 |

- $(Z)_n$：$J$ 是例 0.5.2 的配对函数。
- $\mathrm{Z}_2$：基本公理、归纳公理和不受限制的概括模式。
- $\mathrm{REC}$：它是 $\mathrm{RCA}_0$ 的最小 ω 模型。
- $\Delta^0_1$：$\Delta^0_1$ 概括说这样定义的集合存在。
- $\mathrm{RCA}_0$：基本公理、$\Sigma^0_1$ 归纳和 $\Delta^0_1$ 概括。
- $\mathrm{LPO}$：有则答 $0$，否则答 $1$。
- $\mathrm{LLPO}$：实例是至多一项不为 $0$ 的序列；偶数位上全为 $0$ 时 $0$ 是解，奇数位上全为 $0$ 时 $1$ 是解。
- $\mathrm{C}_{\mathbb{N}}$：$\mathrm{C}_{\mathbb{N}}$、$\mathrm{C}_{\mathrm{I}}$ 和 $\mathrm{C}_{\mathrm{K}}$ 的实例由名字给出，名字只说明哪些点不在集合中。

### 类型论

| 记号 | 含义 | 引入处 |
| --- | --- | --- |
| $a:A$ | $a$ 是类型 $A$ 的项 | 第 31 章 |
| $\mathsf{1}$ | 恰有一个项 $\star$ 的类型 | 第 31 章 |
| $\mathsf{0}$ | 没有项的类型；按命题即类型，是假 | 第 31 章 |
| $\mathsf{2}$ | 恰有两个项 $0_{\mathsf{2}}$、$1_{\mathsf{2}}$ 的类型 | 第 31 章 |
| $A\to B$ | 函数类型；按命题即类型，是 $A$ 蕴含 $B$ | 第 31 章 |
| $\lambda x.\,t$ | 类型论中把 $x$ 送到 $t$ 的函数 | 第 31 章 |
| $A+B$ | 类型的和：$A$ 的项或 $B$ 的项，带来源标记 | 第 31 章 |
| $\prod_{x:A}B(x)$ | 依赖积 | 第 31 章 |
| $\sum_{x:A}B(x)$ | 依赖和，项是 $(a,b)$，其中 $b:B(a)$ | 第 31 章 |
| $\mathrm{pr}_1$ | 依赖和的第一投影；第二投影是 $\mathrm{pr}_2$ | 第 31 章 |
| $a=_A b$ | 类型 $A$ 的项 $a$ 与 $b$ 的相等类型 | 第 31 章 |
| $\mathrm{refl}_a$ | $a=_A a$ 的项：$a$ 与自己相等的证明 | 第 31 章 |
| $\mathrm{ac}$ | 类型论选择公理的证明项 | 第 31 章 |
| $\lVert A\rVert_{-1}$ | 类型 $A$ 的命题截断 | 第 31 章 |
| $\mathrm{tr}(a)$ | $a:A$ 在 $\lVert A\rVert_{-1}$ 中给出的项 | 第 31 章 |

- $\prod_{x:A}B(x)$：按命题即类型，它说对每个 $x:A$ 都有 $B(x)$。
- $\sum_{x:A}B(x)$：按命题即类型，它是带见证的存在。
- $\mathrm{ac}$：$\mathrm{ac}=\lambda g.\,(\lambda x.\,\mathrm{pr}_1(g(x)),\ \lambda x.\,\mathrm{pr}_2(g(x)))$。
- $\lVert A\rVert_{-1}$：它只记得 $A$ 有没有项。文献中常省去下标，写作 $\lVert A\rVert$；本书保留下标，因为双竖线表示范数。

### 范畴与 topos

| 记号 | 含义 | 引入处 |
| --- | --- | --- |
| $\mathrm{Hom}_{\mathcal{C}}(A,B)$ | 范畴 $\mathcal{C}$ 中从 $A$ 到 $B$ 的全体态射 | 第 32 章 |
| $\mathbf{Set}$ | 集合范畴：对象是集合，态射是函数 | 第 32 章 |
| $G\text{-}\mathbf{Set}$ | $G$-集合与保持作用的函数组成的范畴 | 第 32 章 |
| $\mathrm{Id}_{\mathcal{C}}$ | 范畴 $\mathcal{C}$ 上的恒等函子 | 第 32 章 |
| $\mathrm{ETCS}$ | Lawvere 的集合范畴的初等理论 | 第 32 章 |
| $\top\colon 1\to\Omega$ | 子对象分类子 $\Omega$ 及其态射 $\top$ | 第 32 章 |
| $q^A$ | 态射 $q\colon Y\to X$ 诱导的 $Y^A\to X^A$ | 第 32 章 |
| $\mathrm{NBG}$ | von Neumann–Bernays–Gödel 类理论 | 第 32 章 |

- $\top\colon 1\to\Omega$：$1$ 是终对象。
- $q^A$：在 topos 中；在集合范畴中 $q^A$ 把 $\varphi$ 送到 $q\circ\varphi$。
- $\mathrm{NBG}$：含大小限制公理。

### 无点拓扑

| 记号 | 含义 | 引入处 |
| --- | --- | --- |
| $\bigvee S$ | 完备格中子集 $S$ 的上确界 | 第 33 章 |
| $\mathcal{O}(X)$ | 拓扑空间 $X$ 的开集组成的框架 | 第 33 章 |
| $\mathbf{2}$ | 两元素的框架 $\{0,1\}$ | 第 33 章 |
| $\mathrm{pt}(X)$ | locale $X$ 的全体点 | 第 33 章 |
| $\mathcal{N}_x$ | 包含点 $x$ 的全体开集 | 第 33 章 |
| $\mathrm{RO}(\mathbb{R})$ | 实数轴的全体正则开集组成的框架 | 第 33 章 |
| $\langle G\mid R\rangle$ | 由生成元 $G$ 和关系 $R$ 给出的框架 | 第 33 章 |
| $\iota_i(u)$ | 第 $i$ 个因子的开集 $u$ 对应的生成元 | 第 33 章 |
| $\bigoplus_{i\in I}\mathcal{O}(X_i)$ | locale 族 $(X_i)$ 的乘积的框架 | 第 33 章 |
| $\operatorname{Idl}(B)$ | 布尔代数 $B$ 的全体理想组成的框架 | 第 33 章 |
| ${\downarrow}b$ | 不大于 $b$ 的全体元素组成的理想 | 第 33 章 |
| $b\Subset a$ | 有 $c$ 使 $b\wedge c=0$ 且 $c\vee a=1$ | 第 33 章 |
| $C(X)$ | 紧 Hausdorff 空间 $X$ 上的复值连续函数 | 第 33 章 |
| $\Sigma_A$ | 交换 $C^*$-代数 $A$ 的谱，一个紧 locale | 第 33 章 |
| $[\lambda y<q]$ | $\mathbf{Fn}(E)$ 的生成元 | 第 33 章 |
| $\mathbf{Fn}(E)$ | 实赋范空间 $E$ 的对偶空间单位球的框架 | 第 33 章 |

- $\mathcal{O}(X)$：按包含关系排列；$X$ 是 locale 时指 $X$ 的框架。
- $\mathrm{pt}(X)$：点是框架的完全素滤子。
- $\mathcal{N}_x$：它是开集框架的完全素滤子。
- $\iota_i(u)$：在乘积 locale 的框架中。
- $\operatorname{Idl}(B)$：这里允许理想等于 $B$。
- $b\Subset a$：在开集框架中，即 $b$ 的闭包包含于 $a$。
- $C(X)$：它们组成交换 $C^*$-代数。
- $[\lambda y<q]$：读作泛函在 $y$ 处的值小于 $q$。
- $\mathbf{Fn}(E)$：由生成元 $[\lambda y<q]$ 给出，是单位球的无点描述；粗体与第 18 章的 $\operatorname{Fn}(I,2)$ 区分。

### 新基础系统与正集合论

| 记号 | 含义 | 引入处 |
| --- | --- | --- |
| $\mathrm{TST}$ | 简单类型论 | 第 34 章 |
| $\tau(x)$ | 变元 $x$ 的层次 | 第 34 章 |
| $\mathrm{NF}$ | Quine 的新基础系统 | 第 34 章 |
| $\mathcal{P}_1(A)$ | $A$ 的全体单元素子集组成的集合 | 第 34 章 |
| $\mathrm{T}(\kappa)$ | NF 中的运算 $\mathrm{T}$ | 第 34 章 |
| $\mathrm{NFU}$ | 允许原子的新基础系统 | 第 34 章 |
| $\mathrm{T}[s]$ | 把数列 $s$ 逐项作用 $\mathrm{T}$ 所得的数列 | 第 34 章 |
| $\mathrm{GPK}^+_\infty$ | Esser 的正集合论 | 第 34 章 |

- $\mathrm{TST}$：变元分层，属于关系只从一层指向上一层。
- $\tau(x)$：简单类型论中变元带的层次，或分层公式的层次函数在 $x$ 处的值。
- $\mathrm{NF}$：外延公理加分层概括模式。
- $\mathrm{T}(\kappa)$：$\mathrm{T}(\lvert A\rvert)=\lvert\mathcal{P}_1(A)\rvert$。
- $\mathrm{T}[s]$：Specker 定理的证明中所用，Holmes 的记号。
- $\mathrm{GPK}^+_\infty$：外延公理、广义正概括模式、闭包公理和无穷公理。
