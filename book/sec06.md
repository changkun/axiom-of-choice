# 第 0.6 节 后面各章用到的其他学科背景

在方格纸上从一个格点走到另一个格点，可以说"向右 3 格，向上 2 格"，向左、向下用负数表示。"向右 1 格"和"向上 1 格"两种步子组合出每一种走法，而且组合的方式只有一种。换成"向右 1 格"和"向右上斜走 1 格"，仍然如此。例如"向右 3 格，向上 2 格"就是斜走 2 次，再向右 1 次。这样一组步子，线性代数称为基。

后面各章还要用到线性代数、抽象代数、点集拓扑、测度论、泛函分析和可计算性理论中的一些概念。本节给出它们的定义和常用的事实，每个概念配一个小例子，不展开各自的理论。其中几个事实，教科书常常不加说明地使用，其实要用到第 1 章的选择公理或者它的弱形式（第 7 章）。对每个这样的事实，本节指出要用哪一条原理，以及哪一章讨论它。本节的定理除一个以外都在 ZF 中证明。

## 线性代数

步子可以相加，也可以乘以数。先说明"数"可以取哪些集合。

::: {.definition label="定义 0.6.1" title="域"}
设集合 $K$ 上有加法 $+$、乘法 $\cdot$ 和两个不同的元素 $0$、$1$。如果满足下面几条，就称它为**域**（field）：加法和乘法都满足交换律和结合律，乘法对加法满足分配律；每个 $x\in K$ 满足 $x+0=x$ 和 $x\cdot 1=x$；每个 $x$ 有 $y$ 使 $x+y=0$；每个 $x\neq 0$ 有 $y$ 使 $x\cdot y=1$，这个 $y$ 记作 $x^{-1}$。
:::

按第 0.4 节列出的运算律和倒数，$\mathbb{Q}$、$\mathbb{R}$、$\mathbb{C}$ 都是域。$\mathbb{Z}$ 不是域，因为没有整数 $y$ 使 $2y=1$。

::: {.definition label="定义 0.6.2" title="向量空间"}
设 $K$ 是域，集合 $V$ 上有加法 $(u,v)\mapsto u+v$ 和数乘 $(a,v)\mapsto av$（$a\in K$，$u,v\in V$）。如果满足下面几条，就称 $V$ 是 $K$ 上的**向量空间**（vector space），它的元素称为向量：加法满足交换律和结合律；有 $0\in V$ 使每个 $v$ 满足 $v+0=v$，每个 $v$ 有 $w$ 使 $v+w=0$；$(ab)v=a(bv)$，$1v=v$，$a(u+v)=au+av$，$(a+b)v=av+bv$。
:::

设 $V$ 是 $K$ 上的向量空间。形如 $a_1v_1+\dots+a_nv_n$ 的向量（$a_i\in K$，$v_i\in V$，$n=0$ 时是 $0$）称为 $v_1,\dots,v_n$ 的**线性组合**（linear combination）。$S\subseteq V$ 中有限多个向量的全部线性组合组成的集合称为 $S$ **张成**（span）的集合；它等于 $V$ 时说 $S$ 张成 $V$。含有 $0$、对加法和数乘封闭的子集称为**子空间**（subspace），$S$ 张成的集合是包含 $S$ 的最小子空间。如果对 $S$ 中任意有限多个互不相同的向量 $v_1,\dots,v_n$，由 $a_1v_1+\dots+a_nv_n=0$ 只能得到 $a_1=\dots=a_n=0$，就称 $S$ **线性无关**（linearly independent），否则称它线性相关。线性无关并且张成 $V$ 的子集称为 $V$ 的**基**（basis）。每个向量都是基中有限多个向量的线性组合。不计系数为 $0$ 的项，写法只有一种，否则两种写法相减与线性无关矛盾。

::: {.example label="例 0.6.1" title="平面、多项式和实数"}
分量属于 $K$ 的 $n$ 元组组成的 $K^n$，按分量相加、数乘，是 $K$ 上的向量空间。$\mathbb{R}^2$ 中 $e_1=(1,0)$、$e_2=(0,1)$ 组成基，$(3,2)=3e_1+2e_2$ 就是开头的"向右 3 格，向上 2 格"。$\{(1,0),(1,1)\}$ 也是基：$(x,y)=(x-y)(1,0)+y(1,1)$，并且 $a(1,0)+b(1,1)=(a+b,b)=0$ 推出 $a=b=0$。$\{(1,0),(1,1),(0,1)\}$ 张成 $\mathbb{R}^2$，却线性相关，因为 $(1,0)-(1,1)+(0,1)=0$。

系数属于 $K$ 的多项式全体是 $K$ 上的向量空间，$1,x,x^2,\dots$ 组成基。$\mathbb{R}$ 是 $\mathbb{Q}$ 上的向量空间，数乘就是有理数乘实数。$\{1,\sqrt{2}\}$ 在其中线性无关：如果 $a+b\sqrt{2}=0$ 并且 $b\neq 0$，那么 $\sqrt{2}=-a/b$ 是有理数，与例 0.4.7 矛盾；所以 $b=0$，再得 $a=0$。
:::

有限多个向量张成一个空间时，从中就能选出一组基：去掉多余的向量，直到一个也不能再去掉。

::: {.theorem label="定理 0.6.1" title="有限集张成的向量空间有基〔ZF〕"}
设 $V$ 是域 $K$ 上的向量空间，有限集 $S\subseteq V$ 张成 $V$。则 $S$ 有一个子集是 $V$ 的基。
:::

::: {.proof}
$S$ 的子集都是有限集（定理 0.5.5），其中张成 $V$ 的子集至少有 $S$ 本身。由定理 0.4.4，这些子集的元素个数有最小值。在张成 $V$ 的子集中取一个元素个数最小的，记作 $B$。设 $B$ 线性相关，即有互不相同的 $v_1,\dots,v_n\in B$ 和不全为 $0$ 的 $a_1,\dots,a_n$ 使 $a_1v_1+\dots+a_nv_n=0$，不妨设 $a_1\neq 0$。则 $v_1=-a_1^{-1}(a_2v_2+\dots+a_nv_n)$，所以 $B$ 中向量的线性组合都是 $B\setminus\{v_1\}$ 中向量的线性组合，$B\setminus\{v_1\}$ 也张成 $V$，元素却更少，矛盾。所以 $B$ 是基。证明只取了一个子集 $B$，这是第 1 章的存在量词消去，不用选择公理。
:::

去掉"有限"的条件，"每个向量空间都有基"与选择公理等价（第 6 章定理 6.8）。$\mathbb{R}$ 作为 $\mathbb{Q}$ 上的向量空间的基称为 Hamel 基，第 8 章讨论它。

## 抽象代数

整数的加法、非零有理数的乘法、一个集合到自身的双射的复合，都把两个元素合成一个元素，并且满足同样的几条规律。

::: {.definition label="定义 0.6.3" title="群"}
设集合 $G$ 上有运算 $(x,y)\mapsto xy$。如果运算满足结合律，有 $e\in G$ 使每个 $x$ 满足 $xe=ex=x$，并且每个 $x$ 有 $y$ 使 $xy=yx=e$，就称 $G$ 为**群**（group）。$e$ 称为单位元；由结合律，$y$ 由 $x$ 唯一确定，称为逆元，记作 $x^{-1}$。如果任意 $x$、$y$ 满足 $xy=yx$，就称 $G$ 为**阿贝尔群**（abelian group）。这时运算常写作加法，单位元写作 $0$，逆元写作 $-x$。
:::

含有 $e$、对运算和取逆元封闭的子集称为**子群**（subgroup）。设 $G$、$H$ 是群。满足 $f(xy)=f(x)f(y)$ 的函数 $f\colon G\to H$ 称为**同态**（homomorphism），是双射的同态称为**同构**（isomorphism），从 $G$ 到 $G$ 的同构称为 $G$ 的**自同构**（automorphism）。对环、域、向量空间等别的结构，保持全部运算的双射同样称为同构，从结构到自身的同构称为自同构。

::: {.example label="例 0.6.2" title="几个群"}
$(\mathbb{Z},+)$ 是阿贝尔群，偶数组成它的子群。$x\mapsto -x$ 是它的自同构；$x\mapsto 2x$ 是同态，不是满射，所以不是自同构。非零有理数在乘法下组成阿贝尔群。把 $a+bi$ 送到 $a-bi$ 的双射保持复数的加法和乘法，是域 $\mathbb{C}$ 的自同构。
:::

把字母 $a$、$b$ 和它们的反向 $a^{-1}$、$b^{-1}$ 排成有限长的串，例如 $ab^{-1}a$，规定相邻的 $aa^{-1}$、$a^{-1}a$、$bb^{-1}$、$b^{-1}b$ 可以消去。图 0.6.1 把这样的串画成一棵树：从中心出发，每走一步在末尾写一个字母，不走回头路。一般地，设 $X$ 是集合，对每个 $x\in X$ 添一个新符号 $x^{-1}$（例如取有序对 $(x,1)$ 和 $(x,-1)$ 代表 $x$ 和 $x^{-1}$）。由这些符号组成的有限序列称为字。不含相邻的 $xx^{-1}$ 或 $x^{-1}x$ 的字称为约化字。空序列称为空字，它也是约化字。两个约化字的乘积是把它们连写，再反复消去相邻的 $xx^{-1}$ 和 $x^{-1}x$，直到不能消去为止。

![图 0.6.1 字母 a、b 上的自由群的一部分。中心是空字。从一个点向右走一步，表示在字的末尾写 a，向左写 a 的反向，向上写 b，向下写 b 的反向。不走回头路，所以每个点上的字都是约化字。图中画出长度不超过 2 的十七个约化字，它们互不相同。](../figures/svg/sec06-free-group.svg)

::: {.theorem label="定理 0.6.2" title="自由群〔ZF〕"}
设 $X$ 是集合。

1. 每个字反复消去到不能再消去为止，不论按什么次序消去，得到的约化字都相同。$X$ 上的约化字全体连同上面的乘法组成群，单位元是空字。
2. 设 $G$ 是群，$g\colon X\to G$。恰有一个同态 $h$ 从这个群到 $G$，使每个 $x\in X$ 满足 $h(x)=g(x)$，这里 $x$ 看作只有一个字母的约化字。
:::

**证明思路。**第 1 条的前半对字的长度归纳。难点在于两次消去共用一个字母的情形，例如 $aa^{-1}a$ 中消去前两个或后两个字母，结果都是 $a$。有了前半，$(uv)w$ 和 $u(vw)$ 都是连写 $uvw$ 消去的结果，所以乘法满足结合律。$x_1\cdots x_n$ 的逆元是把字母倒序、各自换成反向得到的字。第 2 条中，$h$ 把约化字中的 $x$ 换成 $g(x)$，把 $x^{-1}$ 换成 $g(x)^{-1}$，再在 $G$ 中相乘。字是有限序列，消去是有限步的操作，证明不用选择公理。完整证明见文献注记。

这个群称为 $X$ 上的**自由群**（free group），记作 $F_X$。$X=\{a,b\}$ 时，$(ab)(b^{-1}a)=aa$；$ab$ 与 $ba$ 是不同的约化字，所以 $F_X$ 不是阿贝尔群。在定理 0.6.2 第 2 条中取 $G=(\mathbb{Z},+)$、$g(a)=1$、$g(b)=0$，得到一个同态 $h$，它把每个约化字送到其中 $a$ 的个数减去 $a^{-1}$ 的个数。第 11 章用这个群的分解证明 Hausdorff 悖论和 Banach–Tarski 定理，第 8 章讨论自由群的子群。

::: {.definition label="定义 0.6.4" title="环与理想"}
设集合 $R$ 上有加法、乘法和元素 $0$、$1$。如果 $R$ 在加法下是以 $0$ 为单位元的阿贝尔群，乘法满足结合律，$1x=x1=x$，并且 $x(y+z)=xy+xz$，$(y+z)x=yx+zx$，就称 $R$ 为**环**（ring）。乘法满足交换律的环称为**交换环**（commutative ring）。设 $R$ 是交换环，$R$ 的加法子群 $I$ 如果满足：$x\in I$、$r\in R$ 推出 $rx\in I$，就称为**理想**（ideal）。不等于 $R$ 的理想称为**真理想**（proper ideal）。不包含于任何别的真理想的真理想称为**极大理想**（maximal ideal）。真理想 $P$ 如果满足：$xy\in P$ 推出 $x\in P$ 或 $y\in P$，就称为**素理想**（prime ideal）。
:::

域就是 $0\neq 1$、每个非零元素都有乘法逆元的交换环。理想 $I$ 是真理想当且仅当 $1\notin I$，因为 $1\in I$ 时每个 $r=r\cdot 1$ 都属于 $I$。对 $a\in R$，$(a)=\{ra:r\in R\}$ 是理想。

::: {.example label="例 0.6.3" title="整数环的理想"}
在 $\mathbb{Z}$ 中，$(n)$ 由 $n$ 的倍数组成。$p$ 是素数时，$p\mid xy$ 推出 $p\mid x$ 或 $p\mid y$，所以 $(p)$ 是素理想。它也是极大理想。设理想 $J$ 真包含 $(p)$，取 $x\in J$ 不被 $p$ 整除。$x$ 与 $p$ 的最大公因数是 $1$，所以有整数 $r$、$s$ 使 $rx+sp=1$，于是 $1\in J$。$(0)$ 是素理想，因为两个非零整数的积不为零；它不是极大理想，因为它真包含于 $(2)$。$(6)$ 不是素理想：$2\cdot 3\in(6)$，而 $2$、$3$ 都不属于 $(6)$。

把例 0.3.4 的模 $3$ 换成模正整数 $n$，商集记作 $\mathbb{Z}/n$。按 $[x]+[y]=[x+y]$、$[x][y]=[xy]$ 运算，结果与代表元无关（理由与第 0.4 节相同），$\mathbb{Z}/n$ 是交换环。第 6 章例 6.11 的 $\mathbb{Z}/12$ 就是这样的环。$p$ 是素数、$[x]\neq[0]$ 时，上面的 $r$ 满足 $[r][x]=[1]$，所以 $\mathbb{Z}/p$ 是域。$[2][3]=[0]$，而域中两个非零元素的积不为零，所以 $\mathbb{Z}/6$ 不是域。
:::

在 $\mathbb{Z}$ 中，极大理想 $(p)$ 同时是素理想。在每个交换环中，极大理想都是素理想。

::: {.theorem label="定理 0.6.3" title="极大理想是素理想〔ZF〕"}
设 $R$ 是交换环，$M$ 是 $R$ 的极大理想。则 $M$ 是素理想。
:::

::: {.proof}
设 $ab\in M$，$a\notin M$。令 $J=\{m+ra:m\in M,\ r\in R\}$。$J$ 对加法、取相反数和乘以 $R$ 的元素封闭，是理想。它包含 $M$，又含有 $a$，所以真包含 $M$。由 $M$ 的极大性，$J$ 不是真理想，$1\in J$，即有 $m\in M$、$r\in R$ 使 $1=m+ra$。于是 $b=mb+r(ab)$，$mb$ 和 $r(ab)$ 都属于 $M$，所以 $b\in M$。
:::

"每个 $0\neq 1$ 的交换环都有极大理想"与选择公理等价（第 6 章定理 6.9）。"每个 $0\neq 1$ 的交换环都有素理想"与第 7 章的超滤子引理等价。$\mathbb{Z}$ 和 $\mathbb{Z}/12$ 的极大理想都能直接写出来，用不到这些原理。

设 $K$、$L$ 是域，$K\subseteq L$。如果 $K$ 的运算是 $L$ 的运算的限制，就称 $L$ 是 $K$ 的**扩域**（extension field）。$L$ 的元素如果是某个系数属于 $K$ 的非零多项式的根，就称为 $K$ 上的**代数元**（algebraic element）。如果系数属于 $L$ 的每个非常数多项式在 $L$ 中都有根，就称 $L$ 为**代数闭域**（algebraically closed field）。$K$ 的扩域 $L$ 如果是代数闭域，并且它的元素都是 $K$ 上的代数元，就称 $L$ 是 $K$ 的**代数闭包**（algebraic closure）。

::: {.example label="例 0.6.4" title="代数闭包"}
$x^2+1$ 在 $\mathbb{R}$ 中没有根，所以 $\mathbb{R}$ 不是代数闭域。代数基本定理说 $\mathbb{C}$ 是代数闭域。$a+bi$ 是实系数多项式 $(x-a)^2+b^2$ 的根，所以 $\mathbb{C}$ 是 $\mathbb{R}$ 的代数闭包。$\mathbb{C}$ 中 $\mathbb{Q}$ 上的代数元组成一个域，它是 $\mathbb{Q}$ 的代数闭包，$\sqrt{2}$ 和 $i$ 都属于它。
:::

每个域 $K$ 都有代数闭包，并且 $K$ 的任意两个代数闭包之间有一个同构，它把 $K$ 的每个元素送到自身。这两条都能由超滤子引理推出（第 7 章、第 8 章）。$\mathbb{Q}$ 这样的可数域，代数闭包可以逐个添加多项式的根构造出来（第 8 章）。

## 点集拓扑

说一个点"靠近"一个集合，不必量距离，只要知道哪些集合算作点周围的区域。在实数轴上，开区间 $(x-r,x+r)$ 就是 $x$ 周围的区域。

::: {.definition label="定义 0.6.5" title="拓扑空间"}
集合 $X$ 的子集族 $\tau$ 如果满足：$\varnothing,X\in\tau$；$\tau$ 的两个成员的交属于 $\tau$；$\mathcal{U}\subseteq\tau$ 推出 $\bigcup\mathcal{U}\in\tau$，就称为 $X$ 上的拓扑，$(X,\tau)$ 称为**拓扑空间**（topological space）。$\tau$ 的成员称为**开集**（open set），开集在 $X$ 中的补集称为**闭集**（closed set）。
:::

::: {.example label="例 0.6.5" title="三种拓扑"}
如果对每个 $x\in U$ 都有 $r>0$ 使开区间 $(x-r,x+r)\subseteq U$，就称 $U\subseteq\mathbb{R}$ 为开集，这是 $\mathbb{R}$ 上通常的拓扑。开区间是开集，闭区间是闭集，半开区间 $[0,1)$ 两者都不是。$X$ 的全体子集组成 $X$ 上的拓扑，称为**离散拓扑**（discrete topology）。第 6 章证明 Tychonoff 定理推出选择公理时，在 $Y=X\cup\{*\}$ 上用了只有三个开集的拓扑 $\{\varnothing,\{*\},Y\}$。
:::

设 $A\subseteq X$。包含 $A$ 的全体闭集的交是包含 $A$ 的最小闭集，称为 $A$ 的**闭包**（closure），记作 $\operatorname{cl}A$。包含于 $A$ 的全体开集的并是包含于 $A$ 的最大开集，称为 $A$ 的**内部**（interior），记作 $\operatorname{int}A$。取补集即知，$x\in\operatorname{cl}A$ 当且仅当每个含 $x$ 的开集都与 $A$ 相交。如果 $\operatorname{cl}A=X$，即每个非空开集都与 $A$ 相交，就说 $A$ 在 $X$ 中**稠密**（dense）。在 $\mathbb{R}$ 中，开区间 $(0,1)$ 的闭包是 $[0,1]$，$\operatorname{int}[0,1]$ 是开区间 $(0,1)$。任意两个不同的实数之间有有理数，所以 $\mathbb{Q}$ 稠密，而 $\operatorname{int}\mathbb{Q}=\varnothing$。

设 $X$、$Y$ 是拓扑空间。如果 $Y$ 的每个开集在 $f\colon X\to Y$ 下的原像都是开集，就称 $f$ 为**连续映射**（continuous map）。对从 $\mathbb{R}$ 到 $\mathbb{R}$ 的函数，这与通常的 $\varepsilon$-$\delta$ 定义等价。例如 $x\mapsto 2x$ 连续：开集 $U$ 的原像是 $\{y/2:y\in U\}$，仍是开集。如果任意两个不同的点 $x$、$y$ 分别属于两个不相交的开集，就称 $X$ 为 **Hausdorff 空间**（Hausdorff space）。$\mathbb{R}$ 是 Hausdorff 空间：取 $r=|x-y|/2$（$|x|$ 是第 0.4 节定义的绝对值），开区间 $(x-r,x+r)$ 与 $(y-r,y+r)$ 不相交。例 0.6.5 的 $Y$ 不是：含 $x\neq *$ 的开集只有 $Y$，它也含 $*$。

并集等于 $X$ 的一族开集称为 $X$ 的**开覆盖**（open cover）。如果 $X$ 的每个开覆盖中都有有限多个成员的并集已经是 $X$，就称 $X$ 为**紧空间**（compact space）。对 $Y\subseteq X$，形如 $U\cap Y$（$U$ 是 $X$ 的开集）的集合组成 $Y$ 上的拓扑，称为子空间拓扑。说 $Y$ 是紧的，指它在子空间拓扑下是紧空间。换句话说，$X$ 的一族开集只要并集包含 $Y$，其中就有有限多个的并集包含 $Y$。有限的拓扑空间都是紧的。开区间 $(0,1)$ 不是紧的：开区间 $(1/(n+2),1)$（$n\in\mathbb{N}$）组成它的开覆盖，其中有限多个的并集是某个开区间 $(1/(m+2),1)$，不含 $1/(m+2)$。

::: {.theorem label="定理 0.6.4" title="闭区间是紧的〔ZF〕"}
设 $a\le b$ 是实数。则闭区间 $[a,b]$ 在子空间拓扑下是紧空间。
:::

::: {.proof}
设 $\mathcal{U}$ 是一族 $\mathbb{R}$ 的开集，并集包含 $[a,b]$。令 $S$ 由这样的 $x\in[a,b]$ 组成：$\mathcal{U}$ 中有有限多个成员的并集包含 $[a,x]$。$a\in S$，$S$ 以 $b$ 为上界，由定理 0.4.6 令 $s=\sup S$，则 $a\le s\le b$。取 $U\in\mathcal{U}$ 使 $s\in U$，取 $r>0$ 使开区间 $(s-r,s+r)\subseteq U$。$s-r$ 不是 $S$ 的上界，取 $x\in S$ 使 $x>s-r$，再取 $\mathcal{U}$ 中并集包含 $[a,x]$ 的有限多个成员 $U_1,\dots,U_k$。对满足 $x\le y<s+r$ 的 $y\in[a,b]$，$[a,y]\subseteq U_1\cup\dots\cup U_k\cup U$，所以 $y\in S$。如果 $s<b$，取 $y=\min(b,s+r/2)$，得到 $S$ 中大于 $s$ 的元素，矛盾。所以 $s=b$，取 $y=b$ 即得结论。证明中 $U$、$r$、$x$、$U_1,\dots,U_k$ 各取一次，都是存在量词消去，不用选择公理。
:::

在紧空间 $X$ 中取一族闭集。如果其中任意有限多个的交都非空，那么全体的交也非空。否则它们的补集组成开覆盖，其中有限多个补集就覆盖了 $X$，对应的有限多个闭集的交是空集，矛盾。第 6 章证明 Tychonoff 定理推出选择公理时用的正是这一点。

设 $(X_i)_{i\in I}$ 是一族拓扑空间，$X=\prod_{i\in I}X_i$。对有限集 $J\subseteq I$ 和 $X_j$ 的开集 $U_j$（$j\in J$），集合 $\{x\in X:\text{每个 }j\in J\text{ 满足 }x(j)\in U_j\}$ 称为基本开集，它只限制有限多个坐标。如果 $G\subseteq X$ 的每个点都属于某个包含于 $G$ 的基本开集，就称 $G$ 为开集。这样得到的拓扑称为**乘积拓扑**（product topology）。每个投影 $x\mapsto x(i)$ 都连续，因为 $X_i$ 的开集 $U$ 的原像 $\{x:x(i)\in U\}$ 是基本开集。

::: {.example label="例 0.6.6" title="0-1 序列的空间"}
给 $\{0,1\}$ 离散拓扑，$\{0,1\}^{\mathbb{N}}$ 带乘积拓扑。对 $0$ 和 $1$ 组成的有限串 $s=s_0s_1\cdots s_{n-1}$，以 $s$ 开头的序列组成的集合记作 $N_s$。它是基本开集，例如 $N_{01}$ 由满足 $x(0)=0$、$x(1)=1$ 的序列组成。每个基本开集都是有限多个 $N_s$ 的并集，所以开集就是有限多个或无穷多个 $N_s$ 的并集。$\{0,1\}^{\mathbb{N}}$ 是紧的，这在 ZF 中就能证明。对任意多个紧空间断言同样结论的 Tychonoff 定理与选择公理等价（第 6 章定理 6.10）。
:::

## 度量空间与 Baire 纲

::: {.definition label="定义 0.6.6" title="度量空间"}
集合 $X$ 上的函数 $d\colon X\times X\to\mathbb{R}$ 如果满足：$d(x,y)\ge 0$，$d(x,y)=0$ 当且仅当 $x=y$，$d(x,y)=d(y,x)$，$d(x,z)\le d(x,y)+d(y,z)$，就称为度量，$(X,d)$ 称为**度量空间**（metric space）。$B(x,r)=\{y\in X:d(x,y)<r\}$ 称为开球。如果对 $U$ 的每个点 $x$ 都有 $r>0$ 使 $B(x,r)\subseteq U$，就称 $U$ 为开集。度量空间的拓扑性质都指这样得到的拓扑。
:::

开球是开集：$y\in B(x,r)$ 时，由三角不等式，$B(y,r-d(x,y))\subseteq B(x,r)$。

$X$ 中的序列 $(x_n)_{n\in\mathbb{N}}$ 即从 $\mathbb{N}$ 到 $X$ 的函数。如果对每个 $\varepsilon>0$ 有 $N$ 使 $n\ge N$ 时 $d(x_n,x)<\varepsilon$，就说序列**收敛**（converge）到 $x$。如果对每个 $\varepsilon>0$ 有 $N$ 使 $m,n\ge N$ 时 $d(x_m,x_n)<\varepsilon$，就称它为 Cauchy 序列。每个 Cauchy 序列都收敛的度量空间称为**完备度量空间**（complete metric space）。有可数的稠密子集的拓扑空间称为**可分**（separable）的。

::: {.example label="例 0.6.7" title="实数和 0-1 序列"}
$d(x,y)=|x-y|$ 给出例 0.6.5 中 $\mathbb{R}$ 的拓扑，开球就是开区间。$\mathbb{R}$ 完备，并且因为 $\mathbb{Q}$ 稠密而可分。$\mathbb{Q}$ 带同样的度量不完备：$\sqrt{2}$ 的十进制截断 $1,1.4,1.41,\dots$ 是 $\mathbb{Q}$ 中的 Cauchy 序列，在 $\mathbb{Q}$ 中没有极限。

在 $\{0,1\}^{\mathbb{N}}$ 上，令 $d(x,x)=0$；$x\neq y$ 时令 $d(x,y)=2^{-n}$，$n$ 是使 $x(n)\neq y(n)$ 的最小的自然数。这是度量，开球 $B(x,2^{-n})$ 恰好是 $N_s$，$s=x(0)x(1)\cdots x(n)$，所以它给出例 0.6.6 的乘积拓扑。一个 Cauchy 序列从某一项起前 $n$ 个坐标不再改变，逐个坐标取最后的值就得到它的极限，所以这个空间完备。只有有限多个坐标为 $1$ 的序列可数，并且每个 $N_s$ 都含有其中一个，所以它可分。
:::

在度量空间中，$A$ 中的序列的极限属于 $\operatorname{cl}A$。反过来，设 $x\in\operatorname{cl}A$，从每个 $A\cap B(x,2^{-n})$ 中取一个元素，就得到收敛到 $x$ 的序列。没有规则可循时，这要用第 7 章的可数选择公理。对全体度量空间，用序列刻画闭包与可数选择公理等价，用序列刻画连续映射也与它等价。（后者说的是序列连续：把第 2 章定义 2.1 中的实数换成度量空间的点。）对 $\mathbb{R}$ 的全体子集，用序列刻画闭包与 $\mathbb{R}$ 的子集族上的可数选择等价。另一方面，从 $\mathbb{R}$ 到 $\mathbb{R}$ 的函数连续当且仅当它序列连续。这在 ZF 中可以证明（第 2 章定理 2.5）。只看一点时情形不同。如果 $\mathbb{R}$ 有 Dedekind 有限（第 2 章定义 2.2）的无穷子集，就有一个函数在某一点序列连续，在这一点却不连续。第 20 章讨论这种情形（定理 20.12）。

如果 $\operatorname{int}\operatorname{cl}A=\varnothing$，就说 $A$ **无处稠密**（nowhere dense）。如果有一列无处稠密的集合 $(A_n)_{n\in\mathbb{N}}$ 使 $A=\bigcup_{n\in\mathbb{N}}A_n$，就称 $A$ 为**贫集**（meager set）。在 $\mathbb{R}$ 中，单元素集和 $\mathbb{Z}$ 都无处稠密。$\mathbb{Q}$ 稠密，却是贫集：取例 0.5.2 中从 $\mathbb{N}$ 到 $\mathbb{Q}$ 的双射 $e$，则 $\mathbb{Q}=\bigcup_{n}\{e(n)\}$。同样，$\mathbb{R}$ 的每个可数子集都是贫集。完备度量空间会不会是贫集？下面的命题称为 **Baire 纲定理**（Baire category theorem）：在每个完备度量空间中，可数多个稠密开集的交是稠密的。

::: {.theorem label="定理 0.6.5" title="可分完备度量空间的 Baire 纲定理〔ZF〕"}
设 $(X,d)$ 是可分的完备度量空间，$(U_n)_{n\in\mathbb{N}}$ 是一列稠密开集。则 $\bigcap_{n\in\mathbb{N}}U_n$ 是稠密的。
:::

::: {.proof}
设 $V$ 是非空开集，要证 $V$ 与 $\bigcap_nU_n$ 相交。取可数的稠密子集 $D$。它与 $V$ 相交，所以非空，由定理 0.5.5 取满射 $e\colon\mathbb{N}\to D$。由例 0.5.2，$\mathbb{N}\times\mathbb{Q}$ 与 $\mathbb{N}$ 等势。取定一个双射，按它把满足 $r>0$ 的 $(k,r)\in\mathbb{N}\times\mathbb{Q}$ 排成一列，其中 $(k,r)$ 代表闭球 $K(k,r)=\{y:d(e(k),y)\le r\}$。

对非空开集 $W$ 和自然数 $n$，有 $(k,r)$ 使 $r<2^{-n}$ 并且 $K(k,r)\subseteq W\cap U_n$。理由如下。$U_n$ 稠密，所以可以取 $y\in W\cap U_n$ 和 $t>0$ 使 $B(y,t)\subseteq W\cap U_n$。再取 $k$ 使 $d(e(k),y)<t/3$，取有理数 $r$ 使 $0<r<\min(t/3,2^{-n})$，则 $K(k,r)\subseteq B(y,t)$。令 $g(n,W)$ 为满足条件的 $(k,r)$ 中排在最前的一个。由递归定理（像定理 0.5.9 的证明那样带上步数），有一列 $(k_n,r_n)$，满足 $(k_0,r_0)=g(0,V)$，$(k_{n+1},r_{n+1})=g\bigl(n+1,B(e(k_n),r_n)\bigr)$。于是 $K(k_0,r_0)\subseteq V\cap U_0$，$K(k_{n+1},r_{n+1})\subseteq K(k_n,r_n)\cap U_{n+1}$。

令 $c_n=e(k_n)$。$m\ge n$ 时 $c_m\in K(k_n,r_n)$，$d(c_m,c_n)\le r_n<2^{-n}$，所以 $(c_n)$ 是 Cauchy 序列，收敛到某个 $x$。由 $d(c_n,x)\le r_n+d(c_m,x)$，令 $m$ 增大得 $d(c_n,x)\le r_n$，即 $x\in K(k_n,r_n)\subseteq U_n$。又 $x\in K(k_0,r_0)\subseteq V$。证明只取定了 $D$、$e$ 和一个双射，以后每一步取排在最前的闭球，不用选择公理。
:::

于是非空的可分完备度量空间 $X$ 不是贫集。如果 $X=\bigcup_nA_n$，每个 $A_n$ 都无处稠密，那么 $X\setminus\operatorname{cl}A_n$ 是一列稠密开集，交集却是空集，矛盾。特别地，$\mathbb{R}$ 不是贫集，因而不可数。没有可分的条件时，证明的每一步要从一个开球中取一个点，没有规则可循。在 ZF 中，Baire 纲定理与第 7 章的依赖选择公理等价。

如果有开集 $U$ 使 $(A\setminus U)\cup(U\setminus A)$ 是贫集，就说 $A$ 有 **Baire 性质**（Baire property）。开集显然有 Baire 性质。闭集 $F$ 也有。取 $U=\operatorname{int}F\subseteq F$，要看的集合就是 $F\setminus U$，它是闭集。它包含的开集都包含于 $\operatorname{int}F$，即包含于 $U$，所以是空集。因此它的内部为空，它无处稠密。第 10、11、22、24 章讨论有 Baire 性质的集合。

如果拓扑空间 $X$ 可分，并且有一个完备的度量给出它的拓扑，就称 $X$ 为**波兰空间**（Polish space）。$\mathbb{R}$、闭区间 $[0,1]$ 和 $\{0,1\}^{\mathbb{N}}$ 都是波兰空间。设 $x\in A\subseteq X$。如果有开集 $U$ 使 $U\cap A=\{x\}$，就称 $x$ 为 $A$ 的**孤立点**（isolated point）。没有孤立点的闭集称为**完全集**（perfect set）。$[0,1]$ 是完全集；$\{0\}\cup\{1/(n+1):n\in\mathbb{N}\}$ 是闭集，$1$ 却是它的孤立点；$\mathbb{Q}$ 没有孤立点，但不是闭集。第 24 章的完全集性质用到这个概念。

从 $C_0=[0,1]$ 开始，把 $C_n$ 的每个闭区间三等分，去掉中间的开区间，得到 $C_{n+1}$。图 0.6.2 画出 $C_0$ 到 $C_3$。$C_n$ 由 $2^n$ 个长度为 $3^{-n}$ 的闭区间组成。$C=\bigcap_{n\in\mathbb{N}}C_n$ 称为 **Cantor 集**（Cantor set）。

![图 0.6.2 Cantor 集的前几步。最上面一行是从 0 到 1 的闭区间 C0。往下每一行把上一行的每个闭区间三等分，去掉中间的开区间，依次得到 C1、C2、C3。C1 和 C2 的每个区间下面写着标记它的 0-1 串：每一步取左边的三分之一记 0，取右边的记 1。C3 由八个闭区间组成，总长是 8/27。](../figures/svg/sec06-cantor.svg)

::: {.example label="例 0.6.8" title="Cantor 集"}
按图中的标记，一个 0-1 序列 $x$ 确定一列套在一起的区间，第 $n$ 个的左端是 $\sum_{k<n,\ x(k)=1}2\cdot 3^{-(k+1)}$。令 $A=\{k:x(k)=1\}$，这些左端就是定理 0.5.9 证明中的 $s_A(n)$，区间的交恰好是一个点 $x_A$。反过来，$C$ 的每个点在每个 $C_n$ 中恰好属于一个区间，由此确定一个 0-1 序列。所以 $C=\{x_A:A\subseteq\mathbb{N}\}$，由定理 0.5.9 的证明，$C$ 与 $\mathcal{P}(\mathbb{N})$ 等势，从而与 $\mathbb{R}$ 等势。

$C$ 是闭集的交，所以是闭集。$C\subseteq C_n$，而 $C_n$ 不含长度超过 $3^{-n}$ 的区间，所以 $C$ 的内部为空，$C$ 无处稠密。$C$ 没有孤立点。$C_n$ 中含 $x\in C$ 的那个区间，两端都属于 $C$，至少有一端不等于 $x$。$n$ 增大时，这个区间可以任意短。所以 $C$ 是完全集。
:::

## 测度论

区间的长度、图形的面积、事件的概率，都给集合赋予一个非负的数，并且不相交的部分相加。测度论问：可以给哪些集合赋值，可数多个不相交的部分能不能相加。

::: {.definition label="定义 0.6.7" title="σ-代数与测度"}
设 $X$ 是集合。$X$ 的子集族 $\Sigma$ 如果满足：$\varnothing\in\Sigma$；$E\in\Sigma$ 推出 $X\setminus E\in\Sigma$；$\Sigma$ 中每一列集合 $(E_n)_{n\in\mathbb{N}}$ 的并集属于 $\Sigma$，就称为 $X$ 上的 **σ-代数**（σ-algebra），它的成员称为**可测集**（measurable set）。函数 $\mu\colon\Sigma\to[0,\infty]$ 如果满足 $\mu(\varnothing)=0$，并且对 $\Sigma$ 中每一列两两不相交的集合 $(E_n)_{n\in\mathbb{N}}$ 都有
$$
\mu\Bigl(\bigcup_{n\in\mathbb{N}}E_n\Bigr)=\sum_{n=0}^{\infty}\mu(E_n),
$$
就称为**测度**（measure），这个等式称为**可数可加性**（countable additivity）。$\mu(X)=1$ 的测度称为**概率测度**（probability measure）。
:::

这里 $[0,\infty]$ 是非负实数再加上一个比它们都大的元素 $\infty$。非负项级数的和是部分和的上确界。部分和没有上界或者某一项是 $\infty$ 时，和是 $\infty$。如果只要求两个不相交的成员满足 $\mu(E\cup F)=\mu(E)+\mu(F)$，就说 $\mu$ 有**有限可加性**（finite additivity）。可数可加性推出有限可加性，取 $E_0=E$、$E_1=F$，其余 $E_n=\varnothing$ 即可。第 11 章讨论定义在全体子集上、只有有限可加性的函数。如果一个集合包含于某个 $E\in\Sigma$，而 $\mu(E)=0$，就称它为**零测集**（null set）。

::: {.example label="例 0.6.9" title="一个概率测度"}
$\mathcal{P}(X)$ 是 σ-代数。取 $a\in X$，在 $a\in E$ 时令 $\mu(E)=1$，否则令 $\mu(E)=0$。一列两两不相交的集合中至多一个含 $a$，所以 $\mu$ 可数可加，它是概率测度。
:::

设 $X$ 是拓扑空间。包含全部开集的 σ-代数至少有 $\mathcal{P}(X)$。它们的交仍是 σ-代数，即包含全部开集的最小 σ-代数。它的成员称为 **Borel 集**（Borel set）。开集和闭集都是 Borel 集。在 $\mathbb{R}$ 中单元素集是闭集，所以 $\mathbb{Q}=\bigcup_n\{e(n)\}$ 和它的补集无理数集都是 Borel 集。

一般地，函数 $\theta\colon\mathcal{P}(X)\to[0,\infty]$ 如果满足 $\theta(\varnothing)=0$，$A\subseteq B$ 推出 $\theta(A)\le\theta(B)$，并且对每一列子集 $(A_n)_{n\in\mathbb{N}}$ 都有 $\theta(\bigcup_nA_n)\le\sum_n\theta(A_n)$，就称为**外测度**（outer measure）。对 $A\subseteq\mathbb{R}$，令 $m^*(A)$ 为和 $\sum_{n=0}^{\infty}(b_n-a_n)$ 的下确界（最大的下界），其中半开区间 $[a_n,b_n)$（$a_n\le b_n$）组成的序列的并集包含 $A$。$m^*(A)$ 称为 $A$ 的 Lebesgue 外测度。如果每个 $Y\subseteq\mathbb{R}$ 都满足 $m^*(Y)=m^*(Y\cap A)+m^*(Y\setminus A)$，就称 $A$ 为 Lebesgue 可测集；这时 $m^*(A)$ 记作 $m(A)$，称为 $A$ 的 **Lebesgue 测度**（Lebesgue measure）。对 $A\subseteq\mathbb{R}$ 和实数 $x$，记 $A+x=\{a+x:a\in A\}$。如果 $\mu$ 的定义域中的每个 $A$ 和每个实数 $x$ 都满足：$A+x$ 也在定义域中，并且 $\mu(A+x)=\mu(A)$，就说 $\mu$ 有**平移不变性**（translation invariance）。

::: {.theorem label="定理 0.6.6" title="Lebesgue 外测度的初等性质〔ZF〕"}
1. $m^*(\varnothing)=0$；$A\subseteq B$ 推出 $m^*(A)\le m^*(B)$；$m^*(A\cup B)\le m^*(A)+m^*(B)$。
2. 每个 $A\subseteq\mathbb{R}$ 和实数 $x$ 满足 $m^*(A+x)=m^*(A)$。
3. $\mathbb{R}$ 的可数子集的外测度是 $0$。
4. $a\le b$ 时 $m^*([a,b))=m^*([a,b])=b-a$。
5. $m^*(A)=0$ 的集合 $A$ 是 Lebesgue 可测集。
:::

::: {.proof}
(1) 各项都是 $[0,0)$ 的区间序列覆盖空集。覆盖 $B$ 的区间序列也覆盖 $A$。再看最后一个不等式。$m^*(A)$ 或 $m^*(B)$ 是 $\infty$ 时无须证明。否则设 $\varepsilon>0$，取一列覆盖 $A$ 的区间，总长不超过 $m^*(A)+\varepsilon$，再取一列覆盖 $B$ 的区间，总长不超过 $m^*(B)+\varepsilon$。把两列交错排成一列，它覆盖 $A\cup B$，总长不超过 $m^*(A)+m^*(B)+2\varepsilon$。(2) 区间序列平移 $x$ 后总长不变。(3) 设 $A$ 非空可数，由定理 0.5.5 取满射 $e\colon\mathbb{N}\to A$，区间 $[e(n),e(n)+\varepsilon 2^{-n-1})$ 覆盖 $A$，总长是 $\varepsilon$。(4) 先证 $\le$：$[a,b)$ 由它自己覆盖，$[a,b]$ 由 $[a,b+\varepsilon)$ 覆盖。再证 $\ge$，先看 $[a,b]$。把覆盖它的半开区间稍向左延长成开区间，由定理 0.6.4 化为有限覆盖，再对区间的个数归纳。这一常规的验证从略，见文献注记。$[a,b]$ 是 $[a,b)$ 与 $\{b\}$ 的并集，由 (1) 和 (3)，$m^*([a,b])\le m^*([a,b))$，所以 $\ge$ 对 $[a,b)$ 也成立。(5) 设 $Y\subseteq\mathbb{R}$。由 (1)，$m^*(Y\cap A)+m^*(Y\setminus A)\le 0+m^*(Y)\le m^*(Y\cap A)+m^*(Y\setminus A)$。证明中每次只取有限多个对象。
:::

例如 $C\subseteq C_n$，$C_n$ 是 $2^n$ 个长度为 $3^{-n}$ 的闭区间的并。由第 1、4 条，$m^*(C)\le(2/3)^n$ 对每个 $n$ 成立，所以 $m^*(C)=0$。由定理 0.6.6 第 5 条，Cantor 集 $C$ 是 Lebesgue 可测集，$m(C)=0$，它却与 $\mathbb{R}$ 等势。

在 Lebesgue 可测集上，$m$ 可数可加。证明要为无穷多个集合各取一列覆盖它的区间，所以用到选择。

::: {.theorem label="定理 0.6.7" title="Lebesgue 测度〔可数选择〕"}
1. $m^*$ 是 $\mathbb{R}$ 上的外测度。
2. Lebesgue 可测集组成 $\mathbb{R}$ 上的 σ-代数，它包含全部 Borel 集；$m$ 是这个 σ-代数上的测度。
3. $E$ 是 Lebesgue 可测集时，$E+x$ 也是，并且 $m(E+x)=m(E)$。
:::

**证明思路。**第 1 条：给定 $(A_n)_{n\in\mathbb{N}}$ 和 $\varepsilon>0$，对每个 $n$ 取一列覆盖 $A_n$ 的半开区间，总长不超过 $m^*(A_n)+\varepsilon 2^{-n-1}$。再用 $\mathbb{N}\times\mathbb{N}$ 到 $\mathbb{N}$ 的双射（例 0.5.2）把可数多列排成一列。选择用在取区间序列的时候：对每个 $n$ 都有这样的区间序列，却没有规则指定取哪一列。这是第 7 章的可数选择公理。第 2 条是 Carathéodory 的方法。只用外测度的三条性质就能证明两件事：满足 Lebesgue 可测集定义中那个等式的集合组成 σ-代数，并且 $m^*$ 在其上可数可加。再验证每个半直线 $\{y:y<c\}$ 可测。由此每个开集可测，因为开集是两端为有理数的可数多个开区间的并。这一部分不再用选择。第 3 条由定理 0.6.6 第 2 条得到。完整证明见文献注记。

没有可数选择时，这个定理可以不成立。第 19 章给出 ZF 的一个模型，其中 $\mathbb{R}$ 是一列可数集 $(A_n)_{n\in\mathbb{N}}$ 的并集。在这个模型中，令 $B_n=A_n\setminus\bigcup_{k<n}A_k$。它们两两不相交，都是可数集，并集是 $\mathbb{R}$。由定理 0.6.6，它们的外测度都是 $0$，都是 Lebesgue 可测集。如果 $m$ 可数可加，就有 $m(\mathbb{R})=0$，与 $m^*([0,1))=1$ 矛盾。同样，每个 $A_n$ 是贫集，而由定理 0.6.5，$\mathbb{R}$ 不是贫集。所以在这个模型中，可数多个贫集的并集不一定是贫集。有可数选择公理时，它一定是贫集：为每个贫集取一列无处稠密的集合，再把它们全部排成一列。假设 ZF 相容，下面两条都不能在 ZF 中证明：$m$ 可数可加；可数多个贫集的并集是贫集。第 10 章用选择公理构造 Lebesgue 不可测集。

## 泛函分析

向量空间加上长度，就能谈论收敛和连续。

::: {.definition label="定义 0.6.8" title="范数与内积"}
设 $V$ 是 $\mathbb{R}$ 或 $\mathbb{C}$ 上的向量空间，这个域称为标量域。函数 $x\mapsto\|x\|$ 如果满足：$\|x\|\ge 0$，$\|x\|=0$ 当且仅当 $x=0$，$\|ax\|=|a|\,\|x\|$（$|a|$ 是第 0.4 节的绝对值，$a$ 是复数时即模），$\|x+y\|\le\|x\|+\|y\|$，就称为**范数**（norm），$V$ 连同范数称为**赋范空间**（normed space）。$d(x,y)=\|x-y\|$ 是度量，按这个度量完备的赋范空间称为 **Banach 空间**（Banach space）。$V$ 上的**内积**（inner product）是取值在标量域中的函数 $(x,y)\mapsto\langle x,y\rangle$，满足三条：对第一个变元线性；$\langle y,x\rangle$ 是 $\langle x,y\rangle$ 的共轭复数（例 0.6.2 中 $a+bi$ 对应的 $a-bi$）；$x\neq 0$ 时 $\langle x,x\rangle$ 是正实数。$\|x\|=\sqrt{\langle x,x\rangle}$ 是范数，按它完备的空间称为 **Hilbert 空间**（Hilbert space）。
:::

::: {.example label="例 0.6.10" title="两个序列空间"}
有界实数列 $x=(x_n)_{n\in\mathbb{N}}$ 全体按项相加、数乘，是 $\mathbb{R}$ 上的向量空间，$\|x\|=\sup_n|x_n|$ 是范数。它是 Banach 空间，极限可以逐个坐标求出，验证从略。它不可分：两个不同的 0-1 序列距离为 $1$。设 $D$ 是可数的稠密子集，取满射 $e\colon\mathbb{N}\to D$，对每个 0-1 序列 $s$ 令 $h(s)$ 为使 $\|e(k)-s\|<1/2$ 的最小的 $k$。$h(s)=h(t)$ 推出 $\|s-t\|<1$，即 $s=t$，于是 $h$ 是从 $\{0,1\}^{\mathbb{N}}$ 到 $\mathbb{N}$ 的单射，与 $\{0,1\}^{\mathbb{N}}$ 不可数（第 0.5 节）矛盾。

平方和收敛的实数列全体记作 $\ell^2$，$\langle x,y\rangle=\sum_nx_ny_n$ 是内积（$|x_ny_n|\le(x_n^2+y_n^2)/2$，级数收敛），$\ell^2$ 是 Hilbert 空间。它可分：只有有限多项不为 $0$、各项都是有理数的序列组成可数的稠密子集。
:::

设 $V$、$W$ 是同一个域上的向量空间。满足 $T(x+y)=Tx+Ty$、$T(ax)=aTx$ 的函数 $T\colon V\to W$ 称为**线性算子**（linear operator）；$W$ 是标量域本身时称为**线性泛函**（linear functional）。设 $V$、$W$ 是赋范空间，如果有实数 $c$ 使每个 $x$ 满足 $\|Tx\|\le c\|x\|$，就称 $T$ 为**有界线性算子**（bounded linear operator）。

::: {.theorem label="定理 0.6.8" title="有界与连续〔ZF〕"}
赋范空间之间的线性算子 $T\colon V\to W$ 是连续映射，当且仅当它是有界线性算子。
:::

::: {.proof}
设 $\|Tx\|\le c\|x\|$。把 $c$ 换成 $\max(c,0)$，不等式仍然成立，所以可设 $c\ge 0$。对 $W$ 的开集 $U$ 和 $x\in T^{-1}[U]$，取 $r>0$ 使 $B(Tx,r)\subseteq U$。$\|y-x\|<r/(c+1)$ 时 $\|Ty-Tx\|=\|T(y-x)\|<r$，所以 $B(x,r/(c+1))\subseteq T^{-1}[U]$，原像是开集。反过来，设 $T$ 连续。$T0=0$，开球 $B(0,1)$ 是开集，所以 $T^{-1}[B(0,1)]$ 是含 $0$ 的开集，取 $\delta>0$ 使 $B(0,\delta)$ 包含于它。对 $x\neq 0$，$y=\frac{\delta}{2\|x\|}x$ 满足 $\|y\|<\delta$，所以 $\|Ty\|<1$，即 $\|Tx\|<\frac{2}{\delta}\|x\|$。$x=0$ 时 $T0=0$，两边都是 $0$。所以 $c=2/\delta$ 满足定义，$T$ 是有界线性算子。
:::

赋范空间 $V$ 上的有界线性泛函全体按逐点的加法和数乘是向量空间，$\|f\|=\sup\{|f(x)|:\|x\|\le 1\}$ 是其上的范数。这个赋范空间称为 $V$ 的**对偶空间**（dual space），记作 $V^*$。在有界实数列的空间上，$f(x)=x_0$ 是有界线性泛函，$\|f\|=1$。在 $\ell^2$ 上，固定 $y$，$x\mapsto\langle x,y\rangle$ 是有界线性泛函，因为 $|\langle x,y\rangle|\le\|x\|\,\|y\|$。非零的赋范空间上是否总有非零的有界线性泛函，由 Hahn–Banach 定理回答，第 7 章和第 9 章讨论它所需的选择原理。是否有不连续的线性泛函，第 8 章和第 22 章讨论。

## 可计算性与算术层级

判断 $7919$ 是不是素数，可以把它依次除以 $2$ 到 $7918$，有限步之后一定得到答案。下面的定义把"能用这样的步骤计算"说得精确。记 $\vec n=(n_1,\dots,n_k)$。

::: {.definition label="定义 0.6.9" title="可计算函数"}
考察由从 $\mathbb{N}^k$（$k\ge 1$）到 $\mathbb{N}$ 的函数组成的类。满足下面几条的类中有一个最小的，它的成员称为**可计算函数**（computable function）：

1. 常数函数 $0$、后继函数 $n\mapsto n+1$、投影 $\vec n\mapsto n_i$ 属于这个类；
2. 对复合封闭：$h$、$g_1,\dots,g_m$ 属于它时，$\vec n\mapsto h(g_1(\vec n),\dots,g_m(\vec n))$ 属于它；
3. 对原始递归封闭：$g$、$h$ 属于它时，由 $f(\vec n,0)=g(\vec n)$、$f(\vec n,y+1)=h(\vec n,y,f(\vec n,y))$ 确定的 $f$ 属于它；
4. 对极小化封闭：$g$ 属于它，并且每个 $\vec n$ 都有 $y$ 使 $g(\vec n,y)=0$ 时，把 $\vec n$ 送到最小的这样的 $y$ 的函数属于它。
:::

加法由 $f(n,0)=n$、$f(n,y+1)=f(n,y)+1$ 原始递归得到，乘法再由加法得到。把"算法"精确化的其他方式，例如 Turing 机，给出的是同一类函数。Church–Turing 论题断言，能用算法计算的函数恰好是这一类。$R\subseteq\mathbb{N}^k$ 的特征函数如果可计算，就称 $R$ 为**可判定谓词**（decidable predicate）。"$n$ 是素数"、"$m\le n$"都是可判定谓词；Turing 机的停机问题给出不可判定的谓词。

在例 0.1.1 的算术语言中添上关系符号 $<$，在 $\mathbb{N}$ 中按通常的大小解释。这个语言的句子称为**算术命题**（arithmetical statement），其中的量词取遍自然数。形如 $\forall x<t\,\varphi$、$\exists x<t\,\varphi$（项 $t$ 不含 $x$）的量词称为有界量词。如果一个公式开头有 $n$ 组交替的量词，第一组是存在量词，其余部分只含有界量词，就称它为 $\Sigma^0_n$ 公式；第一组是全称量词时，称它为 $\Pi^0_n$ 公式。按这种方式给公式和它们定义的谓词分层，得到**算术层级**（arithmetical hierarchy）。既能用 $\Sigma^0_1$ 公式又能用 $\Pi^0_1$ 公式定义的谓词，恰好是可判定谓词。对每个 $n\ge 1$，有一个谓词能用 $\Pi^0_n$ 公式定义，而不能用 $\Sigma^0_n$ 公式定义，所以各层互不相同。

::: {.example label="例 0.6.11" title="两个猜想的层级"}
"$p$ 是素数"可以只用有界量词写出。Goldbach 猜想说，每个大于 $2$ 的偶数都是两个素数之和。它写成 $\forall n\,\varphi(n)$，其中 $\varphi(n)$ 说"$n$ 不是大于 $2$ 的偶数，或者有 $p<n$、$q<n$ 都是素数并且 $p+q=n$"。这个公式只含有界量词，所以猜想是 $\Pi^0_1$ 命题。如果猜想不成立，就有一个反例 $n$，对 $n$ 做有限的计算就能确认它是反例。孪生素数猜想"对每个 $m$ 都有 $p>m$ 使 $p$ 和 $p+2$ 都是素数"是 $\Pi^0_2$ 命题。
:::

第 27 章证明，ZF 加选择公理能证明的算术命题，ZF 也能证明。第 28 章讨论二阶算术的子系统时也用到这些概念。

## Lean 形式化

本节的八个定理都有 Lean 的形式化证明，都在建立在 Mathlib 上的库 `AC` 中，按主题分在 `lean/AC/Sec06/` 下的四个文件里。写法与第 6 章相同：集合写成类型，子集写成 `Set α`。域、向量空间、群、交换环与理想、度量空间、赋范空间用 Mathlib 的 `Field`、`Module`、`Group`、`CommRing` 与 `Ideal`、`MetricSpace`、`NormedSpace`。它们与本节的定义一致。可计算性与算术层级一段没有编号的定理，没有 Lean 声明。

**命题怎样写。** 定理 0.6.1 的基与第 6 章一样，是线性无关（`LinearIndepOn K id B`）并且张成 $V$（`Submodule.span K B = ⊤`）的子集。定理 0.6.2 的字是列表 `List (X × Bool)`，$(x,1)$、$(x,-1)$ 写成 `(x, true)`、`(x, false)`。Mathlib 的 `FreeGroup.Red` 是反复消去，`FreeGroup.IsReduced` 说字中没有相邻的 $xx^{-1}$ 或 $x^{-1}x$。第 1 条的两个主要声明如下，`u.1` 是约化字 `u` 这个列表，`++` 是连写：

```lean
theorem exists_unique_reduced {X : Type u} (L : List (X × Bool)) :
    ∃! L', FreeGroup.Red L L' ∧ FreeGroup.IsReduced L'

theorem ReducedWord.red_mul {X : Type u} (u v : ReducedWord X) :
    FreeGroup.Red (u.1 ++ v.1) (u * v).1
```

约化字的类型 `ReducedWord X` 上的群结构 `AC.Sec06.ReducedWord.instGroup` 从 Mathlib 的 `FreeGroup X` 搬过来。Mathlib 把自由群定义为字按消去所得的等价类，`FreeGroup.toWord` 把每个等价类送到其中唯一的约化字。`red_mul` 说乘积是连写再消去所得的约化字。由 `exists_unique_reduced`，这样的约化字只有一个，所以这正是正文的乘法。`ReducedWord.one_val` 说单位元是空字。第 2 条对同一个群陈述，单字母的约化字是 `ReducedWord.of x`。

定理 0.6.4 照正文对子空间紧性的说明写。$\mathbb{R}$ 的开集组成的族 `𝒰` 的并集 `⋃₀ 𝒰` 包含 `Icc a b` 即 $[a,b]$ 时，有有限的子族 `𝒱` 的并集包含它。定理 0.6.5 的完备是 Mathlib 的 `CompleteSpace`，它用 Cauchy 滤子（滤子在第 7 章定义）定义。对度量空间，它与每个 Cauchy 序列收敛等价（`Metric.complete_of_cauchySeq_tendsto`）。可分是 `SeparableSpace`。贫集、Baire 性质和完全集在 `lean/AC/Sec06/Topology.lean` 中写成 `IsMeagerSet`、`HasBaireProperty` 和 `IsPerfectSet`。它们照本节的定义写，对任意拓扑空间适用。后面各章用这些定义，例如第 10、22、24、25 章。无处稠密是 Mathlib 的 `IsNowhereDense`，即闭包的内部为空，`isPerfectSet_iff_perfect` 证明完全集就是 Mathlib 的 `Perfect`。定理 0.6.8 的标量域写成 `RCLike 𝕜`，Mathlib 用它同时处理 $\mathbb{R}$ 和 $\mathbb{C}$。

测度论的陈述照正文的定义写，不用 Mathlib 的测度。`ℝ≥0∞` 是 $[0,\infty]$，`ENNReal.ofReal` 把非负实数看作它的元素。`∑'` 是级数的和，`⨅` 是下确界，`Ico a b` 是 $[a,b)$：

```lean
def IsIcoCover (A : Set ℝ) (a b : ℕ → ℝ) : Prop :=
  (∀ n, a n ≤ b n) ∧ A ⊆ ⋃ n, Ico (a n) (b n)

noncomputable def lebesgueOuter (A : Set ℝ) : ℝ≥0∞ :=
  ⨅ (a : ℕ → ℝ) (b : ℕ → ℝ) (_ : IsIcoCover A a b), ∑' n, ENNReal.ofReal (b n - a n)
```

Lebesgue 可测集、外测度、σ-代数和测度是 `IsLebesgueMeasurable`、`IsOuterMeasure`、`IsSigmaAlgebra`、`IsMeasureOn`，逐条照正文。测度写成定义在全体子集上的函数，它在 σ-代数以外的值不起作用。Borel 集写作 `MeasurableSet[borel ℝ] E`，`borel ℝ` 是包含全部开集的最小 σ-代数。$A+x$ 写成像集 `(· + x) '' A`。可数是 Mathlib 的 `Set.Countable`，即有到 $\mathbb{N}$ 的单射，由定理 0.5.5 与定义 0.5.3 一致。

**哪些证明沿用正文。** 定理 0.6.1、0.6.3、0.6.4、0.6.6、0.6.7、0.6.8 沿用正文的论证。定理 0.6.1 在张成 $V$ 的子集中取元素个数最小的一个。定理 0.6.8 与正文一样先把 $c$ 换成 $\max(c,0)$，使半径 $r/(c+1)$ 为正。定理 0.6.6 第 3 条和定理 0.6.7 第 1 条中的 $\varepsilon 2^{-n-1}$ 换成和小于 $\varepsilon$ 的一列正数（`ENNReal.exists_pos_sum_of_countable`）。定理 0.6.6 第 4 条的 $\ge$，正文略去了验证，这里用 Mathlib 的 Lebesgue 测度 `volume`。`MeasureTheory.measure_iUnion_le` 说，可数个集合的并集的测度不超过各个集合的测度之和。由它和 `Real.volume_Icc`、`Real.volume_Ico`，每列覆盖的总长不小于 $b-a$。定理 0.6.7 第 2 条的 Carathéodory 方法引用 Mathlib 对一般外测度的 `MeasureTheory.OuterMeasure.isCaratheodory_iUnion` 和 `MeasureTheory.OuterMeasure.f_iUnion`。半直线可测照正文验证，再由 `borel_eq_generateFrom_Iio` 得到 Borel 集可测。定理 0.6.2 引用 `FreeGroup.Red.church_rosser` 和 `FreeGroup.lift`，定理 0.6.5 引用 `dense_iInter_of_isOpen_nat`。Mathlib 中另有 `exists_linearIndependent`（不要求有限）、`Ideal.IsMaximal.isPrime`、`isCompact_Icc` 和 `SemilinearMapClass.bound_of_continuous`。

**选择与公理报告。** 报告的读法，以及以选择原理为假设的行怎样读，见第 1 章的"Lean 形式化"一节。下表各行的报告都含 `Classical.choice`，它来自 Mathlib，不说明定理是否需要选择公理。定理 0.6.7 的标注是〔可数选择〕，第 1、2 条以最低一层类型上的可数选择公理为假设：

```lean
theorem isOuterMeasure_lebesgueOuter (hCC : CountableChoice.{0}) :
    IsOuterMeasure lebesgueOuter
```

假设只用在正文用选择的那一步，即为每个 $A_n$ 取一列覆盖区间。然后用 `Nat.pairEquiv` 把它们排成一列。第 2 条用到第 1 条，带着同样的假设；第 3 条只用定理 0.6.6 第 2 条，没有假设。可数选择公理在 `AC` 中本身可以证明，所以这两行证实的是写出的论证正确，不说明假设是必需的。其余定理都是〔ZF〕，没有假设，Lean 也不检查它们的证明不用选择。定理 0.6.5 尤其如此：Mathlib 的证明不用可分性，而是用选择公理为每个点和每个半径取定一个闭球。可分的条件写在陈述中，使它与正文的定理相同。Lean 证实这个陈述成立，不证实它在 ZF 中可证。定理 0.6.6 第 4 条的 $\ge$ 也是这样。Mathlib 证明所引的那个不等式时，为每个集合取一列覆盖。这正是定理 0.6.7 用可数选择的那一步。

| 正文 | Lean 声明 | 文件 | 公理报告 |
| --- | --- | --- | --- |
| 定理 0.6.1 | `AC.Sec06.exists_basis_subset_of_finite` | [AC/Sec06/Algebra.lean](../lean/AC/Sec06/Algebra.lean) | 含 `Classical.choice` |
| 定理 0.6.2 第 1 条 | `AC.Sec06.exists_unique_reduced`，`AC.Sec06.ReducedWord.red_mul`，`AC.Sec06.ReducedWord.one_val` | [AC/Sec06/Algebra.lean](../lean/AC/Sec06/Algebra.lean) | 含 `Classical.choice` |
| 定理 0.6.2 第 2 条 | `AC.Sec06.ReducedWord.exists_unique_hom` | [AC/Sec06/Algebra.lean](../lean/AC/Sec06/Algebra.lean) | 含 `Classical.choice` |
| 定理 0.6.3 | `AC.Sec06.isPrime_of_isMaximal` | [AC/Sec06/Algebra.lean](../lean/AC/Sec06/Algebra.lean) | 含 `Classical.choice` |
| 定理 0.6.4 | `AC.Sec06.Icc_finite_subcover` | [AC/Sec06/Topology.lean](../lean/AC/Sec06/Topology.lean) | 含 `Classical.choice` |
| 定理 0.6.5 | `AC.Sec06.baire_of_separable` | [AC/Sec06/Topology.lean](../lean/AC/Sec06/Topology.lean) | 含 `Classical.choice` |
| 定理 0.6.6 第 1 条 | `AC.Sec06.lebesgueOuter_empty`，`AC.Sec06.lebesgueOuter_mono`，`AC.Sec06.lebesgueOuter_union_le` | [AC/Sec06/Measure.lean](../lean/AC/Sec06/Measure.lean) | 含 `Classical.choice` |
| 定理 0.6.6 第 2 条 | `AC.Sec06.lebesgueOuter_translate` | [AC/Sec06/Measure.lean](../lean/AC/Sec06/Measure.lean) | 含 `Classical.choice` |
| 定理 0.6.6 第 3 条 | `AC.Sec06.lebesgueOuter_countable` | [AC/Sec06/Measure.lean](../lean/AC/Sec06/Measure.lean) | 含 `Classical.choice` |
| 定理 0.6.6 第 4 条 | `AC.Sec06.lebesgueOuter_Ico_Icc` | [AC/Sec06/Measure.lean](../lean/AC/Sec06/Measure.lean) | 含 `Classical.choice` |
| 定理 0.6.6 第 5 条 | `AC.Sec06.isLebesgueMeasurable_of_null` | [AC/Sec06/Measure.lean](../lean/AC/Sec06/Measure.lean) | 含 `Classical.choice` |
| 定理 0.6.7 第 1 条 | `AC.Sec06.isOuterMeasure_lebesgueOuter` | [AC/Sec06/Measure.lean](../lean/AC/Sec06/Measure.lean) | 含 `Classical.choice` |
| 定理 0.6.7 第 2 条 | `AC.Sec06.lebesgue_sigmaAlgebra_measure` | [AC/Sec06/Measure.lean](../lean/AC/Sec06/Measure.lean) | 含 `Classical.choice` |
| 定理 0.6.7 第 3 条 | `AC.Sec06.isLebesgueMeasurable_translate` | [AC/Sec06/Measure.lean](../lean/AC/Sec06/Measure.lean) | 含 `Classical.choice` |
| 定理 0.6.8 | `AC.Sec06.continuous_iff_bounded` | [AC/Sec06/Normed.lean](../lean/AC/Sec06/Normed.lean) | 含 `Classical.choice` |

## 文献注记

完整证明的出处：

- 域和向量空间：J. S. Milne, *Fields and Galois Theory*（讲义，5.10 版，2022 年）Definition 1.1；S. Axler, *Linear Algebra Done Right*（第 4 版，2024 年）1.20、2.2、2.4、2.15、2.26，那里的标量域是 $\mathbb{R}$ 或 $\mathbb{C}$。定理 0.6.1：Axler 的书 2.30 逐个删去落在前面向量张成的集合中的向量，得到同样的结论。
- 群、子群、同态、自同构：J. S. Milne, *Group Theory*（讲义，4.01 版，2025 年）Definition 1.1、1.6、Definition 1.20，第 1 章中子群的定义（Example 1.12 之前），第 3 章开头 "Automorphisms of groups" 一段。定理 0.6.2：同一讲义第 2 章 "Free groups" 一节的 Proposition 2.1、2.2、2.3。
- 环、理想和代数闭包：Milne, *Fields and Galois Theory* 第 1 章 "Rings" 一段，Definition 1.44、Proposition 1.46、Corollary 1.47；第 6 章 Proposition 6.3（Zorn 引理推出极大理想存在）、Remark 6.4（素理想的存在与超滤子引理等价）、代数闭包存在性的第三个证明、Theorem 6.6 和 Remark 6.7（同构只用超滤子引理），第 6 章开头还说明可数域的代数闭包可以逐个添加根构造。定理 0.6.3 和例 0.6.3：T. W. Judson, *Abstract Algebra: Theory and Applications*（LibreTexts 版）Section 16.6 的 Corollary 16.40、Example 16.36、Example 16.39。向量空间的基、极大理想、Tychonoff 定理与选择公理等价，代数闭包的存在弱于选择公理：J. L. Bell, "The Axiom of Choice"（*Stanford Encyclopedia of Philosophy*，2021 年修订）Section 4。
- 拓扑空间、连续映射、Hausdorff 空间、紧性、稠密：D. H. Fremlin, *Measure Theory* 第 2 卷附录 2A3A、2A3B、2A3E、2A3N、2A3U；乘积拓扑和无处稠密、贫集：第 3 卷附录 3A3I、3A3K、3A3F。定理 0.6.4：第 2 卷 2A2F 的证明 (b)(i) 用同样的上确界论证；第 5 卷 561B 指出 Heine–Borel 定理在 ZF 中成立，561D 给出 ZF 中 $\{0,1\}^{\mathbb{N}}$ 这类可数乘积的紧性。
- 序列与选择：H. Herrlich, "Choice principles in elementary topology and analysis"（*Commentationes Mathematicae Universitatis Carolinae* 38，1997 年）Theorem 1.1 第 1、9 条和其后对 $\mathbb{R}$ 到 $\mathbb{R}$ 的函数的说明，Theorem 2.4 第 1、3、17 条。
- 度量空间、Baire 纲、波兰空间、完全集：A. Tserunyan, *Introduction to Descriptive Set Theory*（讲义，2026 年 10 月版）Definition 1.1、第 4 节开头和 Caution 4.1、Definition 6.1、Proposition 6.2、Definition 6.4、Proposition 6.9、Theorem 6.12、Definition 9.1，以及 Proposition 9.2 证明中闭集有 Baire 性质的论证。定理 0.6.5：Fremlin 第 5 卷 561E(a) 对有可良序的稠密子集的完备度量空间给出同样的论证；Herrlich 的文章在 Theorem 2.4 之后指出可分情形在 ZF 中成立，依赖选择公理推出一般情形。一般情形与依赖选择公理等价：J. Brown 和 L. O. Clark, "A groupoid formulation of the Baire category theorem"（arXiv:1209.2912）第 1 节，那里引用 C. E. Blair 1977 年和 R. Goldblatt 1985 年的文章。
- 测度：Fremlin 第 1 卷 111A、111G、112A、112D、113A、113C、114C、114D、114E、114G，平移不变性 134A，Cantor 集 134G。定理 0.6.6：第 5 卷 565B 在 ZF 中证明第 1、4 条，并在 §565 开头指出没有可数选择时 $m^*$ 可以不是外测度；第 4 条的完整证明见第 1 卷 114D(b)。定理 0.6.7：第 1 卷 113C、114D、114G、134A，第 5 卷 566B 说明可数选择足以完成这些证明。$\mathbb{R}$ 是可数多个可数集的并集的模型：第 5 卷 561A（引 Feferman 和 Lévy 1963 年的结果）。
- 赋范空间、Banach 空间、有界线性算子和对偶空间：Fremlin 第 2 卷附录 2A4B、2A4D、2A4F（定理 0.6.8 是其中 (c)）、2A4G、2A4H；内积和 Hilbert 空间：第 3 卷附录 3A5M；$\ell^p$ 空间在 ZF 中完备：第 5 卷 561Xa。
- 可计算函数和算术层级：W. Dean 和 A. Naibo, "Recursive Functions"（*Stanford Encyclopedia of Philosophy*，2024 年修订）Section 1.6（Church–Turing 论题）、Definition 2.5（那里定义部分递归函数，其中处处有定义的称为递归函数，即本节的可计算函数）、Definition 3.1、Corollary 3.1（停机集不可判定）、Definition 3.14、3.15、Proposition 3.8 和 Theorem 3.10。
