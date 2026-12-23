# 第 0.5 节 集合的大小

电影开场前，不用数观众，也不用数座位，就能知道两者是不是一样多：请每位观众坐到一个座位上。如果没有人站着，也没有空座位，观众和座位就一样多。这样比较只要把两边的东西一一配对，用不着数数，所以对无穷多个东西也能做。把每个自然数 $n$ 与偶数 $2n$ 配对，每个自然数恰好配到一个偶数，每个偶数也恰好被一个自然数配到。偶数只是自然数的一部分，按配对的标准，两者却一样多。

本节用配对比较集合的大小。先用第 0.3 节的双射定义"一样多"，由此定义有限集、无穷集和可数集。然后证明三条定理：每个集合都严格小于它的幂集；两个集合如果各自能单射进对方，就一样多；实数集与自然数集的幂集一样多，因而不可数。最后陈述连续统假设。这些定理都在 ZF 中证明。有几个看上去同样基本的命题要用第 1 章的选择公理或它的弱形式。本节在遇到它们的地方指出这一点，不在证明中使用它们。

## 等势

::: {.definition label="定义 0.5.1" title="等势与大小的比较"}
设 $X$、$Y$ 是集合。如果存在从 $X$ 到 $Y$ 的双射，就称 $X$ 与 $Y$ **等势**（equinumerous），记作 $X\approx Y$。如果存在从 $X$ 到 $Y$ 的单射，记作 $|X|\le|Y|$。如果 $|X|\le|Y|$，并且 $X$ 与 $Y$ 不等势，记作 $|X|<|Y|$，说 $X$ 严格小于 $Y$。
:::

$|X|\le|Y|$ 和 $|X|<|Y|$ 都作为整体来读，本节不给单独的 $|X|$ 任何意义。连写的 $|X|<|Y|<|Z|$ 表示 $|X|<|Y|$ 并且 $|Y|<|Z|$，其他连写同样理解。把 $|X|$ 定义成一个对象，即 $X$ 的基数，要用到序数。第 5 章给出这个定义：能良序化的集合取与它等势的最小序数，其余的集合用 Scott 技巧（定义 5.11）。有选择公理时只出现前一种情形。

::: {.theorem label="定理 0.5.1" title="等势与单射的基本性质〔ZF〕"}
设 $X$、$Y$、$Z$ 是集合。

1. $X\approx X$；$X\approx Y$ 推出 $Y\approx X$；$X\approx Y$ 和 $Y\approx Z$ 推出 $X\approx Z$。
2. $|X|\le|X|$；$|X|\le|Y|$ 和 $|Y|\le|Z|$ 推出 $|X|\le|Z|$。
3. $X\subseteq Y$ 推出 $|X|\le|Y|$；$X\approx Y$ 推出 $|X|\le|Y|$ 并且 $|Y|\le|X|$。
:::

::: {.proof}
$\mathrm{id}_X$ 是双射。双射 $f\colon X\to Y$ 的逆函数是从 $Y$ 到 $X$ 的双射。设 $f\colon X\to Y$、$g\colon Y\to Z$ 是单射，则 $g(f(x))=g(f(x'))$ 推出 $f(x)=f(x')$，再推出 $x=x'$，所以 $g\circ f$ 是单射。两个满射的复合显然是满射，所以两个双射的复合是双射。$X\subseteq Y$ 时，$\mathrm{id}_X$ 也是从 $X$ 到 $Y$ 的单射。双射和它的逆函数都是单射。
:::

由第 1 条，$\approx$ 具有等价关系的三条性质，但它不是第 0.3 节意义下的关系，因为全体集合不组成集合（定理 0.2.4）。

::: {.example label="例 0.5.1" title="偶数、整数和三元集"}
令 $E$ 为偶数组成的集合。$n\mapsto 2n$ 是从 $\mathbb{N}$ 到 $E$ 的双射：由乘法的消去律，$2m=2n$ 推出 $m=n$；按定义，每个偶数都是某个 $2n$。所以 $\mathbb{N}\approx E$，而 $E\subseteq\mathbb{N}$。$E\neq\mathbb{N}$，因为 $1$ 不是偶数：$2\cdot 0=0$，$k\ge 1$ 时 $2k\ge 2$。

对 $n$ 归纳可以验证，每个自然数恰好是 $2k$ 和 $2k+1$ 两种形式之一，其中 $k$ 是自然数。验证从略。令 $g\colon\mathbb{N}\to\mathbb{Z}$ 把 $2k$ 送到 $k$，把 $2k+1$ 送到 $-(k+1)$。它依次给出 $0,-1,1,-2,2,\dots$，是双射，逆函数把 $k\ge 0$ 送到 $2k$，把 $k<0$ 送到 $-2k-1$。所以 $\mathbb{N}\approx\mathbb{Z}$。

设 $a$、$b$、$c$ 互不相同，则 $\{(a,0),(b,1),(c,2)\}$ 是从 $\{a,b,c\}$ 到 $3=\{0,1,2\}$ 的双射，$\{a,b,c\}\approx 3$。
:::

## 有限集与无穷集

数 $\{a,b,c\}$ 的元素，就是把它的元素依次与 $0$、$1$、$2$ 配对，例 0.5.1 的最后一个双射正是这样做的。按第 0.4 节，自然数 $n$ 恰好是集合 $\{0,1,\dots,n-1\}$，所以"恰有 $n$ 个元素"可以说成"与 $n$ 等势"。

::: {.definition label="定义 0.5.2" title="有限集与无穷集"}
如果集合 $X$ 与某个自然数等势，就称 $X$ 是**有限集**（finite set），否则称 $X$ 是**无穷集**（infinite set）。
:::

空集与 $0$ 等势，是有限集。要说有限集"恰有 $n$ 个元素"，还需要知道一个集合不能同时与两个不同的自然数等势。要说 $\mathbb{N}$ 是无穷集，需要知道它不与任何自然数等势。两者都由下面的定理得到。它说的是：把 $n+1$ 个苹果放进 $n$ 个抽屉，总有一个抽屉里不止一个苹果。

::: {.theorem label="定理 0.5.2" title="抽屉原理〔ZF〕"}
1. 对每个自然数 $n$，没有从 $S(n)$ 到 $n$ 的单射。
2. 设 $m$、$n$ 是自然数。如果 $m\approx n$，那么 $m=n$。
3. 对每个自然数 $n$，没有从 $\mathbb{N}$ 到 $n$ 的单射。特别地，$\mathbb{N}$ 是无穷集。
:::

::: {.proof}
(1) 对 $n$ 归纳。从 $S(0)=\{0\}$ 到 $0=\varnothing$ 没有函数，因为在 $0$ 处的值必须属于空集。设结论对 $n$ 成立，$f\colon S(S(n))\to S(n)$ 是单射。下面造出从 $S(n)$ 到 $n$ 的单射 $g$，与归纳假设矛盾。注意 $S(S(n))=S(n)\cup\{S(n)\}$，$S(n)\setminus\{n\}=n$。如果 $S(n)$ 中没有元素被 $f$ 送到 $n$，令 $g=f\restriction S(n)$。否则恰有一个 $j\in S(n)$ 使 $f(j)=n$。令 $\tau\colon S(n)\to S(S(n))$ 把 $j$ 送到 $S(n)$，其余元素不动，它是单射，因为 $S(n)\notin S(n)$（定理 0.2.3）。令 $g=f\circ\tau$，它只在 $j$ 处与 $f$ 不同，$g(j)=f(S(n))$。两种情形下 $g$ 都是单射，它的值都是 $f$ 在不被送到 $n$ 的元素处的值，所以都属于 $S(n)\setminus\{n\}=n$。

(2) 设 $m\approx n$，$m\neq n$，不妨设 $m<n$。由定理 0.4.3 第 4 条，没有自然数介于 $m$ 与 $S(m)$ 之间，所以 $S(m)\le n$，即 $S(m)\subseteq n$（第 0.4 节）。把从 $n$ 到 $m$ 的双射限制在 $S(m)$ 上，得到从 $S(m)$ 到 $m$ 的单射，与 (1) 矛盾。

(3) $S(n)$ 是自然数，它的元素都是自然数（定理 0.4.3 第 1 条）。从 $\mathbb{N}$ 到 $n$ 的单射限制在 $S(n)$ 上，是从 $S(n)$ 到 $n$ 的单射，与 (1) 矛盾。从 $\mathbb{N}$ 到 $n$ 的双射是这样的单射，所以 $\mathbb{N}$ 不与任何自然数等势。
:::

定理 0.5.2 的第 1 条称为**抽屉原理**（pigeonhole principle）。由第 2 条，与有限集 $X$ 等势的自然数只有一个，它就是 $X$ 的元素个数。例 0.5.1 中，$\mathbb{N}$ 与它的一个不等于自身的子集 $E$ 等势。Dedekind 在 1888 年把这一性质作为无穷集的定义，它与定义 0.5.2 的关系在第 2 章 2.3 节和第 20 章讨论。

无穷集不与任何自然数等势。它至少有多少元素？

::: {.theorem label="定理 0.5.3" title="无穷集有任意多个元素〔ZF〕"}
设 $X$ 是无穷集。对每个自然数 $n$，存在从 $n$ 到 $X$ 的单射。
:::

::: {.proof}
对 $n$ 归纳，所证的公式是"存在从 $n$ 到 $X$ 的单射"，$X$ 是参数。空函数是从 $0$ 到 $X$ 的单射。设 $f\colon n\to X$ 是单射。$f$ 不是满射，否则 $X\approx n$。取 $x\in X\setminus\operatorname{ran}f$，则 $f\cup\{(n,x)\}$ 是从 $S(n)$ 到 $X$ 的单射。
:::

归纳的每一步只取一个元素 $x$，归纳原理把这些步骤合成"对每个 $n$ 都有单射"这一个结论。它没有给出从 $\mathbb{N}$ 到 $X$ 的单射。对每个 $n$，从 $n$ 到 $X$ 的单射不止一个。要把它们拼成一个从 $\mathbb{N}$ 到 $X$ 的单射，先要同时为每个 $n$ 取定一个。这就是从可数多个非空集合中各取一个元素，而没有规则指定取哪一个。这是第 1 章 1.2 节遇到的同一个困难。"每个无穷集都有与 $\mathbb{N}$ 等势的子集"可以由可数选择公理证明（第 2 章定理 2.7 和定理 2.8，第 7 章定理 7.1）；假设 ZF 相容，它不能在 ZF 中证明。没有它时会发生什么，第 20 章讨论。

## 可数集与不可数集

例 0.5.1 把整数排成一列 $0,-1,1,-2,2,\dots$，第 $n$ 项是 $g(n)$。能这样排成一列的集合，以及有限集，是下面定义的可数集。第 0.1 节把非逻辑符号只有有限个或可数无穷个的语言称为可数语言，那里的"可数"就是这个意思。

::: {.definition label="定义 0.5.3" title="可数集"}
与 $\mathbb{N}$ 等势的集合称为**可数无穷**（countably infinite）的。有限的或者可数无穷的集合称为**可数**（countable）的，也称为可数集。不是可数集的集合称为**不可数集**（uncountable set），也说它不可数。
:::

$\mathbb{N}$、$E$ 和 $\mathbb{Z}$ 都可数无穷，$\{a,b,c\}$ 是有限的可数集。由定理 0.5.2，可数无穷的集合不是有限集。下面两个定理把可数性化为单射和满射的存在。先看 $\mathbb{N}$ 的子集。把它的元素从小到大排成一列：第 $0$ 项是它的最小元，每一项的下一项是比它大的元素中最小的一个。这一列或者到某一项为止，或者一直排下去。

::: {.theorem label="定理 0.5.4" title="自然数集的子集〔ZF〕"}
$\mathbb{N}$ 的每个子集或者是有限集，或者可数无穷。
:::

::: {.proof}
设 $A\subseteq\mathbb{N}$ 是无穷集。对每个 $a\in A$，$A$ 中有大于 $a$ 的元素。否则 $A\subseteq S(a)$，由定理 0.5.3，有从 $S(S(a))$ 到 $A$ 的单射。它也是到 $S(a)$ 的单射，与定理 0.5.2 矛盾。由定理 0.4.4，令 $g(a)=\min\{b\in A:a<b\}$，$g\colon A\to A$ 由分离模式从 $A\times A$ 中分出。$A$ 不是空集，因为空集有限。由递归定理，有函数 $e\colon\mathbb{N}\to A$，$e(0)=\min A$，$e(S(n))=g(e(n))$。

$e(n)<e(S(n))$，对 $n$ 归纳得到 $m<n$ 推出 $e(m)<e(n)$，所以 $e$ 是单射。设有 $b\in A$ 不在 $e$ 的值域中。$e(0)=\min A\le b$ 并且 $e(0)\neq b$，所以 $e(0)<b$。如果 $e(n)<b$，那么 $b\in\{c\in A:e(n)<c\}$，所以 $e(S(n))\le b$，同样 $e(S(n))<b$。由归纳原理，每个 $e(n)$ 都小于 $b$，即属于 $b$。于是 $e$ 是从 $\mathbb{N}$ 到 $b$ 的单射，与定理 0.5.2 第 3 条矛盾。所以 $e$ 是双射。
:::

::: {.theorem label="定理 0.5.5" title="可数的几种说法〔ZF〕"}
设 $X$、$Y$ 是集合。

1. 下面三条等价：$X$ 可数；$|X|\le|\mathbb{N}|$；$X=\varnothing$ 或者存在从 $\mathbb{N}$ 到 $X$ 的满射。
2. 如果 $|X|\le|Y|$ 并且 $Y$ 可数，那么 $X$ 可数；如果 $|X|\le|Y|$ 并且 $Y$ 有限，那么 $X$ 有限。特别地，可数集的子集可数，有限集的子集有限。
:::

::: {.proof}
(1) 设 $X$ 可数。$X\approx\mathbb{N}$ 时双射就是所需的单射。$X\approx n$ 时，$n$ 的元素都是自然数，从 $X$ 到 $n$ 的双射也是到 $\mathbb{N}$ 的单射。反过来，设 $f\colon X\to\mathbb{N}$ 是单射，则 $X\approx f[X]$，由定理 0.5.4，$f[X]$ 有限或者可数无穷，所以 $X$ 也是。

仍设 $f\colon X\to\mathbb{N}$ 是单射，并且 $X$ 非空。取定 $x_0\in X$。$n\in f[X]$ 时令 $s(n)$ 为满足 $f(x)=n$ 的唯一的 $x$，否则令 $s(n)=x_0$。$s(f(x))=x$，所以 $s\colon\mathbb{N}\to X$ 是满射。反过来，设 $s\colon\mathbb{N}\to X$ 是满射。对 $x\in X$，原像 $s^{-1}[\{x\}]$ 非空，令 $f(x)$ 为它的最小元（定理 0.4.4）。$s(f(x))=x$，所以 $f(x)=f(x')$ 推出 $x=x'$，$f$ 是单射。$X=\varnothing$ 时空函数是单射。

(2) 由单射的复合和 (1)，$X$ 可数。设 $Y\approx n$，则有从 $X$ 到 $n$ 的单射。$X$ 若可数无穷，就有从 $\mathbb{N}$ 到 $n$ 的单射，与定理 0.5.2 第 3 条矛盾，所以 $X$ 有限。
:::

由满射得到单射时，要为每个 $x$ 取一个原像。这里有一条规则可用，即取最小的那个，与第 1 章定理 1.2 一样，不需要选择公理。对一般的满射，每个满射都有右逆这一命题与选择公理等价（第 6 章定理 6.3）。

::: {.example label="例 0.5.2" title="自然数对与有理数"}
令 $J(m,n)=(m+n)(m+n)+n$。$J\colon\mathbb{N}\times\mathbb{N}\to\mathbb{N}$ 是单射。设 $J(m,n)=J(m',n')$，记 $d=m+n$，$d'=m'+n'$。如果 $d<d'$，那么 $d+1\le d'$，
$$
J(m',n')\ge d'd'\ge(d+1)(d+1)=dd+2d+1>dd+n=J(m,n),
$$
因为 $n\le d$，矛盾。同样 $d'<d$ 也不可能。所以 $d=d'$，由加法的消去律 $n=n'$，再得 $m=m'$。由定理 0.5.5，$\mathbb{N}\times\mathbb{N}$ 可数。$n\mapsto(n,0)$ 是从 $\mathbb{N}$ 到它的单射，由定理 0.5.5 第 2 条和定理 0.5.2，它不是有限集，所以 $\mathbb{N}\times\mathbb{N}\approx\mathbb{N}$。

把两个分量分别用例 0.5.1 的双射换掉，得到 $\mathbb{Z}\times\mathbb{Z}\approx\mathbb{N}\times\mathbb{N}$，所以 $\mathbb{Z}\times(\mathbb{Z}\setminus\{0\})$ 作为它的子集可数，并且非空。由定理 0.5.5，有从 $\mathbb{N}$ 到 $\mathbb{Z}\times(\mathbb{Z}\setminus\{0\})$ 的满射。再把 $(a,b)$ 送到 $a/b$，得到从 $\mathbb{N}$ 到 $\mathbb{Q}$ 的满射，所以 $\mathbb{Q}$ 可数。$k\mapsto k/1$ 是从 $\mathbb{N}$ 到 $\mathbb{Q}$ 的单射，同样的理由说明 $\mathbb{Q}$ 不是有限集，所以 $\mathbb{Q}\approx\mathbb{N}$。由这个满射得到单射时，每个有理数取的是编号最小的代表元，没有为等价类任意地取代表元。
:::

函数 $J$ 还能把可数多个可数集合成一个可数集，只要每个集合都给定了一个到 $\mathbb{N}$ 的单射。

::: {.theorem label="定理 0.5.6" title="给定单射时的可数并〔ZF〕"}
设 $(A_n)_{n\in\mathbb{N}}$ 是集合族，$(f_n)_{n\in\mathbb{N}}$ 也是集合族，每个 $f_n$ 是从 $A_n$ 到 $\mathbb{N}$ 的单射。则 $\bigcup_{n\in\mathbb{N}}A_n$ 可数。
:::

::: {.proof}
对并集中的 $x$，令 $k(x)$ 为满足 $x\in A_n$ 的最小的 $n$（定理 0.4.4），$F(x)=J\bigl(k(x),f_{k(x)}(x)\bigr)$。设 $F(x)=F(y)$。$J$ 是单射，由定理 0.3.1，$k(x)=k(y)$，记作 $k$，并且 $f_k(x)=f_k(y)$。$x$、$y$ 都属于 $A_k$，$f_k$ 是单射，所以 $x=y$。由定理 0.5.5，并集可数。
:::

取 $A_0=A$、$f_0=f$，$n\ge 1$ 时 $A_n=B$、$f_n=g$，就得到两个可数集 $A$、$B$ 的并集可数。这里只取了两个单射 $f$、$g$。定理要求单射族 $(f_n)$ 是给定的。如果只知道每个 $A_n$ 可数，那么对每个 $n$ 都有单射。但要把它们合成一族，需要从无穷多个由单射组成的集合中各取一个。第 1 章习题 1.2 问的就是这一步。"可数多个可数集的并集可数"可以由第 7 章的可数选择公理证明（第 2 章定理 2.1）；假设 ZF 相容，它不能在 ZF 中证明，第 19 章给出它不成立的模型。

## Cantor 定理

自然数、整数和有理数的集合都可数。是否每个无穷集都可数？设 $f$ 把每个自然数 $n$ 对应到 $\mathbb{N}$ 的一个子集 $f(n)$，把这些子集排成一张表。第 $n$ 行对应 $f(n)$，第 $m$ 列写 $1$ 表示 $m\in f(n)$，写 $0$ 表示 $m\notin f(n)$。沿对角线读出第 $n$ 行第 $n$ 列的数，把 $1$ 换成 $0$、$0$ 换成 $1$，得到新的一行。它对应的集合是 $D=\{n\in\mathbb{N}:n\notin f(n)\}$。对每个 $n$，$n$ 恰好属于 $D$ 与 $f(n)$ 中的一个，所以 $D\neq f(n)$，$D$ 不在表中。图 0.5.1 画出这张表的开头。

![图 0.5.1 对角线论证。第 n 行记录集合 f(n)：第 m 列写 1 表示 m 属于 f(n)，写 0 表示不属于；表中的 f(0) 到 f(5) 依次是偶数集、空集、{1,2,3}、全体自然数、奇数集和 {0,5}。对角线上的格子用青色框出。最下面一行是 D，它把对角线上的每个数反过来，开头是 0、1、0、0、1、0，所以 D 与第 n 行在第 n 列不同，不是表中的任何一行。](../figures/svg/sec05-diagonal.svg)

这种论证称为**对角线论证**（diagonal argument）。它不用到 $\mathbb{N}$ 的任何性质，对任意集合都成立，所以每个集合都严格小于它的幂集。

::: {.theorem label="定理 0.5.7" title="Cantor 定理〔ZF〕"}
设 $X$ 是集合。

1. 没有从 $X$ 到 $\mathcal{P}(X)$ 的满射。
2. $|X|<|\mathcal{P}(X)|$。
:::

::: {.proof}
(1) 设 $f\colon X\to\mathcal{P}(X)$。由分离模式，$D=\{x\in X:x\notin f(x)\}$ 是 $X$ 的子集。如果有 $d\in X$ 使 $f(d)=D$，那么 $d\in D$ 当且仅当 $d\notin f(d)$，即当且仅当 $d\notin D$，矛盾。所以 $D$ 不是 $f$ 的值。

(2) $x\mapsto\{x\}$ 是从 $X$ 到 $\mathcal{P}(X)$ 的单射，因为 $\{x\}=\{y\}$ 推出 $x=y$。双射是满射，由 (1)，$X$ 与 $\mathcal{P}(X)$ 不等势。
:::

这个定理称为 **Cantor 定理**（Cantor's theorem）。$D$ 由 $f$ 用一个公式确定，证明中没有选取。$D$ 的写法与定理 0.2.4 的 $R_A=\{x\in A:x\notin x\}$ 相同：那里拿 $x$ 与它自己比较，这里拿 $x$ 与 $f(x)$ 比较。Cantor 在 1874 年已经用另一种方法证明实数集不能与自然数集一一对应。1891 年他提出对角线论证，1892 年在一篇短文中发表。他用它证明存在不可数的集合，并把这个方法推广，得到定理 0.5.7。

图 0.5.1 的每一行是一个取值 $0$ 或 $1$ 的函数。一般地，设 $A\subseteq X$，$A$ 的**特征函数**（characteristic function）$\chi_A\colon X\to\{0,1\}$ 在 $A$ 的元素处取值 $1$，在其余元素处取值 $0$。$A\mapsto\chi_A$ 是从 $\mathcal{P}(X)$ 到 $\{0,1\}^X$ 的双射，逆函数把 $u$ 送到 $u^{-1}[\{1\}]$，所以 $\mathcal{P}(X)\approx\{0,1\}^X$。$\{0,1\}^{\mathbb{N}}$ 的元素称为 **0-1 序列**（binary sequence），表的第 $n$ 行就是 $\chi_{f(n)}$。$\mathcal{P}(\mathbb{N})$ 非空，如果它可数，由定理 0.5.5 就有从 $\mathbb{N}$ 到它的满射，与定理 0.5.7 矛盾。所以 $\mathcal{P}(\mathbb{N})$ 是不可数集，与它等势的 $\{0,1\}^{\mathbb{N}}$ 也是。

## Cantor–Bernstein 定理

闭区间 $[0,1]$ 比半开区间 $[0,1)$ 多一个点 $1$。记 $X=[0,1]$，$Y=[0,1)$。函数 $g\colon Y\to X$，$g(y)=y$ 是单射。函数 $f\colon X\to Y$，$f(x)=x/2$ 的值属于 $Y$，因为 $0\le x\le 1$ 推出 $0\le x/2\le 1/2<1$。$x/2=x'/2$ 推出 $x=x'$，所以 $f$ 也是单射。两个集合是否等势？要把 $X$ 一一对应到 $Y$，多出来的 $1$ 不是 $g$ 的值，只能用 $f$ 送到 $1/2$。$X$ 中的 $1/2$ 本来可以用 $g$ 的逆送到 $Y$ 中的 $1/2$，但那里已被占用，所以也用 $f$ 送到 $1/4$，依此类推。$1,1/2,1/4,\dots$ 组成的集合记作 $C$。令 $h$ 把 $C$ 中的点送到它的一半，其余的点不动，$h$ 就是从 $X$ 到 $Y$ 的双射。图 0.5.2 画出 $f$ 和 $g$ 来回连成的路线和这样得到的 $h$。

![图 0.5.2 Cantor–Bernstein 定理中的来回映射，X 是从 0 到 1 的闭区间，Y 是从 0 到 1、不含 1 的半开区间，f 把 x 送到 x/2，g 把 y 送到 y 自己。左图中上面的线是 X，下面的线是 Y，斜向下的细箭头是 f，竖直向上的细箭头是 g。X 中的 1 不是 g 的值。从它出发沿 f 和 g 来回走，在 X 中依次经过 1/2、1/4、1/8；1 和这些点属于 C，画成青色实心圆点。它们上方的 C₀、C₁、C₂、C₃ 是定理 0.5.8 的证明中它们所属的集合。从 Y 中的 3/4 出发的另一条路线经过 3/8、3/16，不进入 C。右图的青色粗箭头是双射 h：在 C 上沿 f 把 1、1/2、1/4、1/8 送到它们的一半，在 C 之外竖直向下，把 3/4、3/8 送到它们自己。](../figures/svg/sec05-back-and-forth.svg)

一般情形也这样做。$X$ 中不是 $g$ 的值的点，相当于上例的 $1$，必须用 $f$ 送出去。从这些点沿 $g\circ f$ 走到的点也用 $f$。其余的点都是 $g$ 的值，用 $g$ 的逆送回 $Y$。

::: {.theorem label="定理 0.5.8" title="Cantor–Bernstein 定理〔ZF〕"}
设 $X$、$Y$ 是集合。如果 $|X|\le|Y|$ 并且 $|Y|\le|X|$，那么 $X\approx Y$。
:::

::: {.proof}
设 $f\colon X\to Y$ 和 $g\colon Y\to X$ 是单射。$Z\mapsto g[f[Z]]$ 是从 $\mathcal{P}(X)$ 到 $\mathcal{P}(X)$ 的函数。由递归定理，有定义域为 $\mathbb{N}$ 的函数 $n\mapsto C_n$，$C_0=X\setminus g[Y]$，$C_{S(n)}=g[f[C_n]]$。令 $C=\bigcup_{n\in\mathbb{N}}C_n$。$g$ 是单射，所以对 $x\in g[Y]$，满足 $g(y)=x$ 的 $y$ 只有一个，记作 $g^{-1}(x)$，它是从 $Y$ 到 $g[Y]$ 的双射 $y\mapsto g(y)$ 的逆函数在 $x$ 处的值。定义 $h\colon X\to Y$：$x\in C$ 时 $h(x)=f(x)$；$x\notin C$ 时 $x\notin C_0$，即 $x\in g[Y]$，令 $h(x)=g^{-1}(x)$。$h$ 由分离模式从 $X\times Y$ 中分出。

$h$ 是单射。设 $h(x)=h(x')$。$x$、$x'$ 都属于 $C$ 时，由 $f$ 是单射得 $x=x'$。都不属于 $C$ 时，$x=g(h(x))=g(h(x'))=x'$。剩下一个属于 $C$、一个不属于 $C$ 的情形，不妨设 $x\in C_n$，$x'\notin C$，则 $x'=g(h(x'))=g(h(x))=g(f(x))\in C_{S(n)}\subseteq C$，矛盾。

$h$ 是满射。设 $y\in Y$。如果 $g(y)\notin C$，那么 $h(g(y))=g^{-1}(g(y))=y$。如果 $g(y)\in C_n$，那么 $n\neq 0$，因为 $g(y)\in g[Y]$；由例 0.4.1，$n=S(m)$，于是有 $x\in C_m$ 使 $g(y)=g(f(x))$。$g$ 是单射，所以 $y=f(x)=h(x)$。
:::

这个定理称为 **Cantor–Bernstein 定理**（Cantor–Bernstein theorem），也称为 Schröder–Bernstein 定理。证明中的 $C_n$、$C$ 和 $h$ 都由公式确定，$g^{-1}(x)$ 是唯一的，所以没有用到选择。不小心的证明会以两种方式用到选择。一种是把元素按 $f$、$g$ 来回连成一条条路线，再逐条决定这条路线上用 $f$ 还是用 $g$ 的逆。在两头都无限延伸的路线和首尾相接的路线上，两种做法都行。没有规则而逐条决定，就是无穷多次选取。上面的证明用一条规则统一处理：$C$ 之外一律用 $g$ 的逆。另一种是先把 $X$ 和 $Y$ 良序化，再通过良序比较大小。这要用到第 3 章的良序定理（证明见第 6 章定理 6.1）。Bernstein 1897 年在 Halle 的 Cantor 讨论班上证明了这个定理。Borel 把证明收入他 1898 年的《函数论讲义》（*Leçons sur la théorie des fonctions*）。Dedekind 也给出了这个定理的一个证明。

在上面的例子中，$g[Y]=[0,1)$，所以 $C_0=\{1\}$，$C_1=\{1/2\}$，$C_2=\{1/4\}$，依此类推，$h$ 正是图 0.5.2 右边的双射。

由定理 0.5.8，$|X|<|Y|$ 也可以说成 $|X|\le|Y|$ 而 $|Y|\le|X|$ 不成立。$|X|<|Y|$ 和 $|Y|<|Z|$ 推出 $|X|<|Z|$。复合给出 $|X|\le|Z|$。如果 $X\approx Z$，那么 $|Z|\le|X|\le|Y|$，与 $|Y|\le|Z|$ 一起由定理 0.5.8 得到 $Y\approx Z$，矛盾。所以 Cantor 定理给出一列越来越大的集合：
$$
|\mathbb{N}|<|\mathcal{P}(\mathbb{N})|<|\mathcal{P}(\mathcal{P}(\mathbb{N}))|<\cdots.
$$
任意两个集合 $X$、$Y$ 是否总有 $|X|\le|Y|$ 或 $|Y|\le|X|$？这一命题与选择公理等价（第 6 章定理 6.4）；假设 ZF 相容，它不能在 ZF 中证明。没有选择公理时两个集合可能谁也不能单射进对方，第 20 章讨论这种情形。

## 实数集不可数

实数集比自然数集大多少？下面的定理说，实数集与 $\mathcal{P}(\mathbb{N})$ 等势。证明找出两个方向的单射，再用 Cantor–Bernstein 定理。从实数到 $\mathcal{P}(\mathbb{N})$ 的单射几乎是现成的：按第 0.4 节，实数是 $\mathbb{Q}$ 的子集，而 $\mathbb{Q}\approx\mathbb{N}$。反方向把 $A\subseteq\mathbb{N}$ 对应到一个和。$A$ 中的 $0$ 贡献 $2/3$，$1$ 贡献 $2/9$，$2$ 贡献 $2/27$，每个数的贡献是前一个数的三分之一。于是 $\{0\}$ 对应 $2/3$，$\{1\}$ 对应 $2/9$，$\{0,1\}$ 对应 $8/9$，$\varnothing$ 对应 $0$。每个数的贡献大于它后面所有数的贡献的总和，所以不同的子集给出不同的数。$A$ 无穷时这个和没有定义，证明用部分和组成的分割代替它。

::: {.theorem label="定理 0.5.9" title="实数集与自然数集的幂集等势〔ZF〕"}
$\mathbb{R}\approx\mathcal{P}(\mathbb{N})$，从而 $\mathbb{R}\approx\{0,1\}^{\mathbb{N}}$。$\mathbb{R}$ 是不可数集。
:::

::: {.proof}
由例 0.5.2，取定一个双射 $e\colon\mathbb{N}\to\mathbb{Q}$。每个实数都是 $\mathbb{Q}$ 的子集（定义 0.4.3），$x\mapsto e^{-1}[x]$ 是从 $\mathbb{R}$ 到 $\mathcal{P}(\mathbb{N})$ 的单射：$e$ 是满射，所以 $x=e[e^{-1}[x]]$。

再造从 $\mathcal{P}(\mathbb{N})$ 到 $\mathbb{R}$ 的单射。由递归定理，令 $u_0=1$，$u_{S(k)}=u_k/3$，这些都是正有理数，并且 $u_k=3u_{S(k)}$。对 $A\subseteq\mathbb{N}$，令 $s_A(0)=0$；$k\in A$ 时 $s_A(S(k))=s_A(k)+2u_{S(k)}$，$k\notin A$ 时 $s_A(S(k))=s_A(k)$。这是对 $\mathbb{N}\times\mathbb{Q}$ 上的函数 $(k,q)\mapsto(S(k),q+c)$ 用递归定理，起点是 $(0,0)$，其中 $c$ 在 $k\in A$ 时为 $2u_{S(k)}$，否则为 $0$。所得函数在 $k$ 处的值的第一个分量是 $k$，第二个分量记作 $s_A(k)$。$s_A(k)$ 随 $k$ 不减。对 $k$ 归纳得到 $s_A(k)\le 1-u_k$，归纳步用的是等式 $1-u_k+2u_{S(k)}=1-u_{S(k)}$。令
$$
x_A=\{q\in\mathbb{Q}:\text{有 }k\in\mathbb{N}\text{ 使 }q<s_A(k)\}.
$$
$x_A$ 是分割。首先，$-1<0=s_A(0)$，所以 $-1\in x_A$；每个 $s_A(k)<1$，所以 $1\notin x_A$。其次，$p<q\in x_A$ 推出 $p\in x_A$。最后，$q<s_A(k)$ 时，$q$ 与 $s_A(k)$ 的平均数属于 $x_A$ 并且大于 $q$。$s_A$ 由 $A$ 唯一确定，所以 $A\mapsto x_A$ 可以用分离模式从 $\mathcal{P}(\mathbb{N})\times\mathbb{R}$ 中分出。

设 $A\neq B$，$m$ 是只属于两者之一的最小的自然数，不妨设 $m\in A$，$m\notin B$。$A$ 与 $B$ 在小于 $m$ 的数上一致，对 $k\le m$ 归纳得 $s_A(m)=s_B(m)$，记作 $c$。令 $r=c+u_{S(m)}$。$s_A(S(m))=c+2u_{S(m)}>r$，所以 $r\in x_A$。另一方面 $s_B(S(m))=c$，对 $k\ge S(m)$ 归纳得到 $s_B(k)\le c+u_{S(m)}-u_k<r$，归纳步用同一个等式；$k\le S(m)$ 时 $s_B(k)\le c<r$。所以没有 $k$ 使 $r<s_B(k)$，$r\notin x_B$。因此 $x_A\neq x_B$。

由定理 0.5.8，$\mathbb{R}\approx\mathcal{P}(\mathbb{N})$。Cantor 定理之后已经说明 $\mathcal{P}(\mathbb{N})\approx\{0,1\}^{\mathbb{N}}$，并且 $\mathcal{P}(\mathbb{N})$ 不可数。如果 $\mathbb{R}$ 可数，由定理 0.5.5 第 2 条，$\mathcal{P}(\mathbb{N})$ 也可数，矛盾。
:::

证明中只取了一个双射 $e$，其余的对象都由公式确定。同一个证明还说明 $[0,1]\approx\mathbb{R}$：每个 $x_A$ 都含有全部负有理数，又包含于 $\{q\in\mathbb{Q}:q<1\}$，所以属于 $[0,1]$。于是 $|\mathbb{R}|\le|\mathcal{P}(\mathbb{N})|\le|[0,1]|\le|\mathbb{R}|$，由定理 0.5.8 得 $[0,1]\approx\mathbb{R}$。线段上的点与整条直线上的点一样多。

## 连续统假设

到这里出现的无穷集，有的与 $\mathbb{N}$ 等势，例如 $\mathbb{Z}$、$\mathbb{Q}$、$\mathbb{N}\times\mathbb{N}$，有的与 $\mathbb{R}$ 等势，例如 $[0,1]$、$\mathcal{P}(\mathbb{N})$ 和 $\{0,1\}^{\mathbb{N}}$。实数集也称为连续统。Cantor 在 1878 年猜测，实数集的每个子集或者可数，或者与 $\mathbb{R}$ 等势。下面的定义用本节的记号说出"中间没有别的大小"。

::: {.definition label="定义 0.5.4" title="连续统假设"}
**连续统假设**（continuum hypothesis）是这样的命题：不存在集合 $X$ 使 $|\mathbb{N}|<|X|<|\mathbb{R}|$。它记作 $\mathrm{CH}$。
:::

由定理 0.5.9，把其中的 $\mathbb{R}$ 换成 $\mathcal{P}(\mathbb{N})$，说的是同一件事。Cantor 1878 年的说法、用第 5 章的基数写出的说法与这个定义之间的关系，在第 21 章讨论。

Gödel 在 1938 年宣布、随后两年发表了证明：假设 ZFC 相容，$\mathrm{ZFC}+\mathrm{CH}$ 也相容。Cohen 在 1963 年证明：假设 ZFC 相容，$\mathrm{ZFC}+\neg\mathrm{CH}$ 也相容。所以假设 ZFC 相容，CH 独立于 ZFC（定义 0.1.9）。这两个结果属于第四部分：Gödel 用的是第 16 章的可构造宇宙，Cohen 用的是第 18 章讲的力迫法。CH 与选择公理的独立性有什么不同，第 21 章讨论。

本节的定理都在 ZF 中证明。下表列出本节提到而没有使用的几个命题。它们看上去同样基本，但假设 ZF 相容，它们都不能在 ZF 中证明。

| 命题 | 证明所用的原理 | 讨论的地方 |
| --- | --- | --- |
| 每个无穷集都有可数无穷子集 | 可数选择公理 | 第 2 章、第 7 章、第 20 章 |
| 可数多个可数集的并集可数 | 可数选择公理 | 第 2 章、第 7 章、第 19 章 |
| 任意两个集合 $X$、$Y$ 满足 $\lvert X\rvert\le\lvert Y\rvert$ 或 $\lvert Y\rvert\le\lvert X\rvert$ | 与选择公理等价 | 第 6 章定理 6.4，第 20 章 |
| 每个满射都有右逆 | 与选择公理等价 | 第 6 章定理 6.3 |

## Lean 形式化

本节的九个定理都有 Lean 的形式化证明。Cantor 定理和 Cantor–Bernstein 定理在只依赖 Lean 核心的库 `ACStrict` 中，其余七个在建立在 Mathlib 上的库 `AC` 中。

**命题怎样写。** 在 `AC` 中，集合写成类型。`X ≃ Y` 是从 `X` 到 `Y` 的双射连同它的逆函数，`X ↪ Y` 是从 `X` 到 `Y` 的单射。`Nonempty (X ≃ Y)` 说这样的双射存在，即 $X\approx Y$，`Nonempty (X ↪ Y)` 即 $|X|\le|Y|$。自然数 $n=\{0,\dots,n-1\}$ 写成 `Fin n`，$S(n)$ 写成 `Fin (n + 1)`。Mathlib 的 `Finite X` 定义为 `X` 与某个 `Fin n` 等势，这正是定义 0.5.2，无穷集写成 `¬ Finite X`。Mathlib 的 `Countable` 定义为存在到 `ℕ` 的单射，这是定理 0.5.5 中的一种说法，所以定义 0.5.3 另外写成 `AC.Sec05.IsCountable X`，即 `Finite X ∨ Nonempty (X ≃ ℕ)`。定理 0.5.5 中的 $X=\varnothing$ 写成 `IsEmpty X`。定理 0.5.1 第 3 条中的 $X\subseteq Y$ 和定理 0.5.6 中的各个 $A_n$ 都是同一个类型 `α` 的子集，`⋃ n, A n` 是它们的并。单射族是一个函数 `f`，`f n` 是从 $A_n$ 到 `ℕ` 的单射：

```lean
theorem isCountable_iUnion {α : Type u} (A : ℕ → Set α) (f : ∀ n, A n → ℕ)
    (hf : ∀ n, Function.Injective (f n)) : IsCountable (⋃ n, A n)
```

定义 0.5.4 是 `AC.Sec05.ContinuumHypothesis`，其中的 `X` 取在最低一层 `Type` 中。$|X|\le|\mathbb{R}|$ 的集合都与 $\mathbb{R}$ 的子集等势，所以这样写不损失什么。

**哪些证明沿用正文。** 定理 0.5.1、0.5.2、0.5.3、0.5.5、0.5.6 沿用正文的论证。抽屉原理对 $n$ 归纳。归纳步在被 $f$ 送到 $n$ 的那个 $j$ 处改取值 $f(S(n))$，其余与 $f$ 相同。这就是正文的 $f\circ\tau$。定理 0.5.3 归纳步中的 $f\cup\{(n,x)\}$ 是 Mathlib 的 `Fin.Embedding.snoc`。定理 0.5.6 用例 0.5.2 的 $J$，`AC.Sec05.J_injective` 照例中的比较证明它是单射，$k(x)$ 由 `Nat.find` 取最小的下标。定理 0.5.4 引用 Mathlib 的 `Nat.Subtype.orderIsoOfNat`，它的构造与正文相同：第 $0$ 项是最小元，下一项是比前一项大的元素中最小的一个。定理 0.5.9 引用 Mathlib 的 `Cardinal.mk_real`。由它和 `Cardinal.two_power_aleph0` 得到 $\mathbb{R}$ 的基数（第 5 章）等于 $2^{\aleph_0}$，再由 `Cardinal.mk_set` 化为 $\mathbb{R}\approx\mathcal{P}(\mathbb{N})$。$\{0,1\}^{\mathbb{N}}$ 写成 `ℕ → Fin 2`。$\mathbb{R}$ 不可数照正文由此推出：否则由定理 0.5.5，有从 $\mathbb{N}$ 到 $\mathcal{P}(\mathbb{N})$ 的满射，与 Mathlib 的 Cantor 定理 `Function.cantor_surjective` 矛盾。Mathlib 的实数是有理数的 Cauchy 序列（第 0.6 节）的等价类，不是定义 0.4.3 的分割，所以 $|\mathbb{R}|\le|\mathcal{P}(\mathbb{N})|$ 这一半经过有理数列。Mathlib 在这里为每个实数从它的等价类中取一个代表序列（`Cardinal.mk_quotient_le`）。这是对无穷多个等价类的选取，正文的证明没有这一步。反方向的单射把 0-1 序列 $u$ 送到 $\sum_n u(n)3^{-n}$，与 $s_A$ 是同一个三进制的想法。

**严格检查的两个定理。** 在 `ACStrict` 中，`X`、`Y` 仍是类型，它们的子集写成谓词。幂集 $\mathcal{P}(X)$ 写成谓词的类型 `X → Prop`，$\{x\}$ 是 `fun y => y = x`。函数写成图像，与第 1 章相同：`F x S` 读作 $f(x)=S$，`IsGraph F` 说对每个 `x` 恰有一个 `S` 使 `F x S` 成立。`ACStrict.IsInjection F` 说图像 `F` 是单射，`ACStrict.IsBijection F` 说它是双射。两边的类型可以在不同的层。定理 0.5.7 第 1 条的陈述和报告如下。对角线集合是 `fun x => ∀ S, F x S → ¬ S x`，证明不用排中律（第 30 章）。

```lean
theorem cantor (X : Type u) :
    ¬ ∃ F : X → (X → Prop) → Prop, IsGraph F ∧ ∀ S, ∃ x, F x S

/-- info: 'ACStrict.cantor' does not depend on any axioms -/
#guard_msgs in #print axioms cantor
```

Cantor–Bernstein 定理照正文证明。$C_n$ 由对 $n$ 的递归写成谓词 `ACStrict.cbStage`，$h$ 的图像是"$x\in C$ 并且 $f(x)=y$，或者 $x\notin C$ 并且 $g(y)=x$"。排中律是假设 `em`，用在两件事上：对 $x$ 判断 $x\in C$ 是否成立，说明 $h$ 是函数的图像和说明 $h$ 是满射时各用一次；由 $x\notin C_0$ 得到 $x\in g[Y]$。

```lean
theorem cantor_bernstein (em : ∀ p : Prop, p ∨ ¬p) {X : Type u} {Y : Type v}
    (hXY : ∃ F : X → Y → Prop, IsInjection F) (hYX : ∃ G : Y → X → Prop, IsInjection G) :
    ∃ H : X → Y → Prop, IsBijection H
```

**公理报告。** 公理报告列出一个证明直接或间接用到的 Lean 的公理，读法见第 1 章的"Lean 形式化"一节。三个严格检查的声明不依赖任何公理，所以它们的证明没有用 Lean 内置的选择公理 `Classical.choice`。`AC` 中定理 0.5.1 和 0.5.2 的报告也没有它，至多含与外延性有关的 `propext` 和 `Quot.sound`。其余各行的报告含 `Classical.choice`，因为证明所引的 Mathlib 定理和所用的自动推理大多经过它。有几步还直接用它。例如定理 0.5.5 中由单射造满射时，`Function.invFun` 用它取原像，而正文的原像是唯一的。这些报告不检查定理在 ZF 中可证。例如定理 0.5.3 的 Lean 证明照正文对 $n$ 归纳，没有经过从 $\mathbb{N}$ 到 $X$ 的单射。这一点要读证明本身才能看出，报告说明不了。标注〔ZF〕以正文的证明为准。

| 正文 | Lean 声明 | 文件 | 公理报告 |
| --- | --- | --- | --- |
| 定理 0.5.1 第 1 条 | `AC.Sec05.equinumerous_refl_symm_trans` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | `Quot.sound` |
| 定理 0.5.1 第 2 条 | `AC.Sec05.embedding_refl_trans` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | 不依赖任何公理 |
| 定理 0.5.1 第 3 条 | `AC.Sec05.embedding_of_subset_of_equiv` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | `Quot.sound` |
| 定理 0.5.2 第 1 条 | `AC.Sec05.pigeonhole` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | `propext` |
| 定理 0.5.2 第 2 条 | `AC.Sec05.eq_of_equiv_fin` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | `propext`、`Quot.sound` |
| 定理 0.5.2 第 3 条 | `AC.Sec05.nat_infinite` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | `propext`、`Quot.sound` |
| 定理 0.5.3 | `AC.Sec05.embedding_fin_of_infinite` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | 含 `Classical.choice` |
| 定理 0.5.4 | `AC.Sec05.finite_or_equiv_nat` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | 含 `Classical.choice` |
| 定理 0.5.5 第 1 条 | `AC.Sec05.isCountable_iff_embedding`，`AC.Sec05.embedding_iff_surjective` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | 含 `Classical.choice` |
| 定理 0.5.5 第 2 条 | `AC.Sec05.isCountable_of_embedding`，`AC.Sec05.finite_of_embedding`，`AC.Sec05.isCountable_subset`，`AC.Sec05.finite_subset` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | 含 `Classical.choice` |
| 定理 0.5.6 | `AC.Sec05.isCountable_iUnion` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | 含 `Classical.choice` |
| 定理 0.5.7 第 1 条 | `ACStrict.cantor` | [ACStrict/Cantor.lean](../lean/ACStrict/Cantor.lean) | 不依赖任何公理 |
| 定理 0.5.7 第 2 条 | `ACStrict.cantor_lt` | [ACStrict/Cantor.lean](../lean/ACStrict/Cantor.lean) | 不依赖任何公理 |
| 定理 0.5.8 | `ACStrict.cantor_bernstein` | [ACStrict/CantorBernstein.lean](../lean/ACStrict/CantorBernstein.lean) | 不依赖任何公理 |
| 定理 0.5.9 | `AC.Sec05.real_equiv_set_nat`，`AC.Sec05.real_equiv_binary_seq`，`AC.Sec05.real_not_isCountable` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | 含 `Classical.choice` |

## 文献注记

完整证明的出处：

- 等势、$|X|\le|Y|$ 和 $|X|<|Y|$：T. Button, *Set Theory: An Open Introduction*（Open Logic Project，Fall 2021 版）Section 5.7 的 Definition 5.11 和 Proposition 5.12，Section 5.8 的 Definition 5.14 和 Definition 5.15（记号是 $A\preceq B$ 和 $A\prec B$）。M. Bays, *B1.2 Set Theory*（牛津大学讲义，2026 年 Hilary 学期）Definition 6.6。
- 有限集、可数集的定义：F. Nagel, *Set theory and topology, Part I*（arXiv:1306.2934）Definition 3.57 与本节相同。A. Karagila, *Axiomatic Set Theory*（讲义，2025 年 11 月 18 日版）Definition 4.12 的有限集与本节相同，可数集定义为与 $\omega$ 的子集等势；Bays 的讲义 Definition 6.14 把可数定义为存在到 $\mathbb{N}$ 的单射。由定理 0.5.5，这些定义等价。
- 定理 0.5.2：Button 的书 Proposition 9.8 证明自然数不能单射到自己的真子集上，本节的证明是它的变形；同书 Proposition 14.5。T. Banakh, *Classical Set Theory: Theory of Sets and Classes*（arXiv:2006.01613，2026 年第 6 版）Lemma 43.1、Theorem 43.5 和 Theorem 43.6。Karagila 的讲义 Theorem 4.11。Dedekind 1888 年的定义：Button 的书 Definition 7.1。
- 定理 0.5.3：Banakh 的书 Theorem 43.7 证明了更一般的结论，对每个自然数 $n$ 和每个集合 $x$，$|n|\le|x|$ 或 $|x|\le|n|$。每个无穷集都有可数无穷子集要用可数选择，假设 ZF 相容它不能在 ZF 中证明：Button 的书 Section 16.5 的 Example 16.8 和 Theorem 16.9，那里引用 Cohen 1966 年的书第 138 页；Karagila 的讲义 Exercise 6.22。
- 定理 0.5.4 和定理 0.5.5：Nagel 的书 Lemma 3.67 用同样的递归排列 $\mathbb{N}$ 的无穷子集；Bays 的讲义 Theorem 6.15 和 Corollary 6.16；Banakh 的书 Corollary 43.9，以及 Proposition 42.7 第 2 条由满射取最小的原像得到单射。R. Hammack, *Book of Proof*（第 3 版，2018 年，Edition 3.4）Theorem 14.8。
- 例 0.5.1 和例 0.5.2：$\mathbb{N}$ 到 $\mathbb{Z}$ 的双射见 Button 的书 Example 5.5；$\mathbb{N}\times\mathbb{N}$ 可数见 Bays 的讲义 Lemma 6.23 和 Nagel 的书 Proposition 3.68，后者对另一个配对函数用同样的比较证明单射性；有理数可数见 Hammack 的书 Theorem 14.4。
- 定理 0.5.6 和可数并：Button 的书 Example 16.10 和 Theorem 16.11，那里指出 Theorem 16.11 用可数选择取定一列满射，并引 Feferman 和 Lévy 1963 年的结果说明这不能在 ZF 中避免；Bays 的讲义 Theorem 9.11 之后的 Remark；Karagila 的讲义 Theorem 7.18 之后的 Remark 说，$\mathbb{R}$ 是可数多个可数集的并集与 ZF 相容。Banakh 的书 Proposition 43.20 证明有限多个可数集的并集可数，Remark 43.21 指出他的不含选择公理的公理系统推不出可数多个的情形。
- 定理 0.5.7 和对角线论证：Button 的书 Theorem 5.9、Theorem 5.10 和 Theorem 5.16；Hammack 的书 Theorem 14.7；Banakh 的书 Theorem 42.10 和 Corollary 42.11；Bays 的讲义 Theorem 6.21。特征函数给出的双射：Button 的书 Lemma 15.5，Bays 的讲义 Proposition 6.20。历史：J. Ferreirós, "The Early Development of Set Theory"（*Stanford Encyclopedia of Philosophy*，2025 年 12 月修订）第 1 节和第 2 节，Cantor 1892 年的文章是 "Über eine elementare Frage der Mannigfaltigkeitslehre"，*Jahresbericht der Deutschen Mathematiker-Vereinigung* 第 1 卷第 75 至 78 页。
- 定理 0.5.8：Hammack 的书 Section 14.4 的 Theorem 14.10 用同样的集合 $C$（那里记作 $G$）构造双射。Button 的书 Section 7.5 给出 Dedekind 用闭包的证明；同书 Section 14.2 给出借助基数的证明，并指出它依赖良序定理（他书中的 Well-Ordering），而 Section 7.5 的证明不需要。Banakh 的书 Theorem 42.6 和 Bays 的讲义 Theorem 6.9 给出另外两种构造，后者用 Tarski 不动点定理；$<$ 的传递性见 Bays 的讲义 Corollary 6.10。历史：J. J. O'Connor 和 E. F. Robertson 在 MacTutor 数学史档案中的 Felix Bernstein 传记；Dedekind 的证明另见 Ferreirós 的条目第 2 节。
- 定理 0.5.9：Button 的书 Theorem 15.7 给出同样的思路，即两个方向的单射加上 Schröder–Bernstein 定理，两个单射留作 Problem 15.3。Hammack 的书 Theorem 14.11 用十进制小数写出两个单射：从 $\mathcal{P}(\mathbb{N})$ 到 $[0,1)$ 的单射在属于 $X$ 的位置上写数字 $1$，与本节的 $s_A$ 用的是同一个想法，本节改用三进制和分割，以免用到小数表示的唯一性。Bays 的讲义 Exercise 6.24。
- 连续统假设：Cantor 1878 年的猜测见 Ferreirós 的条目第 2 节；Banakh 的书 Section 47 用 $|\omega|<|x|<|\mathcal{P}(\omega)|$ 陈述它。Gödel 和 Cohen 的结果：P. Koellner, "The Continuum Hypothesis"（*Stanford Encyclopedia of Philosophy*，2013 年）Section 1.1 的 Theorem 1.1 和 Theorem 1.2；Bays 的讲义 Fact 9.13；Button 的书 Section 15.4。
