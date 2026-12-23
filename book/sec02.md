# 第 0.2 节 ZF 公理

一个村子里有一位理发师，他立下规矩：村里凡是不给自己刮脸的人，他都给刮；给自己刮脸的人，他一概不刮。他给不给自己刮脸？如果他给自己刮，他就是给自己刮脸的人，按规矩他不该刮；如果他不给自己刮，他就是不给自己刮脸的人，按规矩他应该刮。两种回答都违反规矩，所以这样的理发师不可能存在。

把满足某个条件的东西全部收在一起，看上去总能得到一个集合。上面的推理说明这样做会出问题。集合的元素可以是集合，所以可以问一个集合是不是它自己的元素，也就是属不属于自己。假如全体不属于自己的集合组成一个集合，那么问这个集合属不属于自己，就像问理发师给不给自己刮脸，两种回答都导致矛盾。所以集合论不能允许任意收集，要明确规定哪些集合存在。

第 0.1 节说过，集合论的公理系统 ZF 是集合论语言中的一个理论。它的公理就是这样的规定：有一条说明两个集合什么时候相等，有一条排除某些集合，其余的断言某些集合存在，多数是由已有的集合得到新的集合。本节逐条给出这些公理和它们给出的集合，最后说明上面的矛盾在 ZF 中为什么不再出现。

公式都写在集合论的语言中（例 0.1.1），只用 $\in$ 和等号，并使用第 0.1 节的缩写，例如 $x\notin y$ 和 $\forall x\in y\,\varphi$。每条公理都是一个句子。

## 外延与空集

集合由它的元素决定。**外延公理**（axiom of extensionality）说，元素相同的两个集合相等：
$$
\forall x\,\forall y\,\bigl(\forall z\,(z\in x\leftrightarrow z\in y)\to x=y\bigr).
$$

如果 $x$ 的每个元素都是 $y$ 的元素，就称 $x$ 是 $y$ 的**子集**（subset），记作 $x\subseteq y$。它是公式 $\forall z\,(z\in x\to z\in y)$ 的缩写，例 0.1.9 把它作为新的关系符号加进了语言。用这个记号，外延公理说：$x\subseteq y$ 并且 $y\subseteq x$ 时 $x=y$。证明两个集合相等，通常就是分别证明这两个包含关系。$y$ 的子集中不等于 $y$ 的那些称为 $y$ 的**真子集**（proper subset），记作 $x\subsetneq y$。

**空集公理**（empty set axiom）说，有一个集合没有元素：
$$
\exists x\,\forall y\,(y\notin x).
$$

许多集合是这样描述的："它的元素恰好是满足某个条件的那些集合"。条件用一个公式 $\varphi(z)$ 写出。$\varphi$ 除 $z$ 之外还可以有别的自由变元，这些变元称为**参数**（parameter）。下面的定理说，满足这种描述的集合至多有一个。它对参数的每一组取值都成立，也就是在定理中的公式前面再对参数加上全称量词。

::: {.theorem label="定理 0.2.1" title="由元素描述的集合至多有一个〔ZF〕"}
设 $\varphi(z)$ 是公式，变元 $y$ 和 $y'$ 不在其中出现。则
$$
\forall y\,\forall y'\,\Bigl(\bigl(\forall z\,(z\in y\leftrightarrow\varphi(z))\wedge\forall z\,(z\in y'\leftrightarrow\varphi(z))\bigr)\to y=y'\Bigr).
$$
:::

::: {.proof}
设 $y$ 和 $y'$ 都满足条件。对每个 $z$，$z\in y$ 当且仅当 $\varphi(z)$，当且仅当 $z\in y'$。所以 $y$ 和 $y'$ 有相同的元素，由外延公理，$y=y'$。
:::

取 $\varphi(z)$ 为 $z\neq z$，条件 $\forall z\,(z\in y\leftrightarrow z\neq z)$ 说的是 $y$ 没有元素。由空集公理和定理 0.2.1，恰有一个集合没有元素。它称为**空集**（empty set），记作 $\varnothing$。例 0.1.9 加入常元 $\varnothing$ 时需要的正是这一点。

::: {.example label="例 0.2.1" title="空集的子集"}
对每个集合 $X$，$\varnothing\subseteq X$：要验证的是对每个 $z$，$z\in\varnothing\to z\in X$，而 $z\in\varnothing$ 从不成立，所以这个蕴含式总成立。反过来，如果 $X\subseteq\varnothing$，那么 $X$ 的元素都是 $\varnothing$ 的元素，$X$ 没有元素，由定理 0.2.1，$X=\varnothing$。所以空集只有一个子集，就是它自己。
:::

## 配对、并集与幂集

这三条公理各由已有的集合给出一个新的集合。由定理 0.2.1，新的集合由已有的集合唯一确定，所以可以按定义 0.1.10 为它引入记号。由定理 0.1.7，用这些记号写成的句子都可以译回只含 $\in$ 的句子，ZF 能证明的只含 $\in$ 的句子也不因此增多。

**配对公理**（axiom of pairing）：
$$
\forall a\,\forall b\,\exists p\,\forall z\,(z\in p\leftrightarrow z=a\vee z=b).
$$
这个 $p$ 的元素恰好是 $a$ 和 $b$，称为 $a$ 与 $b$ 的**无序对**（unordered pair），记作 $\{a,b\}$。只有一个元素 $a$ 的集合称为 $a$ 的**单元素集**（singleton），记作 $\{a\}$，它的存在由取 $b=a$ 的配对公理得到（定理 0.2.2）。区分两个分量先后的有序对在第 0.3 节定义。

::: {.example label="例 0.2.2" title="无序对"}
设 $a$、$b$ 是集合。$\{a,b\}$ 和 $\{b,a\}$ 的元素都恰好是 $a$ 和 $b$，由外延公理，$\{a,b\}=\{b,a\}$。同样，$\{a,a\}=\{a\}$。所以列举元素时，顺序和重复都不影响得到的集合。

由空集出发用配对公理，得到 $\{\varnothing\}$。它与 $\varnothing$ 不同：$\varnothing$ 没有元素，$\{\varnothing\}$ 有一个元素 $\varnothing$。
:::

**并集公理**（axiom of union）：
$$
\forall x\,\exists u\,\forall z\,\bigl(z\in u\leftrightarrow\exists y\,(y\in x\wedge z\in y)\bigr).
$$
这个 $u$ 的元素恰好是 $x$ 的元素的元素，称为 $x$ 的**并集**（union）。一个集合的元素本身要被当作集合来用时，常用花体字母表示这个集合，例如 $\mathcal{A}$；它的并集记作 $\bigcup\mathcal{A}$，$z\in\bigcup\mathcal{A}$ 当且仅当 $z$ 属于 $\mathcal{A}$ 的某个元素。两个集合的并集定义为 $a\cup b=\bigcup\{a,b\}$，它的元素恰好是 $a$ 的元素和 $b$ 的元素。三个集合组成的集合定义为 $\{a,b,c\}=\{a,b\}\cup\{c\}$；一般地，$\{a_1,\dots,a_n\}$ 定义为 $\{a_1,\dots,a_{n-1}\}\cup\{a_n\}$，它的元素恰好是 $a_1,\dots,a_n$。

::: {.example label="例 0.2.3" title="并集"}
设 $a$、$b$、$c$ 是集合，$\mathcal{A}=\{\{a,b\},\{b,c\}\}$。$z\in\bigcup\mathcal{A}$ 当且仅当 $z\in\{a,b\}$ 或 $z\in\{b,c\}$，即 $z$ 是 $a$、$b$、$c$ 之一，所以 $\bigcup\mathcal{A}=\{a,b,c\}$。另外两个极端情形：$\bigcup\{a\}=a$，因为 $\{a\}$ 唯一的元素是 $a$；$\bigcup\varnothing=\varnothing$，因为 $\varnothing$ 没有元素可供 $z$ 属于。
:::

**幂集公理**（power set axiom）：
$$
\forall x\,\exists p\,\forall y\,(y\in p\leftrightarrow y\subseteq x).
$$
这个 $p$ 的元素恰好是 $x$ 的全部子集，称为 $x$ 的**幂集**（power set）。集合 $X$ 的幂集记作 $\mathcal{P}(X)$。幂集公理只说全体子集组成一个集合，不说有哪些子集。下面的分离模式保证，用一个公式（可以带参数）从集合 $X$ 中分出的部分都是集合，因而都是 $\mathcal{P}(X)$ 的元素。

::: {.example label="例 0.2.4" title="幂集"}
由例 0.2.1，空集只有一个子集，所以 $\mathcal{P}(\varnothing)=\{\varnothing\}$。设 $a\neq b$。$\{a,b\}$ 的子集的元素只能取自 $a$ 和 $b$，于是子集恰有 $\varnothing$、$\{a\}$、$\{b\}$、$\{a,b\}$ 四个，它们互不相同，所以
$$
\mathcal{P}(\{a,b\})=\{\varnothing,\{a\},\{b\},\{a,b\}\}.
$$
:::

## 分离模式与替换模式

前面的公理各是一个句子。下面两项各是一族句子，每个公式对应其中一条。这样的一族公理称为**公理模式**（axiom schema）。

**分离模式**（axiom schema of separation）也称分离公理（axiom of separation）。对每个公式 $\varphi(x,p_1,\dots,p_n)$，只要变元 $Y$ 不在其中出现，下面的句子就是一条公理：
$$
\forall p_1\cdots\forall p_n\,\forall X\,\exists Y\,\forall x\,\bigl(x\in Y\leftrightarrow x\in X\wedge\varphi(x,p_1,\dots,p_n)\bigr).
$$
它说，从已有的集合 $X$ 中，可以把满足 $\varphi$ 的元素分出来组成一个集合。由定理 0.2.1，这个集合是唯一的，记作 $\{x\in X:\varphi(x)\}$，参数不写出来。$Y$ 不许出现在 $\varphi$ 中。如果取 $\varphi(x)$ 为 $x\notin Y$，这样一条"公理"就说存在 $Y$，使得 $X$ 的每个元素 $x$ 都满足 $x\in Y\leftrightarrow x\notin Y$，$X$ 非空时这是矛盾。

::: {.example label="例 0.2.5" title="分离"}
设 $a$、$b$、$c$ 是三个不同的集合，$X=\mathcal{P}(\{a,b,c\})$。"$x$ 恰有两个元素"可以写成公式
$$
\varphi(x):\quad \exists u\,\exists v\,\bigl(u\neq v\wedge\forall w\,(w\in x\leftrightarrow w=u\vee w=v)\bigr).
$$
于是 $\{x\in X:\varphi(x)\}=\{\{a,b\},\{a,c\},\{b,c\}\}$。公式 $c\in x$ 以 $c$ 为参数，$\{x\in X:c\in x\}=\{\{c\},\{a,c\},\{b,c\},\{a,b,c\}\}$。
:::

用分离模式可以定义集合 $a$ 与 $b$ 的**交集**（intersection）$a\cap b=\{x\in a:x\in b\}$ 和**差集**（difference）$a\setminus b=\{x\in a:x\notin b\}$。对非空集合 $\mathcal{A}$，由属于 $\mathcal{A}$ 的每个元素的那些集合组成的集合称为 $\mathcal{A}$ 的交集，记作 $\bigcap\mathcal{A}$。下面的定理说，这些运算的结果都存在，并且各只有一个。

::: {.theorem label="定理 0.2.2" title="集合的基本运算〔ZF〕"}
设 $a$、$b$ 是集合，$\mathcal{A}$ 是非空集合。下面每一条描述都恰有一个集合满足：

1. 唯一的元素是 $a$；
2. 元素恰好是 $a$ 的元素和 $b$ 的元素；
3. 元素恰好是 $a$ 和 $b$ 共同的元素；元素恰好是 $a$ 中不属于 $b$ 的元素；
4. 元素恰好是属于 $\mathcal{A}$ 的每个元素的那些集合。

这些集合依次是 $\{a\}$、$a\cup b$、$a\cap b$、$a\setminus b$ 和 $\bigcap\mathcal{A}$。
:::

::: {.proof}
每条描述都写成"$z\in s$ 当且仅当 $\varphi(z)$"的形式，由定理 0.2.1，满足它的集合至多一个。下面证明存在。

(1) 由配对公理，取 $b$ 为 $a$，有集合 $p$ 使得 $z\in p$ 当且仅当 $z=a$ 或 $z=a$，也就是当且仅当 $z=a$。

(2) 由配对公理，$\{a,b\}$ 是集合；由并集公理，$\bigcup\{a,b\}$ 是集合。$z\in\bigcup\{a,b\}$ 当且仅当 $z$ 属于 $\{a,b\}$ 的某个元素，即 $z\in a$ 或 $z\in b$。

(3) 对集合 $a$ 用分离模式，公式分别取 $x\in b$ 和 $x\notin b$，$b$ 是参数。

(4) $\mathcal{A}$ 非空，取它的一个元素 $c$。对集合 $c$ 用分离模式，公式取 $\forall y\,(y\in\mathcal{A}\to x\in y)$，$\mathcal{A}$ 是参数，得到集合 $s$。如果 $z$ 属于 $\mathcal{A}$ 的每个元素，那么特别地 $z\in c$，所以 $z\in s$；反过来，$s$ 的元素都属于 $\mathcal{A}$ 的每个元素。所以 $s$ 满足第 4 条描述。由唯一性，$s$ 不依赖 $c$ 的取法。
:::

$\mathcal{A}$ 为空时，"属于 $\mathcal{A}$ 的每个元素"对每个集合都空洞地成立，满足第 4 条描述的集合要以全体集合为元素。本节最后的定理 0.2.4 说明这样的集合不存在，所以定理要求 $\mathcal{A}$ 非空。

::: {.example label="例 0.2.6" title="交集与差集"}
设 $a$、$b$、$c$ 是三个不同的集合。$\{a,b\}\cap\{b,c\}=\{b\}$，$\{a,b\}\setminus\{b,c\}=\{a\}$，而 $\{b,c\}\setminus\{a,b\}=\{c\}$，所以差集与两个集合的先后有关。取 $\mathcal{A}=\{\{a,b\},\{b,c\}\}$，同时属于 $\{a,b\}$ 和 $\{b,c\}$ 的只有 $b$，所以 $\bigcap\mathcal{A}=\{b\}$；一般地，$\bigcap\{x,y\}=x\cap y$。再加入 $\{c,a\}$：三个集合 $\{a,b\}$、$\{b,c\}$、$\{c,a\}$ 没有共同的元素，所以 $\bigcap\{\{a,b\},\{b,c\},\{c,a\}\}=\varnothing$。
:::

**替换模式**（axiom schema of replacement）也称替换公理（axiom of replacement）。对每个公式 $\psi(x,y,p_1,\dots,p_n)$，只要变元 $Y$ 不在其中出现，下面的句子就是一条公理：
$$
\forall p_1\cdots\forall p_n\,\forall X\,\Bigl(\forall x\in X\,\exists!y\,\psi(x,y,p_1,\dots,p_n)\to\exists Y\,\forall y\,\bigl(y\in Y\leftrightarrow\exists x\in X\,\psi(x,y,p_1,\dots,p_n)\bigr)\Bigr).
$$
前提说，$X$ 的每个元素 $x$ 恰好对应一个使 $\psi(x,y)$ 成立的 $y$，把这个 $y$ 记作 $F(x)$。结论说，全体 $F(x)$ 组成一个集合，记作 $\{F(x):x\in X\}$。这里的 $F$ 不是集合，也不是语言中的符号，$F(x)$ 只是"使 $\psi(x,y)$ 成立的那个 $y$"的简写。作为集合的函数在第 0.3 节定义。

::: {.example label="例 0.2.7" title="替换"}
设 $a$、$b$、$c$ 是集合，$X=\{a,b,c\}$，$\psi(x,y)$ 为 $\forall w\,(w\in y\leftrightarrow w=x)$，即"$y$ 唯一的元素是 $x$"。$X$ 的每个元素 $x$ 恰好对应一个这样的 $y$，就是 $\{x\}$。替换模式给出集合 $\{\{a\},\{b\},\{c\}\}$。
:::

这个集合不用替换模式也能得到：它的元素都是 $X$ 的子集，可以用分离模式从 $\mathcal{P}(X)$ 中分出来。两个模式的差别在于，分离模式只能从已有的集合中分出一部分，替换模式给出的 $F(x)$ 却不必属于事先知道的任何一个集合。序数和基数的理论要用超限递归展开，这离不开替换模式（第 5 章）。

## 无穷公理

对集合 $x$，集合 $x\cup\{x\}$ 称为 $x$ 的**后继**（successor），它的元素是 $x$ 的元素，再加上 $x$ 本身。一个集合如果含有 $\varnothing$，并且每当含有 $x$ 就含有 $x$ 的后继，就称为**归纳集**（inductive set）。

**无穷公理**（axiom of infinity）说，归纳集存在。任何一个归纳集都含有空集，也就含有空集的后继、这个后继的后继，等等。图 0.2.1 画出其中的前四个集合。

![图 0.2.1 从空集出发，每一步取后继，得到的前四个集合。四个点从左到右依次是空集、空集的后继、再下一个后继、再下一个后继，每个点旁边写着这个集合。箭头表示属于关系，起点是终点的元素。每个点的元素恰好是它左边的全部点：最左边的点没有元素，最右边的点有三个元素。前三个点和它们之间的箭头，就是图 0.1.2 左边的结构。](../figures/svg/sec02-successors.svg)

写成公式，无穷公理是
$$
\exists I\,\bigl(\varnothing\in I\wedge\forall x\in I\,(x\cup\{x\}\in I)\bigr).
$$
这个句子用了 $\varnothing$、$\cup$ 和单元素集的记号。ZF 的公理是只含 $\in$ 的句子，无穷公理取下面的写法，它直接写出"$o$ 没有元素"和"$s$ 的元素恰好是 $x$ 的元素和 $x$ 本身"：
$$
\exists I\,\Bigl(\exists o\in I\,\forall z\,(z\notin o)\wedge\forall x\in I\,\exists s\in I\,\forall z\,(z\in s\leftrightarrow z\in x\vee z=x)\Bigr).
$$
由外延公理，这样的 $o$ 就是 $\varnothing$，这样的 $s$ 就是 $x\cup\{x\}$。所以在有空集公理、配对公理和并集公理时，两种写法可以互相推出：前一种写法中的 $\varnothing$ 和 $x\cup\{x\}$ 可以取作后一种写法中的 $o$ 和 $s$，反过来，后一种写法给出的 $o$ 和 $s$ 等于 $\varnothing$ 和 $x\cup\{x\}$。

::: {.example label="例 0.2.8" title="归纳集的前几个元素"}
设 $I$ 是归纳集。$\varnothing\in I$，所以它的后继 $\varnothing\cup\{\varnothing\}=\{\varnothing\}$ 属于 $I$；于是 $\{\varnothing\}\cup\{\{\varnothing\}\}=\{\varnothing,\{\varnothing\}\}$ 属于 $I$；再下一步，
$$
\{\varnothing,\{\varnothing\}\}\cup\bigl\{\{\varnothing,\{\varnothing\}\}\bigr\}=\bigl\{\varnothing,\{\varnothing\},\{\varnothing,\{\varnothing\}\}\bigr\}
$$
也属于 $I$。图 0.2.1 画出这四个集合。它们互不相同：由例 0.2.2，$\varnothing\neq\{\varnothing\}$，所以第三个集合有两个元素，与前两个都不同；于是第四个集合的三个元素互不相同，它有三个元素，与前三个都不同。四个集合依次有零、一、二、三个元素。

前三个集合连同它们之间的属于关系，正是例 0.1.5 中的结构 $\mathcal{M}_1$，只是把 $0$、$1$、$2$ 换成了 $\varnothing$、$\{\varnothing\}$、$\{\varnothing,\{\varnothing\}\}$。
:::

这样一步一步做下去，每个新的集合都与前面的不同，归纳集含有它们全部。所以无穷公理断言存在一个有无穷多个元素的集合，无穷集的精确定义在第 0.5 节。公理只说有归纳集，不指明是哪一个。用分离模式可以从任何一个归纳集中分出最小的归纳集，第 0.4 节由它构造自然数集。

## 正则公理

除外延公理外，前面的公理都断言某些集合存在，最后一条相反，它排除一些集合。**正则公理**（axiom of regularity）也称基础公理（axiom of foundation），它说：每个非空集合都有一个元素，这个元素与这个集合没有公共元素。图 0.2.2 用它检验三个小集合。

![图 0.2.2 用正则公理检验三个小集合。箭头的含义同图 0.2.1，起点是终点的元素。框出的是被检验的集合，框内的点是它的元素。左边的集合有两个元素，空集和空集的后继；没有箭头从框内指向空集，空集外面的圆圈表示它就是正则公理要求的那个元素。中间是唯一的元素就是自己的集合 a。右边是互相属于的 a 和 b，被检验的集合是它们的无序对。中间和右边框内的每个点都有从框内指来的箭头，正则公理不成立，所以 ZF 中没有这样的集合。](../figures/svg/sec02-regularity.svg)

写成公式，正则公理是
$$
\forall x\,\Bigl(\exists y\,(y\in x)\to\exists y\,\bigl(y\in x\wedge\neg\exists z\,(z\in y\wedge z\in x)\bigr)\Bigr).
$$
其中的 $y$ 就是正则公理要求的元素，它与 $x$ 没有公共元素，即 $y\cap x=\varnothing$。

::: {.example label="例 0.2.9" title="检验正则公理"}
取 $x=\{\varnothing,\{\varnothing\}\}$，即图 0.2.2 左边的集合。它的元素 $\varnothing$ 没有元素，与 $x$ 没有公共元素，正则公理要求的 $y$ 可以取 $\varnothing$。元素 $\{\varnothing\}$ 不行，它的元素 $\varnothing$ 也属于 $x$。

例 0.1.5 中的结构 $\mathcal{M}_2$ 的论域只有一个元素 $a$，并且 $a$ 属于 $a$。在这个结构中正则公理不成立：取 $x$ 为 $a$，它唯一的元素 $a$ 与它有公共元素 $a$，这是图 0.2.2 中间的情形。所以 $\mathcal{M}_2$ 不是 ZF 的模型。同一个例子中的 $\mathcal{M}_1$ 满足正则公理：它有元素的两个点 $1$ 和 $2$，都以没有元素的 $0$ 为元素。
:::

::: {.theorem label="定理 0.2.3" title="没有集合属于自己〔ZF〕"}
对每个集合 $x$，$x\notin x$。
:::

::: {.proof}
设 $x$ 是集合。由配对公理，$\{x\}$ 是集合，它非空，唯一的元素是 $x$。由正则公理，$\{x\}$ 有一个元素与 $\{x\}$ 没有公共元素，这个元素只能是 $x$，所以 $x$ 与 $\{x\}$ 没有公共元素。假如 $x\in x$，那么 $x$ 就是 $x$ 与 $\{x\}$ 的一个公共元素，矛盾。所以 $x\notin x$。
:::

同样的办法排除互相属于的两个集合：如果 $a\in b$ 并且 $b\in a$，把正则公理用于 $\{a,b\}$，它的两个元素 $a$ 和 $b$ 各与它有一个公共元素，矛盾。更长的属于循环 $x_1\in x_2\in\cdots\in x_n\in x_1$ 也这样排除。图 0.2.2 的中间是属于自己的集合中最简单的一个，右边是互相属于的两个集合。

## 每条公理构造的集合

下表列出每条公理由什么得到什么。

| 公理 | 由什么出发 | 得到的集合 |
| --- | --- | --- |
| 外延公理 | | 不构造集合，规定两个集合何时相等 |
| 空集公理 | 无 | $\varnothing$ |
| 配对公理 | 集合 $a$、$b$ | $\{a,b\}$ |
| 并集公理 | 集合 $\mathcal{A}$ | $\bigcup\mathcal{A}$ |
| 幂集公理 | 集合 $X$ | $\mathcal{P}(X)$ |
| 分离模式 | 集合 $X$，公式 $\varphi$ | $\{x\in X:\varphi(x)\}$ |
| 替换模式 | 集合 $X$，使 $X$ 的每个元素恰好对应一个 $y$ 的公式 $\psi$ | $\{F(x):x\in X\}$ |
| 无穷公理 | 无 | 某一个归纳集 |
| 正则公理 | | 不构造集合，排除属于自己的集合和属于循环 |

从空集公理到替换模式，公理断言存在的集合都用"它的元素恰好是……"来描述，由定理 0.2.1 是唯一的，所以各有记号。无穷公理只说有归纳集，不指明是哪一个。组合使用这些公理，得到定理 0.2.2 中的集合，也得到第 0.3 节的有序对和函数、第 0.4 节的各种数：它们都是由这些公理一步一步造出的集合。

::: {.definition label="定义 0.2.1" title="ZF"}
$\mathrm{ZF}$ 是集合论语言中的理论，它的公理是外延公理、空集公理、配对公理、并集公理、幂集公理、无穷公理、正则公理，以及分离模式和替换模式对每个公式给出的公理。
:::

名称 ZF 取自 Zermelo 和 Fraenkel，这个公理系统的形成经过见第 4 章。第 1 章的选择公理不在其中，加上它得到 ZFC。

这九项公理有重复的地方。空集公理可以由无穷公理推出：按只含 $\in$ 的写法，无穷公理说的集合 $I$ 有一个没有元素的元素 $o$。配对公理也可以由其余公理推出，分离模式可以由空集公理和替换模式推出（第 4 章定理 4.3）。所以有的书列出的公理比这里少，但能证明的定理与这里相同。

## 集合与真类

开头的理发师对应一条看上去很自然的原则：对每个公式 $\varphi(x)$，有一个集合恰好以满足 $\varphi$ 的集合为元素，
$$
\exists y\,\forall x\,\bigl(x\in y\leftrightarrow\varphi(x)\bigr),
$$
其中 $y$ 不在 $\varphi$ 中出现。这条原则称为**概括原则**（unrestricted comprehension），它不是 ZF 的公理。取 $\varphi(x)$ 为 $x\notin x$，得到的实例说存在 $y$ 使得 $\forall x\,(x\in y\leftrightarrow x\notin x)$；把 $x$ 取为 $y$，得到 $y\in y\leftrightarrow y\notin y$，这不可能。所以一个理论只要含有这一条实例，就是不相容的（定义 0.1.5）。这个论证称为 **Russell 悖论**（Russell's paradox），Russell 在 1901 年发现了它，它在集合论历史中的位置见第 4 章。把"$y$ 给 $x$ 刮脸"读作 $x\in y$，理发师的规矩就是 $\forall x\,(x\in y\leftrightarrow x\notin x)$，开头的推理就是这里的推理。

ZF 没有概括原则，只有分离模式，它只允许从已有的集合中分出满足条件的元素。同样的论证在 ZF 中不导致矛盾，它证明了下面的定理：全体集合不组成集合，全体不属于自己的集合也不组成集合。

::: {.theorem label="定理 0.2.4" title="没有以全体集合为元素的集合〔ZF〕"}
1. 没有集合恰好以不属于自己的集合为元素：$\neg\exists y\,\forall x\,(x\in y\leftrightarrow x\notin x)$。
2. 对每个集合 $A$，集合 $R_A=\{x\in A:x\notin x\}$ 不是 $A$ 的元素。
3. 没有集合以全体集合为元素：$\neg\exists y\,\forall x\,(x\in y)$。
:::

::: {.proof}
(1) 如果 $y$ 满足 $\forall x\,(x\in y\leftrightarrow x\notin x)$，把 $x$ 取为 $y$，得到 $y\in y\leftrightarrow y\notin y$，矛盾。

(2) 由分离模式，$R_A$ 是集合。假设 $R_A\in A$。按 $R_A$ 的定义，$R_A\in R_A$ 当且仅当 $R_A\in A$ 并且 $R_A\notin R_A$。已经假设了 $R_A\in A$，所以 $R_A\in R_A$ 当且仅当 $R_A\notin R_A$，矛盾。所以 $R_A\notin A$。

(3) 假设集合 $y$ 以全体集合为元素。由分离模式，$R_y$ 是集合，所以 $R_y\in y$；由 (2)，$R_y\notin y$，矛盾。
:::

第 2 条说，每个集合 $A$ 都缺少至少一个集合，即 $R_A$。证明只用了分离模式，没有用正则公理。在 ZF 中，由定理 0.2.3，没有集合属于自己，所以 $R_A$ 就是 $A$，第 2 条说的是 $A\notin A$。但避开 Russell 悖论的是分离模式，不是正则公理：去掉正则公理，定理 0.2.4 照样成立。

::: {.example label="例 0.2.10" title="缺少的集合"}
取 $A=\{\varnothing,\{\varnothing\}\}$。$\varnothing\notin\varnothing$；$\{\varnothing\}\notin\{\varnothing\}$，因为 $\{\varnothing\}$ 唯一的元素是 $\varnothing$，而 $\varnothing\neq\{\varnothing\}$。所以 $R_A=A$。$A$ 不是 $A$ 的元素：$A$ 有两个元素，既不等于没有元素的 $\varnothing$，也不等于只有一个元素的 $\{\varnothing\}$。这与定理 0.2.4 的第 2 条一致。
:::

全体集合不组成集合，可是"全体集合""全体不属于自己的集合"这样的说法仍然方便。ZF 把它们看作公式的简写。

::: {.definition label="定义 0.2.2" title="类与真类"}
设 $\varphi(x)$ 是公式，可以有参数。记号 $\{x:\varphi(x)\}$ 称为一个**类**（class），"$a$ 属于类 $\{x:\varphi(x)\}$"是 $\varphi(a)$ 的另一种说法。如果有集合 $y$ 使得 $\forall x\,(x\in y\leftrightarrow\varphi(x))$，就说这个类是集合，并把它与 $y$ 看作同一个对象；由定理 0.2.1，这样的 $y$ 至多有一个。否则称这个类是**真类**（proper class）。
:::

每个集合 $A$ 都是类 $\{x:x\in A\}$。类不是 ZF 的对象，量词只取遍集合，关于类的话都可以译回只含 $\in$ 的话。用这个说法，空集公理、配对公理、并集公理、幂集公理、分离模式和替换模式说的都是某一种类是集合，例如幂集公理说类 $\{y:y\subseteq X\}$ 是集合。

::: {.example label="例 0.2.11" title="几个类"}
类 $\{y:y\subseteq X\}$ 是集合 $\mathcal{P}(X)$，类 $\{x:x\neq x\}$ 是集合 $\varnothing$。由定理 0.2.4 第 3 条，类 $\{x:x=x\}$ 是真类；由第 1 条，类 $\{x:x\notin x\}$ 也是真类。在 ZF 中这两个类的元素相同，因为由定理 0.2.3，每个集合都不属于自己。

全体单元素集组成的类 $\{x:\exists a\,\forall z\,(z\in x\leftrightarrow z=a)\}$ 也是真类。假如它是集合 $S$，由并集公理，$\bigcup S$ 是集合。对每个集合 $a$，$\{a\}\in S$，又 $a\in\{a\}$，所以 $a\in\bigcup S$。于是 $\bigcup S$ 以全体集合为元素，与定理 0.2.4 的第 3 条矛盾。
:::

现在可以回答 Russell 悖论为什么不再出现。概括原则对任何公式都断言"满足它的全体"是集合。ZF 把这一步拆成两件事。类可以随意写出，但它只是公式。集合只能由公理得到，而分离模式只从已有的集合中分出一部分。Russell 的论证需要的那个集合是类 $\{x:x\notin x\}$，在 ZF 中它是真类，所以论证得到定理 0.2.4，不导致矛盾。这并不证明 ZF 相容：第 0.1 节说过，ZF 如果相容，就不能证明"ZF 相容"这句话在集合论语言中的通常写法。这里说明的是，这个已知的矛盾在 ZF 中变成了一个不存在性定理。

## Lean 形式化

本节的四个定理都在 Lean 4 中写成了声明，并且都有证明。Lean 4 是一种能检查数学证明的程序语言，证明的每一步由它检查。这些定理说的是 ZF 能证明什么，所以声明建立在 Lean 的数理逻辑库 Foundation 上：`ℒₛₑₜ` 是集合论的语言，`𝗭𝗙` 是这个库中的理论 ZF，`T ⊢ σ` 说理论 `T` 证明句子 `σ`。下面表中的每个声明都说 `𝗭𝗙` 证明一个句子，这个句子就是正文的陈述。它写在弯引号 `“…”` 之间，写法接近正文的公式，`∃! s, …` 说恰有一个 `s` 使后面的公式成立，`∀ y ∈ A, …` 是 $\forall y\,(y\in A\to\cdots)$ 的缩写。

定理 0.2.1 对每个公式 $\varphi(z)$ 给出一个句子，声明对 `φ` 加了全称量词：

```lean
theorem eq_of_same_members (φ : SetTheorySemiproposition 1) :
    𝗭𝗙 ⊢ (“∀ y y', (∀ z, z ∈ y ↔ !φ z) ∧ (∀ z, z ∈ y' ↔ !φ z) → y = y'” :
      SetTheoryProposition).univCl
```

`φ` 是留有一个空位的公式，`!φ z` 把 `z` 放进这个空位。`φ` 其余的自由变元是参数，`.univCl` 在这个公式最前面对每个参数加一个全称量词，得到一个句子，与正文的约定相同。Foundation 用编号表示由量词约束的变元，`φ` 的变元不会与 `y`、`y'` 混同，所以"$y$ 和 $y'$ 不在 $\varphi$ 中出现"不必写成条件。其余三个定理的陈述是不带参数的句子，$a$、$b$、$\mathcal{A}$、$A$ 由句子最前面的全称量词给出，"$\mathcal{A}$ 非空"写成 $\exists c\,(c\in\mathcal{A})$：

```lean
theorem exists_unique_sInter :
    𝗭𝗙 ⊢ (“∀ A, (∃ c, c ∈ A) → ∃! s, ∀ z, z ∈ s ↔ ∀ y ∈ A, z ∈ y” : SetTheorySentence)
```

定理 0.2.2 第 3 条的两条描述各有一个声明。定理 0.2.4 第 2 条写成：对每个 $A$，有集合 $r$，它的元素恰好是 $A$ 中不属于自己的元素，并且 $r\notin A$。这个 $r$ 就是 $R_A$，由定理 0.2.1 它是唯一的，所以这说的正是 $R_A\notin A$。

Foundation 的 `𝗭𝗙` 与定义 0.2.1 有四处写法不同。第一，正文的逻辑把等号算作逻辑符号，Foundation 的形式系统不这样做，等号的公理（例如 $\forall x\,(x=x)$，以及相等的集合在 $\in$ 和 $=$ 两边可以互相替换）是这个理论的公理。第二，外延公理写成 $\forall x\,\forall y\,\bigl(x=y\leftrightarrow\forall z\,(z\in x\leftrightarrow z\in y)\bigr)$，多出的方向由等号的公理得到。第三，无穷公理说：有集合 $I$，每个没有元素的集合属于 $I$，$I$ 的每个元素的每个后继也属于 $I$。正文的写法说的是"有一个"，由外延公理，没有元素的集合和 $x$ 的后继都只有一个，所以正文的写法推出这种写法；反过来要用空集公理、配对公理和并集公理造出 $\varnothing$ 和 $x\cup\{x\}$。第四，替换模式的前提要求每个集合都恰好对应一个 $y$，而不只是 $X$ 的元素。这样的公理由正文的同一公式的公理推出；反过来，对公式 $\psi$ 和集合 $X$，把它用于公式 $(x\in X\wedge\psi(x,y))\vee(x\notin X\wedge y=x)$，$X$ 作为参数，就得到正文的公理。其余各项与正文只差变元的名字和等价的改写。所以两个理论的公理可以互相推出，能证明的句子相同。这一点由上面的论证得到，没有 Lean 证明。

Lean 的证明不在形式系统中逐行写出推导，而是先证明句子在理论的每个模型中成立，再由完备性定理（定理 0.1.2）得到可证，这一步引用 Foundation 的 `SetTheory.complete`。定理 0.2.1 至 0.2.3 用的理论是 `𝗭𝗙`，在它的模型中的论证就是正文的证明，所用的公理由 Foundation 的引理给出。定理 0.2.1 用外延公理（`mem_ext`）。定理 0.2.2 取正文中的集合和公式，由配对公理、并集公理和分离模式（`pairing_exists`、`union_exists`、`separation_exists`）得到存在，由定理 0.2.1 的论证得到唯一。定理 0.2.3 由配对公理得到 $\{x\}$，再把正则公理（`foundation`）用于它。

正文说定理 0.2.4 的证明没有用正则公理，Lean 的证明把这一点也确定下来。第 1 条在只含等号公理的理论 `𝗘𝗤 ℒₛₑₜ` 中证明，也就是只用逻辑。第 2、3 条在只含等号公理和分离模式的理论 `𝗘𝗤 ℒₛₑₜ ∪ 𝗦𝗘𝗣` 中证明，由分离模式得到 $R_A$，其余只用逻辑，与正文的证明相同。这些公理都是 `𝗭𝗙` 的公理，由此推到 `𝗭𝗙`。第 3 条的两个声明是：

```lean
theorem no_universal_set_in_sep :
    (𝗘𝗤 ℒₛₑₜ ∪ 𝗦𝗘𝗣 : SetTheory) ⊢ (“¬∃ y, ∀ x, x ∈ y” : SetTheorySentence)

theorem no_universal_set : 𝗭𝗙 ⊢ (“¬∃ y, ∀ x, x ∈ y” : SetTheorySentence)
```

第 1、2 条的相应声明是 `AC.Sec02.no_set_of_non_self_members_in_logic` 和 `AC.Sec02.russell_set_not_mem_in_sep`。这两个理论不含正则公理，所以去掉正则公理，定理 0.2.4 照样可证。

Lean 对每个声明给出一份公理报告，列出它的证明直接或间接用到的 Lean 的公理，读法见第 1 章的"Lean 形式化"一节。Lean 的逻辑自带一条选择公理 `Classical.choice`，本节每个声明的报告都含它。它来自 Lean 这一层的论证：Foundation 建立在数学库 Mathlib 上，两者的证明普遍用到它，Foundation 对完备性定理的证明也用到它。所以报告不能说明一个定理是否需要选择公理。表中的声明不靠报告说明这一点。陈述本身就是"`𝗭𝗙` 证明某个句子"，`𝗭𝗙` 的公理中没有选择公理。所以由上面对两种写法的比较，Lean 证实的正是标注〔ZF〕所说的事：这些句子在 ZF 中可证。

| 正文 | Lean 声明 | 文件 | 公理报告 |
| --- | --- | --- | --- |
| 定理 0.2.1 | `AC.Sec02.eq_of_same_members` | [AC/Sec02.lean](../lean/AC/Sec02.lean) | 含 `Classical.choice` |
| 定理 0.2.2 第 1 条 | `AC.Sec02.exists_unique_singleton` | [AC/Sec02.lean](../lean/AC/Sec02.lean) | 含 `Classical.choice` |
| 定理 0.2.2 第 2 条 | `AC.Sec02.exists_unique_union` | [AC/Sec02.lean](../lean/AC/Sec02.lean) | 含 `Classical.choice` |
| 定理 0.2.2 第 3 条 | `AC.Sec02.exists_unique_inter`，`AC.Sec02.exists_unique_sdiff` | [AC/Sec02.lean](../lean/AC/Sec02.lean) | 含 `Classical.choice` |
| 定理 0.2.2 第 4 条 | `AC.Sec02.exists_unique_sInter` | [AC/Sec02.lean](../lean/AC/Sec02.lean) | 含 `Classical.choice` |
| 定理 0.2.3 | `AC.Sec02.not_mem_self` | [AC/Sec02.lean](../lean/AC/Sec02.lean) | 含 `Classical.choice` |
| 定理 0.2.4 第 1 条 | `AC.Sec02.no_set_of_non_self_members` | [AC/Sec02.lean](../lean/AC/Sec02.lean) | 含 `Classical.choice` |
| 定理 0.2.4 第 2 条 | `AC.Sec02.russell_set_not_mem` | [AC/Sec02.lean](../lean/AC/Sec02.lean) | 含 `Classical.choice` |
| 定理 0.2.4 第 3 条 | `AC.Sec02.no_universal_set` | [AC/Sec02.lean](../lean/AC/Sec02.lean) | 含 `Classical.choice` |

## 文献注记

完整证明的出处：

- 九项公理的一阶写法：*Stanford Encyclopedia of Philosophy*（下称 SEP）的条目 "Set Theory"（J. Bagaria，2014 年首次发表，2023 年修订）的补充 "Zermelo-Fraenkel Set Theory (ZF)"。正文的写法与它只差变元的名字和等价的改写。空集公理和替换模式按 A. Karagila, *Axiomatic Set Theory*（讲义，2025 年 11 月 18 日版）Section 1.3 的写法，替换模式也与 T. Button, *Set Theory: An Open Introduction*（Open Logic Project，Fall 2021 版）Section 10.7 的写法一致，前提只要求 $X$ 的每个元素恰好对应一个 $y$。Button 的书第 8 至 11 章逐条讲解这些公理，无穷公理只含 $\in$ 的写法取自它的 Section 9.6。
- 定理 0.2.1：Button 的书 Section 8.2 指出，由外延公理，满足这种描述的集合如果存在就是唯一的。SEP 的补充 "Zermelo-Fraenkel Set Theory (ZF)" 对空集、无序对、幂集和并集逐一指出它们唯一。正文的证明就是这一理由。
- 定理 0.2.2：Button 的书 Section 9.2 的 Proposition 9.3、Proposition 9.4 和 Section 9.4 的 Proposition 9.5。交集的写法见 SEP 条目 "Set Theory" 的补充 "Basic Set Theory" 第 3 节。
- 定理 0.2.3：Karagila 的讲义 Theorem 1.3；T. Banakh, *Classical Set Theory: Theory of Sets and Classes*（arXiv:2006.01613，2026 年第 6 版）Theorem 20.10 的证明的第一部分。两处的证明比正文简略。正则公理排除属于循环和无穷下降的属于链，见 SEP 的补充 "Zermelo-Fraenkel Set Theory (ZF)" 对正则公理的说明。
- 定理 0.2.4：Button 的书 Section 8.2 的 Theorem 8.1 和 Section 9.2 的 Theorem 9.1。SEP 的条目 "Russell's Paradox"（H. Deutsch, O. Marshall, A. D. Irvine，1995 年首次发表，2026 年修订）第 4 节对每个集合证明第 2 条，第 1 节说明第 1 条是一阶逻辑的定理，与集合论的公理无关。
- 类与真类：Karagila 的讲义 Section 1.2。SEP 条目 "Set Theory" 第 1 节把全体集合组成的汇集作为真类的例子。
- 后继和归纳集的名称：Banakh 的书 Section 5。公理之间的重复：SEP 条目 "Set Theory" 第 2.1 节。替换模式与超限递归：同一条目第 1 节。
- Russell 发现悖论的时间：SEP 条目 "Russell's Paradox" 第 2.1 节，那里指出发现的确切月份不清楚。
