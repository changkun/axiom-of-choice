# 附录五 未解决的问题

把一个班的学生分成若干小组，组数不会多于人数。每组派一个代表，不同的组派出不同的人，组就和派出的代表一一对应。人数无穷、又说不出该派谁的时候，派代表这一步要用选择公理。不含选择公理的集合论记作 ZF，在 ZF 中证明不了组数不多于人数：假设 ZF 相容，它有一个模型，其中有组数多于人数的分组（第 20 章）。反过来问：如果不论怎样分组，组都能一一对应到一部分人，是否就一定能给每一种分组派出代表？这就是第 20 章的划分原理是否推出选择公理的问题，据 Karagila，一百多年来没有定论。

本书的大多数问题都有了回答。一个命题能否在 ZF 中证明，能否由一条较弱的原理推出，回答它的是一个证明，或者一个使前提成立而结论不成立的模型（第 15 章至第 19 章）。正文中也有一些问题，它们还没有公认的回答。本附录把其中的六个收在一起：前四个出自第 20 章和第 23 章，后两个出自第 8 章和第 22 章。每一条先写出问题的确切陈述和提出它的理论，再列出已知的结果和它们在正文中的位置，最后写明现状：截至哪一年，据谁的说法。

| 问题 | 理论 | 现状 | 所在章节 |
| --- | --- | --- | --- |
| 一、划分原理是否推出选择公理 | ZF | 2026 年 8 月仍列为未解决；同年秋天公布的一份手稿声称给出否定回答，未经审稿 | 第 2 章，第 20 章 |
| 二、对偶 Cantor–Bernstein 定理是否推出选择公理 | ZF | 据 Karagila，2014 年仍未解决；2026 年秋天公布的同一份手稿声称也给出否定回答，未经审稿 | 第 20 章 |
| 三、没有选择公理时，$\mathbf{V}$ 能否初等嵌入自身 | ZF(j) | 2025 年仍不知道 | 第 23 章 |
| 四、Woodin 的 HOD 猜想 | ZFC | 2025 年和 2026 年的文献仍把它当作猜想 | 第 23 章 |
| 五、Nielsen–Schreier 定理是否推出选择公理 | ZF | 2025 年仍列为未解决；2026 年 12 月的一份预印本声称给出肯定回答，未经审稿 | 第 8 章 |
| 六、Banach 极限的存在是否推出不可测集 | ZF 加依赖选择公理（据上下文） | 2020 年仍未解决 | 第 9 章，第 22 章，第 39 章 |

## 怎样读这些问题

六个问题分三类。

第一类问一个命题能否推出另一个命题，问题一、二、五、六属于这一类。设 $T$ 是 ZF，或者 ZF 加依赖选择公理，问题是 $T$ 加 $A$ 能否证明 $B$。肯定的回答是一个证明。否定的回答是 $T$ 加 $A$ 加 $B$ 的否定的一个模型。由第二不完全性定理（第 0.1 节），如果 ZF 相容，ZF 就不能证明自身相容。所以这样的回答总写成相对相容性（定义 15.2）：如果某个理论相容，那么 $T$ 加 $A$ 加 $B$ 的否定也相容。这个理论多数情形是 ZF，有时是更强的理论，例如 ZFC 加某种大基数的存在，或者 ZF 加决定性公理。问题六的否定回答至少要以 ZFC 加"存在不可达基数"相容为前提（23.4 节）。本书中"推不出"的结论都是这个意思。

第二类问一个理论是否相容，问题三属于这一类。否定的回答是从这个理论推出矛盾，Kunen 对加上选择公理的理论就是这样做的（定理 23.10）。肯定的回答只能是相对的：由另一个理论的相容性推出它的相容性。

第三类问一个理论能否证明某个命题，问题四属于这一类。肯定的回答是一个证明。否定的回答是这个理论加上那个命题的否定相容，同样只能相对于别的假设得到。

"现状"一段引用的来源都注明了年份。说一个问题未解决，是说所引的来源说它没有被接受的证明，也没有被接受的模型。对其中三个问题，2026 年出现了声称的回答，至今没有撤回。秋天公布的一份手稿声称否定地回答了问题一和问题二，12 月的一份预印本声称肯定地回答了问题五。两者都还没有经过审稿，下面写出它们声称的内容和截至 2026 年 12 月下旬的状态。

## 问题一 划分原理是否推出选择公理

**问题。** 按定义 20.1，$|X|\le^*|Y|$ 表示 $X$ 是空集，或者有从 $Y$ 到 $X$ 的满射。划分原理（定义 20.2）说：对任意集合 $X$、$Y$，$|X|\le^*|Y|$ 推出 $|X|\le|Y|$。在 ZF 中它等价于：每个集合 $X$ 的每个划分 $\Pi$ 都满足 $|\Pi|\le|X|$，即块能单射进点。问题是：在 ZF 中，划分原理能否推出选择公理？最直接的否定回答是这样的结论：如果 ZF 相容，那么 ZF 加划分原理加选择公理的否定也相容。

划分原理要的只是某个单射。开头派代表得到的单射还多一个性质：它把每个块送到这个块自己的一个点。对每个满射 $s\colon X\to Y$ 都要求一个这样的单射，就是要求 $s$ 有右逆，即有 $t\colon Y\to X$ 使 $s(t(y))=y$；这与选择公理等价（定理 6.3）。划分原理只要求块能单射进点，单射与块不必有任何关系，问题就在于这个差别是否要紧。附近还有一个与选择公理等价的命题：任意两个集合在 $\le^*$ 下可以比较（定理 20.7）。

**已知的结果。**

- 选择公理推出划分原理（定理 20.8，即定理 2.10 第 1 条）。划分原理推出对偶 Cantor–Bernstein 定理，对偶 Cantor–Bernstein 定理又推出：没有一个集合 $X$ 有划分 $\Pi$ 使 $|X|<|\Pi|$，即没有划分的块多于点（定理 20.9）。
- 假设 ZF 相容，ZF 不能证明划分原理：在 Feferman–Lévy 模型中，例 20.4 对 $\mathbb{N}$ 上的二元关系所作的划分块多于点（定理 20.10、定理 20.11）。
- 划分原理本身已经给出不少选择。由定理 20.6，有从 $\mathcal{P}(\mathbb{N}\times\mathbb{N})$ 到 $\omega_1$ 的满射，而 $\mathcal{P}(\mathbb{N}\times\mathbb{N})$ 与 $\mathbb{R}$ 等势，所以划分原理推出 $\omega_1$ 能单射进 $\mathbb{R}$。据 Karagila 的介绍，Pincus 证明划分原理推出：对每个序数 $\eta$，每一族以 $\eta$ 为指标的非空集合都有选择函数。这个结果由 Pelc 在 1978 年发表。Jensen 证明这种选择推出依赖选择公理（定义 7.2）。据 Blass 和 Kulshreshtha 的转述，Higasikawa 在 1995 年证明，较弱的"没有划分的块多于点"就已推出对这样的族的选择。所以划分原理、对偶 Cantor–Bernstein 定理和"没有划分的块多于点"都推出依赖选择公理，因而也推出可数选择公理（定理 7.4）。据 Karagila 的介绍，Sierpiński 在 1918 年从"$\mathbb{R}$ 的可数无穷子集组成的集合与 $\mathbb{R}$ 等势"出发证明存在 Lebesgue 不可测集（第 0.6 节），而这个等势由划分原理推出。
- 因此，要否定地回答，所需的模型中依赖选择公理成立，$\omega_1$ 能单射进 $\mathbb{R}$，并且有不可测的实数集。附录"模型对照表"中，选择公理不成立的 ZF 的模型有六个，除 Shelah 的 Baire 性质模型外，都不满足这些条件。基本 Cohen 模型和 Feferman–Lévy 模型中，依赖选择公理不成立。Gitik 模型中 $\omega_1$ 是奇异基数，而依赖选择公理推出 $\omega_1$ 正则（定理 7.4、定理 19.2）。Solovay 模型和定理 24.9 的假设下的 $\mathbf{L}(\mathbb{R})$ 中，$\omega_1$ 不能单射进 $\mathbb{R}$。Shelah 的模型中划分原理是否成立，本书没有给出答案。

**现状。** Bernstein 在 1901 年用过划分原理，Levi 在 1902 年把它明确写出（第 2 章历史注记）。据 Karagila 2014 年的介绍，Lévy 在 1965 年指出，有三个蕴含能否反过来都没有解决：选择公理推出划分原理，划分原理推出对偶 Cantor–Bernstein 定理，对偶 Cantor–Bernstein 定理推出没有划分的块多于点。Karagila 称它为集合论中最古老的未解决问题，并说自 Higasikawa 1995 年的文章以来，这些问题没有变化。Blass 和 Kulshreshtha 的文章在 2026 年 8 月的修订稿中仍说，划分原理是否推出选择公理没有解决。

Frank Gilson 在 arXiv 上有三份预印本，声称构造出划分原理成立而选择公理不成立的模型。两份在 2025 年 11 月首次提交，一份在 2026 年 1 月。作者后来都撤回了其中的构造，2026 年 9 月的更正版写明了理由。其中 arXiv:2511.09764 的撤回说明指出，它的关键定理为模型中的每个满射构造了右逆。这与选择公理等价（定理 6.3），所以选择公理在那里不可能不成立。这正是上面说的那个差别。

2026 年秋天，OpenAI 公布了一批数学手稿。据公开目录 oai-math-revised 的首页，它们由 OpenAI 的一个模型写成，没有经过同行评审。其中一份署名为 OpenAI、日期为 2026 年 9 月 24 日，题为 "The Partition Principle does not imply Choice"，声称给出否定的回答。它的 Theorem 1.1 断言，如果 ZF 相容，那么下面的理论也相容：ZF 加划分原理，加"对每个序数 $\eta$，每一族以 $\eta$ 为指标的非空集合都有选择函数"，再加选择公理的否定。Theorem 1.2 断言，从 ZFC 的任一可数传递模型（定义 15.8）出发，可以在一个脱殊扩张中取出一个对称的传递子模型，使这些命题在其中成立。它与第 18 章的对称扩张同类。

Karagila 在 2026 年 10 月 8 日的博客文章中说，他只粗略看了这份手稿，认为它写得含混、结构奇怪，也不打算花时间读完。他没有就证明是否正确下结论，并说这个问题已有一百多年。目录中这份手稿的页面上没有审稿人的报告；页面列出的 Karagila 等人的评论，是由 AI 工具自动收集、未经人核对的注记。手稿附有供证明助手检查的形式化文件。据这个页面，机器检查在 2026 年 10 月 26 日接受了这些文件，但还没有人核对过，其中的形式陈述是否说的就是手稿的结论。所以截至 2026 年 12 月下旬，问题一有了一个声称的否定回答，这个回答还没有经过审稿。

**所在章节。** 第 2 章 2.4 节（定理 2.10）和历史注记；第 6 章（定理 6.3）；第 20 章 20.3 节、20.4 节（定义 20.1、定义 20.2，定理 20.6 至定理 20.11）和历史注记；第 36 章 36.3 节，Zermelo 的清单的第 1 条。

## 问题二 对偶 Cantor–Bernstein 定理是否推出选择公理

**问题。** Cantor–Bernstein 定理说，两个集合互相能单射进对方，则它们等势；这是 ZF 的定理（定理 0.5.8）。把单射换成满射，得到对偶 Cantor–Bernstein 定理（定义 20.2）：对任意集合 $X$、$Y$，$|X|\le^*|Y|$ 和 $|Y|\le^*|X|$ 推出 $X\approx Y$。问题是：在 ZF 中，对偶 Cantor–Bernstein 定理能否推出选择公理？问题一的现状中说到 Lévy 指出的三个蕴含。它们能否反过来，是三个问题：划分原理是否推出选择公理（问题一），对偶 Cantor–Bernstein 定理是否推出划分原理，"没有划分的块多于点"是否推出对偶 Cantor–Bernstein 定理。问题二等于前两个合起来。选择公理推出划分原理，划分原理推出对偶 Cantor–Bernstein 定理。所以对偶 Cantor–Bernstein 定理推出选择公理，当且仅当它推出划分原理，并且划分原理推出选择公理。

**已知的结果。**

- 选择公理推出划分原理，划分原理推出对偶 Cantor–Bernstein 定理，证明是把它化归为 Cantor–Bernstein 定理（定理 20.8、定理 20.9 第 1 条）。对偶 Cantor–Bernstein 定理推出没有划分的块多于点（定理 20.9 第 2 条）。
- 名字中有"定理"，它却不是 ZF 的定理：假设 ZF 相容，在 Feferman–Lévy 模型中，例 20.4 的划分 $\Pi$ 满足 $|\Pi|\le^*|\mathcal{P}(\mathbb{N}\times\mathbb{N})|$ 和 $|\mathcal{P}(\mathbb{N}\times\mathbb{N})|\le^*|\Pi|$，两者却不等势（定理 20.5 第 1 条，定理 20.10、定理 20.11）。
- 由问题一所说的 Higasikawa 和 Jensen 的结果，对偶 Cantor–Bernstein 定理推出依赖选择公理。
- 两个问题互相牵连。划分原理推出对偶 Cantor–Bernstein 定理，所以对问题二的肯定回答也肯定地回答了问题一。反过来，设在一个模型中划分原理成立而选择公理不成立，那么对偶 Cantor–Bernstein 定理在那里也成立。所以对问题一的否定回答也否定地回答了问题二。

**现状。** 据 Karagila 2014 年的介绍，Lévy 指出的三个问题到 2014 年都没有解决，所以问题二到那时也没有解决。问题一所说的 OpenAI 的手稿在 Remark 7.3 中写道，对偶 Cantor–Bernstein 定理和"没有划分的块多于点"都由划分原理推出，所以在它的模型中也成立。手稿由此声称，假设 ZF 相容，这两个命题都推不出选择公理。即使手稿正确，三个命题在它的模型中同时成立，这个模型也不能用来把它们分开。所以截至 2026 年 12 月下旬，对偶 Cantor–Bernstein 定理是否推出选择公理，与问题一处于同样的状态。另外两个问题，即对偶 Cantor–Bernstein 定理是否推出划分原理，"没有划分的块多于点"是否推出对偶 Cantor–Bernstein 定理，据 Karagila，2014 年仍未解决。

**所在章节。** 第 20 章 20.4 节（定义 20.2，定理 20.9、定理 20.10）和历史注记；Cantor–Bernstein 定理见第 0.5 节。

## 问题三 没有选择公理时，宇宙能否初等嵌入自身

**问题。** 按定义 23.3，从 $\mathbf{V}$ 到内模型 $M$ 的初等嵌入 $j$ 保持每个公式的真假，$j$ 移动的最小序数称为它的临界点。$j$ 是类，关于它的陈述放在 ZF(j) 中：在集合论的语言中加入符号 $j$，并允许含 $j$ 的公式出现在分离模式和替换模式中（23.2 节）。$M=\mathbf{V}$ 时，非平凡的 $j$ 的临界点称为 Reinhardt 基数（定义 23.6）。问题是：在 ZF(j) 中，"$j\colon\mathbf{V}\to\mathbf{V}$ 是非平凡的初等嵌入"是否相容？换一种说法：没有选择公理时，能否有 Reinhardt 基数？否定的回答是在 ZF(j) 中由这个假设推出矛盾，也就是不用选择公理证明 Kunen 不相容性定理；肯定的回答只能是相对相容性的结论。

**已知的结果。**

- 在 ZFC(j) 中，不存在非平凡的 $j\colon\mathbf{V}\to\mathbf{V}$；在 ZFC 中，对每个序数 $\lambda$，$V_{\lambda+2}$ 到自身没有非平凡的初等嵌入（Kunen 不相容性定理，定理 23.10）。Kunen 的证明在 Erdős–Hajnal 定理中用选择公理从等价类各取一个代表元；已知的证明都在某一步用到选择公理。
- 能用公式定义的嵌入在 ZF 中就被排除（Suzuki，定理 23.11），所以问题只关于不可定义的 $j$。
- 设 $j\colon\mathbf{V}\to\mathbf{V}$ 非平凡，$\lambda$ 是 23.5 节中序列 $\kappa_0<\kappa_1<\cdots$ 的上确界。$j(\lambda)=\lambda$（图 23.3），所以 $j$ 限制在 $V_{\lambda+2}$ 上是从 $V_{\lambda+2}$ 到自身的非平凡初等嵌入。这一层已有相对相容性的结论：Schlutzenberg 证明，如果 ZFC 加 Woodin 的大基数公理 I0 相容（23.5 节），那么 ZF 加"有从某个 $V_{\lambda+2}$ 到自身的非平凡初等嵌入"也相容。所以只要 ZFC 加 I0 相容，定理 23.10 第 2 条中的选择公理就不能去掉。再高一层，Goldberg 证明，在依赖选择公理之下，从 $V_{\lambda+3}$ 到自身的非平凡初等嵌入的存在推出 ZFC 加 I0 相容，所以 ZF 加依赖选择公理加"有这样的嵌入"的相容性强度高于 ZFC 加 I0（定义 23.4）。
- 去掉幂集公理时，问题有了肯定的回答。据 Jeon 的叙述，Matthews 考虑这样的理论：在 ZFC 中去掉幂集公理，加上替换模式的一种加强形式（收集模式）。Matthews 证明，这个理论与非平凡的 Reinhardt 嵌入一起有模型，前提是有某个 $\lambda$，使 $V_{\lambda+1}$ 到自身有非平凡的初等嵌入。这个前提是大基数公理 I1；据 Jeon，还没有人证明它与 ZFC 矛盾。Jeon 考虑不含选择公理的同一种理论，和满足一个附加条件的 Reinhardt 嵌入。这个条件称为共尾：每个集合都属于某个 $j(b)$。Jeon 证明，这样的嵌入在那里可以相容地存在，前提是 ZFC 加 I0 相容。
- 若 $j\colon\mathbf{V}\to\mathbf{V}$ 非平凡，$\mathrm{HOD}$ 由不含参数的公式定义，$j$ 限制在 $\mathrm{HOD}$ 上是从 $\mathrm{HOD}$ 到自身的非平凡初等嵌入（23.6 节末）。所以问题三与问题四有联系，见问题四。

**现状。** Hamkins、Kirmayer 和 Perlmutter 在 2012 年的修订稿中把它称为这个领域中也许最主要的公开问题（他们的 Question 38）。Jeon 在 2025 年发表的文章中写道，ZF 与 Reinhardt 基数是否相容，仍不知道。2026 年 1 月，Rupert McCallum 在 arXiv 上公布预印本 "Inconsistency of Reinhardt cardinals with ZF"。它声称在 ZF 中证明，$V_{\lambda+3}$ 到自身没有非平凡的初等嵌入，连只要求保持较简单公式的那种较弱的嵌入也没有。这会否定地回答问题三。同年 8 月，作者说明最后一节关于 Skolem 函数连续性的论证有错，撤回了文章。所以据 Jeon，截至 2025 年问题三仍未解决，2026 年那份声称否定回答的预印本已被作者撤回。

**所在章节。** 第 23 章 23.2 节、23.5 节、23.6 节末（定义 23.3、定义 23.6，定理 23.10、定理 23.11，图 23.3）。

## 问题四 Woodin 的 HOD 猜想

**问题。** 能用序数定义的集合组成 $\mathrm{OD}$，遗传地属于 $\mathrm{OD}$ 的集合组成 $\mathrm{HOD}$（定义 23.7、定义 23.8）。$\mathrm{HOD}$ 是满足 ZFC 的内模型（定理 23.12、定理 23.13），$\mathbf{V}=\mathrm{HOD}$ 推出选择公理（推论 23.2）。Woodin 的 HOD 二分定理（定理 23.14）说：如果 $\delta$ 是可扩张基数（定义 23.9），那么下面两条恰有一条成立。第 1 条说 $\mathrm{HOD}$ 离 $\mathbf{V}$ 很近：大于 $\delta$ 的奇异基数在 $\mathrm{HOD}$ 中仍奇异，它的后继在 $\mathrm{HOD}$ 中算得对。第 2 条说 $\mathrm{HOD}$ 离 $\mathbf{V}$ 很远：从某处起，每个正则基数在 $\mathrm{HOD}$ 中都是可测基数。HOD 猜想（定义 23.10）断言：在 ZFC 中可以证明，如果 $\delta$ 是可扩张基数，那么第 1 条成立。Woodin 原来的表述是：ZFC 加"存在可扩张基数"能证明一个关于 $\mathrm{HOD}$ 中正则基数的命题，称为 HOD 假设；有可扩张基数时它等价于第 1 条（第 23 章）。这是一个关于 ZFC 能证明什么的命题。

Aguilera、Bagaria 和 Lücke 指出了这个猜想的一个特点：它等价于一个 $\Sigma^0_1$ 的算术命题（第 0.6 节），所以如果它成立，就能证明它。它的否定是一个相容性的断言。由第二不完全性定理，要否定它，所用的假设的相容性强度必须高于 ZFC 加"存在可扩张基数"。

**已知的结果。**

- 第 1 条与第 2 条恰有一条成立（定理 23.14）。据 Aguilera、Bagaria 和 Lücke，至今研究过的与 ZFC 相容的大基数，没有一个已知与二分定理的某一边矛盾。Karagila 的大基数讲义指出，还没有发现与 ZFC 矛盾的大基数公理大多与 $\mathbf{V}=\mathrm{HOD}$ 相容，I0 也是这样。
- Goldberg 把二分定理中的可扩张基数减弱为强紧基数（第 19 章）。
- Aguilera、Bagaria 和 Lücke 在 2024 年提出一种新的大基数（exacting cardinal）。他们证明，存在这种基数推出 $\mathbf{V}\neq\mathrm{HOD}$；可扩张基数之上有这种基数时，二分定理的第 2 条成立。所以如果 ZFC 加"在一个可扩张基数之上有这样的基数"相容，HOD 猜想就不成立。他们证明 I0 推出有一个满足 ZFC 的集合模型，其中有这种基数（Theorem A）；它的一种加强形式与 ZFC 的相容性，可以由 ZFC 加 I0 相容推出（Theorem C）。可扩张基数能否与它一起相容，他们的结果从一个与选择公理矛盾的假设出发。这个假设比 Reinhardt 基数更强：Reinhardt 基数要满足一个附加的条件，并且在 23.5 节的序列 $\kappa_n$ 的上确界之上还要有另一个大基数。ZF 加上它能证明，ZFC 加"有一个上述加强形式的基数，它是可扩张基数的极限"相容（Theorem E）。

**与问题三的联系。** 据 Aguilera、Bagaria 和 Lücke，Woodin 的结果说明，ZF 与超越选择公理的大基数相容推出 HOD 猜想不成立；Theorem E 的证明用的正是 Woodin 的方法。所以如果 ZF 与足够强的这类假设相容，HOD 猜想就不成立。所引来源中的论证都在 Reinhardt 基数之外另加假设。Theorem E 要一个满足附加条件的 Reinhardt 基数，以及 23.5 节的序列 $\kappa_n$ 的上确界之上的一个超紧基数。据 Aguilera、Bagaria 和 Lücke 的转述，Bagaria、Koellner 和 Woodin 用一个 Reinhardt 基数，加上这个上确界之上的又一个初等嵌入，也推出 HOD 猜想不成立。只有一个 Reinhardt 基数是否足够，这些来源都没有说。问题三的肯定回答又只能是相对相容性的结论，由它至多得到条件形式的否定。问题三中的 $j$ 限制在 $\mathrm{HOD}$ 上，给出 $\mathrm{HOD}$ 到自身的非平凡初等嵌入；Hamkins、Kirmayer 和 Perlmutter 把"能否有这样的嵌入"列为另一个公开问题（他们的 Question 39，主要在加上选择公理的理论中问）。Goldberg 证明，如果有强紧基数并且 HOD 假设成立，就没有从 $\mathrm{HOD}$ 到自身的非平凡初等嵌入。这回答了 Woodin 的一个问题。据 Aguilera、Bagaria 和 Lücke，Goldberg 还证明，如果 ZFC 加"有强紧基数，并且有从 $\mathrm{HOD}$ 到自身的非平凡嵌入"相容，HOD 猜想就不成立。

**现状。** Aguilera、Bagaria 和 Lücke 在 2025 年 9 月的修订稿中说，HOD 猜想也许不成立，但要证明这一点只能从极强的假设出发；已经找到的候选论证，所用的假设是否相容都没有共识。Karagila 2026 年 4 月更新的大基数讲义在最后一章介绍这些结果，给出的也只是条件形式的否定。所以据这两个来源，截至 2026 年 4 月，HOD 猜想既没有被证明，也没有被否定。

**所在章节。** 第 23 章 23.6 节（定义 23.7 至定义 23.10，定理 23.12 至定理 23.14，推论 23.2）。

## 问题五 Nielsen–Schreier 定理是否推出选择公理

**问题。** Nielsen–Schreier 定理（定理 8.8）说：自由群（第 0.6 节）的每个子群都是自由群。问题是：在 ZF 中，Nielsen–Schreier 定理能否推出选择公理？

**已知的结果。**

- 选择公理推出 Nielsen–Schreier 定理。证明中用到选择的一步是取陪集图的生成树（定理 8.8 的证明思路），而"每个连通图都有生成树"与选择公理等价（定理 13.11）。基可以良序化时，定理在 ZF 中成立（命题 8.9）。
- 假设 ZF 相容，ZF 不能证明 Nielsen–Schreier 定理。第 8 章记载，Läuchli 在带原子的集合论中证明了这一点，Jech–Sochor 嵌入定理把它搬到 ZF（8.3 节，第 17 章）。
- Nielsen–Schreier 定理推出每一族二元集都有选择函数（命题 8.10）。第 8 章记载，Howard 在 1985 年证明它推出有限集的选择公理（定义 7.9），Kleppmann 在 2015 年给出更短的证明。
- 第 8 章还记载了下面的不蕴含，都假设 ZF 相容。依赖选择公理推不出它，因而可数选择公理也推不出它。Kleppmann（2015）证明线序原理（定义 7.8）推不出它。Tachtsis（2018）证明布尔素理想定理（定义 7.6）推不出它，因而超滤子引理也推不出它（定理 7.9、定理 7.10）。所以可数选择公理、依赖选择公理和超滤子引理都推不出 Nielsen–Schreier 定理。

**现状。** Linton 和 Nyberg-Brodda 在 2025 年 1 月的综述中写道，已知的证明都用到选择公理，Nielsen–Schreier 定理在 ZF 中是否与选择公理等价仍是未解决的问题。据他们，这方面的研究由 Howard 开始，近来的进展是 Kleppmann 和 Tachtsis 的工作。

2026 年 12 月 2 日，Matthew Niemiro 在 arXiv 上公布预印本 "Nielsen-Schreier implies choice"，声称给出肯定的回答。它的 Theorem 4.1 断言，在 ZF 中，Nielsen–Schreier 定理与选择公理等价。证明从任一满射 $p\colon Y\to X$ 出发，造出一个自由群的子群。由这个子群的一组基，对每个 $x\in X$ 得到 $p^{-1}[\{x\}]$ 的一个非空有限子集，再由这些有限子集得到 $p$ 的右逆。Kulshreshtha 和 Scott 在同月 14 日的预印本中引用了它，说它给出了这个等价的证明。这份预印本还没有经过审稿。所以截至 2026 年 12 月下旬，问题五有了一个声称的肯定回答。

**所在章节。** 第 8 章 8.3 节（定理 8.8、命题 8.9、命题 8.10）和历史注记；第 13 章（定理 13.11）；第 17 章。

## 问题六 Banach 极限的存在是否推出不可测集

**问题。** Banach 极限（定义 9.3）是 $\ell^\infty$ 上的线性泛函，它把各项非负的序列送到非负数，把常数序列 $\mathbf{1}$ 送到 $1$，并且在平移下不变；由此它在收敛的序列上取通常的极限（第 9 章）。问题是：如果 $\ell^\infty$ 上存在 Banach 极限，是否一定存在 Lebesgue 不可测的实数集？据 Karagila 的讲义，Pincus 提出过一个假设更弱的问题：如果 $\ell^\infty$ 上有不形如 $\varphi_a$（$a\in\ell^1$）的有界线性泛函，也就是 $\ell^1$ 不是自反的（推论 22.1 之后的说明），是否一定存在不可测的实数集？Banach 极限就是这样的泛函，所以对 Pincus 的问题的肯定回答也肯定地回答前一个问题。

Karagila 提出这两个问题时没有写明基础理论。它们前面的两个定理（他的 Theorem 44 和 Theorem 45）都在依赖选择公理之下，本附录据此把问题放在 ZF 加依赖选择公理中。在这个理论中，Lebesgue 测度可数可加（定理 0.6.7）。对前一个问题，否定的回答是一个模型，其中依赖选择公理成立，每个实数集都 Lebesgue 可测，并且有 Banach 极限。由 Shelah 的定理（23.4 节），这样的模型存在推出 ZFC 加"存在不可达基数"相容。所以否定的回答至少要以 ZFC 加"存在不可达基数"相容为前提。

**已知的结果。**

- 超滤子引理推出 Banach 极限存在（定理 9.4）；Hahn–Banach 定理也推出它（第 9 章，例 39.3）。Hahn–Banach 定理推出存在不可测的实数集（Foreman 和 Wehrung，定理 39.2 第 1 条）。所以问题是：定理 39.2 第 1 条中的 Hahn–Banach 定理，能否换成它的这个推论。
- 把可测换成 Baire 性质（第 0.6 节），回答是肯定的。在可数选择公理之下，如果 $\{0,1\}^{\mathbb{N}}$ 的每个子集都有 Baire 性质，$\ell^\infty$ 上就没有 Banach 极限（推论 22.1 第 2 条）；在依赖选择公理之下，每个实数集都有 Baire 性质推出 $\{0,1\}^{\mathbb{N}}$ 的每个子集也都有 Baire 性质（22.5 节）。所以在依赖选择公理之下，Banach 极限的存在推出：并非每个实数集都有 Baire 性质。没有解决的是可测性的这一半。
- Solovay 模型中每个实数集既 Lebesgue 可测，又有 Baire 性质，所以那里没有 Banach 极限（第 22 章），它不能用来否定地回答问题。在所需的模型中，每个实数集都可测，但并非每个实数集都有 Baire 性质。

**现状。** Karagila 的讲义（2016 年写成，2020 年修订后放到 arXiv 上）第 3.4 节以"一个未解决的问题：Banach 极限"为题，在依赖选择公理之下讨论之后，把这两个问题都列为未解决，后一个注明是 Pincus 的问题。据此，截至 2020 年，两个问题都没有解决。

**所在章节。** 第 9 章 9.4 节（定义 9.3，定理 9.4）；第 22 章 22.5 节（定理 22.4，推论 22.1）；第 39 章 39.2 节（定理 39.2）和推论 39.1 之后的说明。

## 文献注记

各条所依据的正文结论，其证明和原始出处见所引各章的文献注记。关于现状的来源如下。

- 问题一、二：A. Karagila, "On the Partition Principle"（作者网站 karagila.org 上的文章，2014 年 12 月 20 日），其中有定义、三个蕴含、Lévy 1965 年的说法、Pincus 的定理（Pelc 1978 年发表）及其证明、Jensen 的定理及其证明、Sierpiński 1918 年的结果，以及"集合论中最古老的未解决问题"的说法。A. Blass, D. Kulshreshtha, "Cardinal well-foundedness and choice"（arXiv:2310.09643，第 3 版，2026 年 8 月 21 日）Section 1（划分原理是否推出选择公理仍未解决）、Definition 2.2（PP、WPP 和 dual Cantor–Schröder–Bernstein）和 Corollary 8.2 的证明（Higasikawa 1995 年的结果和 Jensen 的结果；他们注明后者的证明见 Jech 1973 年的书 Theorem 8.2）。
- 问题一、二在 2026 年的状态：OpenAI, "The Partition Principle does not imply Choice"（手稿，2026 年 9 月 24 日）的摘要、Theorem 1.1、Theorem 1.2、1.1 节和 Remark 7.3，读自公开目录 oai-math-revised（mathcommunity.github.io/oai-math-revised）收录的 PDF；同一目录的首页（这批手稿由 OpenAI 的一个模型写成、没有经过同行评审的说明）和这份手稿的页面（页脚日期 2026 年 12 月 21 日；自动收集的注记，形式化文件的说明）。A. Karagila, "OpenAI, the Partition Principle, and mathematics"（karagila.org，2026 年 10 月 8 日）。F. Gilson 撤回的三份预印本：arXiv:2511.07675、arXiv:2511.09764 和 arXiv:2601.01855 的摘要页、提交记录及其更正说明。
- 问题三：J. D. Hamkins, G. Kirmayer, N. L. Perlmutter, "Generalizations of the Kunen inconsistency"（arXiv:1106.1951，第 2 版，2012）Section 7 的 Question 38 和 Question 39。H. Jeon, "On a cofinal Reinhardt embedding without Powerset"（arXiv:2406.10698，第 4 版，2025；*Fundamenta Mathematicae* 270 (2025), 177–200）Section 1 的 Definition 1.1、Theorem 1.5、Theorem 1.6 及其前后的说明。F. Schlutzenberg, "On the consistency of ZF with an elementary embedding from $V_{\lambda+2}$ into $V_{\lambda+2}$"（arXiv:2006.01077，第 4 版，2024，*Journal of Mathematical Logic*）的摘要。G. Goldberg, "Even ordinals and the Kunen inconsistency"（arXiv:2006.01084）的摘要。撤回的预印本：R. McCallum, "Inconsistency of Reinhardt cardinals with ZF"（arXiv:2601.10231）的摘要页、提交记录及作者的说明。A. Karagila, *Lecture Notes: Large Cardinals*（作者网站，2026 年 4 月 13 日版）Fact 9.3 和 Definition 9.4。
- 问题四：J. P. Aguilera, J. Bagaria, P. Lücke, "Large cardinals, structural reflection, and the HOD Conjecture"（arXiv:2411.11568，第 4 版，2025 年 9 月）的摘要、Section 1.2 的 Theorem 1.1、Theorem 1.2、Definition 1.3 及其后的说明，Section 1.3 的 Theorem A 至 Theorem E。G. Goldberg, "Strongly compact cardinals and ordinal definability"（arXiv:2107.00513；据 Aguilera、Bagaria 和 Lücke 的参考文献，刊于 *Journal of Mathematical Logic* 24 (2024)）的摘要。Karagila 同上讲义 Chapter 10 的 Corollary 10.10 及其后的 Remark、Theorem 10.18 和 Fact 10.21。
- 问题五：M. Linton, C.-F. Nyberg-Brodda, "The theory of one-relator groups: history and recent progress"（arXiv:2501.18306，2025 年 1 月）Section 1.2.3 中 Theorem 1.2.5 前一句的脚注 11。P. Kleppmann, "Nielsen-Schreier implies the finite Axiom of Choice"（arXiv:1506.03435）的摘要。M. A. Niemiro, "Nielsen-Schreier implies choice"（arXiv:2612.02977，第 1 版，2026 年 12 月 2 日）的摘要、Theorem 3.1、Theorem 4.1 和 Proposition 4.3。D. Kulshreshtha, I. Scott, "Free abelian groups and the Axiom of Choice"（arXiv:2612.21525，第 1 版，2026 年 12 月 14 日）Section 1 和 Corollary 5.5 之后的说明。
- 问题六：A. Karagila, "Zornian Functional Analysis or: How I Learned to Stop Worrying and Love the Axiom of Choice"（arXiv:2010.15632，2020）Section 3.4 的 Definition 41、Theorem 42、Theorem 44、Theorem 45 和其后的两个问题。
