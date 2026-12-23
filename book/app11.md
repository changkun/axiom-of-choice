# 附录十一 阅读书目

在一家大书店里，书按学科分区摆放；同一区里，薄的入门读物放在前面，厚的专著和论文集放在后面。想接着读下去的人要先回答两个问题：往哪个方向走，自己已经走到了哪一步。本附录照这两个问题排列书目。各组按题目划分，次序大致跟随本书各部分的次序。每组之内由浅入深，每一条开头注明层次。最后的"应用"一组例外，它按第 40 章至第 45 章的次序排列，层次仍在每条开头注明。

层次分三种。**入门**的读物只要求读过第零部分和相关的几章，多数是开放教材、讲义和 *Stanford Encyclopedia of Philosophy*（下称 SEP）的条目。**进阶**的是研究生教材和专著，要求熟悉正文相应各章的内容。**专门**的是综述、研究论文和专题书稿，适合想追到问题前沿的读者。

每一条先写书目信息，再用两三句话说明内容和用处，最后说明它与本书哪些章节相关。"引用"后面是文献注记引用这部著作的单元，包括附录，正文中依据它的证明和史实在那里；"接续"后面是与它的内容相接的章。这样标注的十部书不是本书各章的依据。其中几部经由别的文献在各章中被提到，条目中写明是哪一篇文献。注明作者主页、作者网页或给出 arXiv 编号的，读者可以在网上直接读到。各章用到的原始论文和研究文章大多没有收在这里，它们的完整出处见各章的文献注记。

第一次接触这个题目的读者，可以先读 Bell 的 SEP 条目 "The Axiom of Choice"，它讲选择公理的来历、等价命题、较弱的形式和它与逻辑的关系；再读 Button 的开放教材，它的 Chapter 16 讲选择公理。想看选择公理在各个数学分支中起什么作用，读 Herrlich 1997 年的短综述和他 2006 年的书。想读历史，从 Ferreirós 和 Hallett 的 SEP 条目读到 Kanamori 的综述 "Set Theory from Cantor to Cohen"，再读 Ferreirós 和 Moore 的书。想读选择公理不成立的模型，从 Chow 的 "A beginner's guide to forcing" 读到 Halbeisen 和 Jech 的书。

## 集合论与逻辑的基础

- **入门。** J. L. Bell, "The Axiom of Choice", *Stanford Encyclopedia of Philosophy*（2021 年 12 月修订）。§1 讲选择公理的来历，附有年表；§2 讲 Gödel 的相容性结果和 Cohen 的独立性结果；§3 讲 Zorn 引理一类的极大原理。§4 列出等价命题和较弱的形式，包括向量空间的基、Tychonoff 定理、布尔素理想定理、依赖选择公理、Vitali 集和 Solovay 的结果。§5 讲选择公理与逻辑，包括 Diaconescu 由选择公理推出排中律。补充文件 "The Axiom of Choice in Type Theory" 讲类型论中的选择公理。引用：第 0.1 节、第 0.6 节，第 1、6、7、9、11、16、17、22、26、27、30 至 33、35、36、39 章，附录"常见误解"。
- **入门。** J. Bagaria, "Set Theory", *Stanford Encyclopedia of Philosophy*（2014 年首次发表，2023 年修订）。集合论的总体介绍。补充文件 "Zermelo-Fraenkel Set Theory (ZF)" 和 "Basic Set Theory" 写出公理和基本概念；§7 讲可构造宇宙，§6.1 讲其中可以用公式定义的不可测集；§10 讲大基数。引用：第 0.2 节、第 0.3 节，第 4、10、16、23、35、37 章。
- **入门。** T. Button, *Set Theory: An Open Introduction*（Open Logic Project，Fall 2021 版）。开放教材，从集合、关系和函数（Chapters 2–4）讲到等势和对角线论证（Chapter 5）、数系的构造（Chapter 6）、公理的逐条讲解（Chapters 8–11）、序数与秩（Chapters 10–11）、基数及其运算（Chapters 14–15）。Chapter 16 讲选择公理：Scott 技巧、Hartogs 引理、良序定理与基数可比较、可数选择与可数并、截面形式。引用：第 0.2 节至第 0.5 节，第 1 至 6 章、第 20 章。
- **入门。** R. Hammack, *Book of Proof*（第 3 版，2018 年）。集合、关系、函数和基数的入门教材，关系与函数在 Chapters 11–12，可数集、对角线论证和 Schröder–Bernstein 定理在 Chapter 14。引用：第 0.3 节至第 0.5 节。
- **进阶。** A. Karagila, *Axiomatic Set Theory*（讲义，2025 年 11 月 18 日版）。公理（Chapter 1）、序数（Chapter 2）、基数与 Hartogs 数（Chapter 4），Chapter 6 讲选择公理：有限多个集合的选择（Theorem 6.3）、良序定理（Theorem 6.7）、一张等价命题的表（Theorem 6.9）、多重选择公理（Theorem 6.12）。引用：第 0.2 节至第 0.5 节，第 1、6 章。
- **进阶。** M. Bays, *B1.2 Set Theory*（牛津大学讲义，2026 年 Hilary 学期）。从 Definition 6.6 起讲基数，Theorem 7.9 和 Theorem 7.28 讲良序与 Hartogs 引理，Theorem 8.5、8.7、8.9 是选择公理的等价形式，Theorem 10.2 用 Zorn 引理证明向量空间有基。引用：第 0.5 节，第 6 章。
- **进阶。** T. Banakh, *Classical Set Theory: Theory of Sets and Classes*（arXiv:2006.01613，2026 年第 6 版）。同时讲集合与类的公理化集合论教材：序数与秩（Sections 21、26），选择公理和它的等价形式（Section 35，其中有依赖选择公理的树形式），有限、无穷与 Dedekind 无穷（Section 43），Hartogs 数（Section 44），连续统假设（Section 47）。引用：第 0.2 节至第 0.5 节，第 1、5、7 章。
- **进阶。** R. Zach, *Sets, Logic, Computation: An Open Introduction to Metalogic*（Open Logic Project，2025 年秋季版）。一阶逻辑的开放教材：语法与语义（Chapters 6–8），几种演绎系统和可靠性定理（Chapters 9–11），完备性定理和紧致性定理（Chapter 12，其中 Section 12.11 是 Löwenheim–Skolem 定理），直觉主义逻辑（Section 13.5）。引用：第 0.1 节，第 15、30 章。

## 历史

- **入门。** J. Ferreirós, "The Early Development of Set Theory", *Stanford Encyclopedia of Philosophy*（2025 年 12 月修订）。Cantor 和 Dedekind 怎样走到集合论：代数数可数、对角线论证、Schröder–Bernstein 定理和连续统假设，Cantor 的"思维规律"，一直讲到 Hilbert 第一问题、König 的报告和 Hausdorff 的广义连续统假设。引用：第 0.5 节，第 2、3、21 章，附录"年表"。
- **入门。** M. Hallett, "Zermelo's Axiomatization of Set Theory", *Stanford Encyclopedia of Philosophy*（2013 年）。§1 逐条讲 Zermelo 1908 年的公理，§2.2 讲他的两个良序证明的结构和引起的反对意见，§3 讲分离公理和替换公理此后的演变。引用：第 1、3、4、15 章。
- **入门。** J. Kennedy, "Kurt Gödel", *Stanford Encyclopedia of Philosophy*（2025 年 9 月修订）。Gödel 的生平和工作，§2.4 讲可构造宇宙的几版证明和他对连续统假设的看法，§3.2 讲他的实在论。引用：第 16、21、27、36、37 章，附录"年表"。
- **进阶。** A. Kanamori, "Set Theory from Cantor to Cohen"，载 A. Irvine 编 *Philosophy of Mathematics*（Handbook of the Philosophy of Science），Elsevier（作者主页上有这篇文章）。从 Cantor 到 Cohen 的集合论史：Cantor 的超限数（§1.2–§1.3），Zermelo 的公理化（§2.1–§2.2），测度、纲与 Borel 层级（§2.3），不可达基数（§2.4），解析集与射影集（§2.5），华沙学派与选择公理的等价命题和推论（§2.6），替换公理、正则公理和一阶逻辑（§3.1–§3.3），Gödel 的可构造宇宙（§3.4），大基数（§3.6），Cohen 之后的 Solovay 模型和 Fraenkel–Mostowski 模型（§4.1）。引用：第 4、5、7、10、14、16、17、19、23、37、38 章。
- **进阶。** J. Ferreirós, *Labyrinth of Thought: A History of Set Theory and Its Role in Modern Mathematics*, Science Networks. Historical Studies 23, Birkhäuser, 1999（第 2 版，2007）。全书三部分十一章。Part One "The Emergence of Sets within Mathematics" 讲 1800 年至 1870 年德国数学的环境、Riemann 的流形、Dedekind 用集合处理代数、实数系和点集论的起源；Part Two "Entering the Labyrinth: Toward Abstract Set Theory" 讲基数与连续统假设、Dedekind 把集合和映射作为数学的基础（其中一节是 Dedekind 与 Cantor–Bernstein 定理）、Cantor 的超限序数和他成熟的理论（其中有 Cantor 定理和悖论）；Part Three "In Search of an Axiom System" 讲 1890 年至 1914 年集合论的传播和悖论的出现，其中 IX.3 是 "The Axiom of Choice and the Early Foundational Debate"，随后是 Zermelo 早期的工作、Russell 的类型论、两次大战之间的逻辑与类型论，最后是公理化集合论的巩固，讲到 Fraenkel、von Neumann、Zermelo 和 Gödel 的相对相容性结果。接续：第 0.5 节，第 2、3、4、21 章。
- **进阶。** G. H. Moore, *Zermelo's Axiom of Choice: Its Origins, Development, and Influence*, Studies in the History of Mathematics and Physical Sciences 8, Springer, 1982。前四章按时期划分：Zermelo 之前对任意选取的隐含的使用和意大利数学家的反对；1904 年至 1908 年 Zermelo 的证明和各方的批评，包括 König、法国的构造主义者、Peano 和 Brouwer；1908 年至 1918 年的公理化、Steinitz 在代数中的应用和 Hausdorff 悖论；1918 年至 1940 年的华沙学派、Zorn 引理、一般拓扑中的紧性，以及选择公理的相容性和独立性问题。尾声讲 Gödel 之后直到 Cohen；附录 1 题为 "Five Letters on Set Theory"，附录 2 是与选择公理有关的演绎关系。Halbeisen 的书和 Karagila 的 "On the Partition Principle"（第 2 章）、Maddy 的文章（第 36 章）引用这本书，第 30 章提到 Richman 依据它引用 Lebesgue 的信。接续：第 1 至 4 章，第 6、8、11、35 章。
- **专门。** A. Kanamori, "In praise of Replacement", *The Bulletin of Symbolic Logic* 18 (2012), 46–90。替换公理的历史：Hartogs 的证明，Fraenkel、Skolem 和 von Neumann 的工作，Zermelo 1930 年的系统，以及 "Scott's trick" 这个说法的来历。引用：第 4、5 章。
- **专门。** A. Kanamori, "Gödel and set theory", *The Bulletin of Symbolic Logic* 13 (2007), 153–188；"Cohen and set theory", *The Bulletin of Symbolic Logic* 14 (2008), 351–378。前一篇讲 Gödel 怎样得到可构造宇宙、怎样由 $\mathbf{V}=\mathbf{L}$ 推出广义连续统假设，以及他对集合论的看法。后一篇讲 Cohen 的工作，包括 Halpern 与 Lévy 把置换模型的结果转移到 ZF、布尔值模型，以及 Cohen 后来对集合论基础的看法。引用：第 16 章；第 17、37 章。

### 原始文献

下面几篇原始文献篇幅不长，各章的文献注记引用了原文，可以对照正文读；它们不分层次。

- E. Zermelo, "Beweis, daß jede Menge wohlgeordnet werden kann", *Mathematische Annalen* 59 (1904), 514–516。Zermelo 的第一个良序证明，只有三页，选择原理在这里被写成一条单独的原理；第 3 章 3.3 节讲它的关键步骤。引用：第 1、3、6 章。
- E. Zermelo, "Neuer Beweis für die Möglichkeit einer Wohlordnung", *Mathematische Annalen* 65 (1908), 107–128。§1 是第二个良序证明，选择原理以截面形式写成 Axiom IV；§2 回应各方的反对意见。引用：第 1、3、4、36 章。
- E. Zermelo, "Untersuchungen über die Grundlagen der Mengenlehre. I", *Mathematische Annalen* 65 (1908), 261–281。Zermelo 的七条公理，选择公理是其中的 Axiom VI。引用：第 1、4 章。
- J. Hadamard, R. Baire, H. Lebesgue, E. Borel, "Cinq lettres sur la théorie des ensembles", *Bulletin de la Société Mathématique de France* 33 (1905), 261–273。四位法国数学家关于 Zermelo 证明的通信，争论的核心是"定义"一个对象与证明它存在有什么不同。引用：第 4、35 章。
- B. Russell, *Introduction to Mathematical Philosophy*, 1919，Chapter XII "Selections and the Multiplicative Axiom"。用靴子和袜子说明什么时候需要选择公理（第 126 至 127 页）。引用：第 1 章。
- R. Dedekind, *Was sind und was sollen die Zahlen?*（1888）；W. W. Beman 的英译本 *Essays on the Theory of Numbers*（Open Court，1901 年，Project Gutenberg 电子版）。第 64 节把与自己的一个真子集等势的集合定义为无穷集，即第 2 章和第 20 章的 Dedekind 无穷集。引用：第 2、20 章。
- F. Hartogs, "Über das Problem der Wohlordnung", *Mathematische Annalen* 76 (1915), 438–443。不用选择原理，由基数可比较推出良序定理，于是选择原理、可比较性和可良序性三者等价；第 5 章和第 6 章的 Hartogs 数出自这篇文章。引用：第 6 章。
- K. Gödel, "What is Cantor's continuum problem?", *American Mathematical Monthly* 54 (1947), 515–525。Gödel 讨论连续统问题和寻找新公理，提出可以用一条公理带来的"成功"作为接受它的理由（第 520 至 521 页）。引用：第 36 章。

## 等价命题与弱选择原理

- **入门。** H. Herrlich, "Choice principles in elementary topology and analysis", *Commentationes Mathematicae Universitatis Carolinae* 38 (1997), 545–552。八页的综述。Theorem 1.1 列出与实数集上的可数选择等价的命题，例如用序列刻画聚点和连续性。Section 2 讲度量空间的紧性与可数选择、Baire 纲定理与依赖选择；Theorem 3.4 列出与布尔素理想定理等价的命题；文中还记录了相应的独立性结果。引用：第 0.6 节，第 2、7、20、22、29 章。
- **进阶。** H. Herrlich, *Axiom of Choice*, Lecture Notes in Mathematics 1876, Springer, 2006。七章。Chapter 1 是 "Origins: Hilbert's First Problem"；Chapter 2 列出选择公理的一些等价命题和与它相关的概念；Chapter 3 讲隐含的选择、不必要的选择和紧性概念的分裂。Chapter 4 "Disasters without Choice" 分领域讲没有选择公理时出现的问题：有限性、基数算术、序理论、向量空间、范畴、实数与连续性、拓扑中的可数和、乘积（Tychonoff 定理和 Čech–Stone 定理）、函数空间（Ascoli 定理）、Baire 纲定理、图的着色。Chapter 5 "Disasters with Choice" 讲初等分析和几何中的悖论分解；Chapter 6 "Disasters either way" 讲博弈论；Chapter 7 "Beauty without Choice" 讲 "Lindelöf = Compact" 和决定性公理下的可测性。接续：第 2 章，第 6 至 9 章，第 11、13、20、22、24 章。
- **进阶。** T. J. Jech, *The Axiom of Choice*, North-Holland, 1973。用置换模型和 ZF 的模型说明各条弱选择原理之间的不蕴含：基本 Cohen 模型（Chapters 5、7），满足依赖选择公理而有一族二元集没有选择函数的模型（Theorem 8.3），多重选择公理推出选择公理（Theorem 9.1），Feferman–Lévy 模型和 Solovay 模型（Chapter 10），Nielsen–Schreier 定理和代数闭包在 ZF 中不能证明（Theorem 10.12、10.13）；§2.5 说明后继阿列夫的正则性要用选择公理。引用：第 8、19 章。
- **专门。** P. Howard, J. E. Rubin, *Consequences of the Axiom of Choice*, Mathematical Surveys and Monographs 59, American Mathematical Society, 1998。给由选择公理推出的命题编号，称为 Form，它的电子数据中有四百多个。Form 0 是 ZF 本身，Form 1 是选择公理。书中记录每两个 Form 之间已知的蕴含和不蕴含，以及它们在哪些模型中成立。形式表 FORMSNUM.TEX 和蕴含表 book1 随 I. Dimitriou 的程序 Choiceless Grapher（github.com/ioannad/jeffrey）公开，模型表见 Howard 和 Rubin 的项目网站 2006 年的存档；第 7 章 7.7 节说明这些编号和记录。引用（公开的数据文件）：第 7、8、10、19 章。
- **专门。** H. Rubin, J. E. Rubin, *Equivalents of the Axiom of Choice, II*, Studies in Logic and the Foundations of Mathematics 116, North-Holland, 1985。第一部分 "Set Forms" 分八节：良序定理、选择公理、三歧律（The Law of the Trichotomy）、极大原理、在外延公理和正则公理之下与选择公理等价的形式、代数形式、基数形式、拓扑、分析和逻辑中的形式；第二部分 "Class Forms" 讲对类陈述的良序定理、选择公理和极大原理；书末列出全部集合形式、类形式和与选择公理有关的形式。接续：第 3、6、8、9、21、32 章。

## 选择公理不成立的模型

- **入门。** T. Y. Chow, "A beginner's guide to forcing"（arXiv:0712.1320v2）。为初学者写的力迫法导引：可数传递模型的用法，怎样加入 Cohen 实数，可数链条件怎样保证基数不变，以及 Cohen 的证明可以改写成纯粹有限的论证。引用：第 15、18、21 章。
- **进阶。** A. Marks, *Set Theory*（讲义，2026 年 1 月 31 日更新版）。累积层级（Section 7），集合论的模型与绝对性（Section 18），反射原理（Section 19），可构造宇宙（Section 20）。引用：第 15、27 章。
- **进阶。** L. J. Halbeisen, *Combinatorial Set Theory: With a Gentle Introduction to Forcing*, Springer, 2012（作者主页上有书稿）。Chapters 4–5 讲 Dedekind 有限、基数比较和各条选择原理之间的关系，包括布尔素理想定理、Kőnig 引理和 Ramsey 定理。Chapter 7 讲置换模型，Chapters 13–16 讲力迫法。Chapter 17 "Models in which AC fails" 构造实数不能良序化的模型、实直线有悖论分解的模型、$\omega$ 上的超滤子都是主超滤子的模型，并用对称扩张模拟置换模型，把置换模型中的结论搬到 ZF。每章末的 Related Results 和 Notes 记录了许多相关结果和出处。引用：第 0.1 节，第 2、12、13 章，第 17 至 20 章。
- **进阶。** A. C. Walczak-Typke, *Axiomatic Set Theory I*（讲义，2009 年 4 月 27 日稿）。Chapter 8 讲带原子的集合论和置换模型，包括原子组成的集合不能良序化的证明。引用：第 17 章。
- **专门。** A. Karagila, "Iterating symmetric extensions"（arXiv:1606.06718v4）。Section 2.2 讲对称扩张的定义和基本定理，Section 5 讲怎样把对称扩张迭代下去。引用：第 18 章。
- **专门。** S. Unger, "A brief account of Solovay's model"（多伦多大学作者网页上的讲义，2015 年）。Solovay 模型的构造和它的主要性质的简短讲义。引用：第 19 章。
- **专门。** S. Shelah, "Can you take Solovay's inaccessible away?", *Israel Journal of Mathematics* 48 (1984), 1–47。证明 Solovay 的可测性结果离不开不可达基数，而"每个实数集都有 Baire 性质"的相容性不需要它。引用：第 8、10、19、38 章。

## 测度、悖论分解与分析

- **入门。** T. Tao, *An Introduction to Measure Theory*, American Mathematical Society（作者公开的预印版）。测度论教材。§1.1 讲 Banach–Tarski 定理，§1.2.3 构造不可测集，§1.7 讲乘积测度、Tonelli 定理和零测集的截线，即定理 38.3 所用的部分。引用：第 10、38 章。
- **入门。** T. Tao, "245B, Notes 6: Duality and the Hahn-Banach theorem" 和 "245B, Notes 9: The Baire category theorem and its Banach space consequences"，博客文章，2009。前一篇讲 Hahn–Banach 定理和极限泛函的扩张，后一篇讲 Baire 纲定理及其推论：一致有界原理、开映射定理和闭图像定理。引用：第 9 章。
- **进阶。** M. Hoyois, *Décompositions paradoxales*, 讲义, 2007。法文讲义，从群作用与分解等价讲到 Banach–Schröder–Bernstein 定理、自由群、Hausdorff 悖论、Banach–Tarski 定理、Mazurkiewicz 和 Sierpiński 的平面集合、化圆为方所需的块数和可均群。第 11 章的多数证明以它为出处。引用：第 11 章。
- **进阶。** G. Tomkowicz, S. Wagon, *The Banach–Tarski Paradox*, 第 2 版, Encyclopedia of Mathematics and its Applications 163, Cambridge University Press, 2016。全书两部分。第一部分 "Paradoxical Decompositions, or the Nonexistence of Finitely Additive Measures" 构造悖论分解：Hausdorff 悖论、球的加倍、双曲平面上的悖论、块数的最小值、高维和低维的情形、化圆为方；第二部分 "Finitely Additive Measures, or the Nonexistence of Paradoxical Decompositions" 研究有限可加的测度：群上的测度、可均群及其应用、群的增长条件。最后一章题为 "The Role of the Axiom of Choice"。接续：第 10、11 章。
- **进阶。** D. H. Fremlin, *Measure Theory*（作者网页上的版本）。多卷本的测度论。第 1 卷从 σ-代数讲到 Lebesgue 测度，§134 讲平移不变性和不可测集；第 2、3 卷的附录收拓扑和赋范空间的预备知识。第 5 卷 Chapter 54 讲全体子集上的测度和 Ulam 的定理，Chapter 56 "Choice and determinacy" 逐节说明不用选择公理、只用可数选择或依赖选择时测度论的哪些部分仍然成立，并讲 Feferman–Lévy 模型和决定性公理下的测度。引用：第 0.6 节，第 10、20、22、23、25、38、39、41 章。
- **进阶。** A. Karagila, "Zornian Functional Analysis or: How I Learned to Stop Worrying and Love the Axiom of Choice", arXiv:2010.15632, 2020。泛函分析的基本定理各需要哪种选择原理：超滤子引理与 Tychonoff 定理、Stone–Čech 紧化、Banach 极限和 Hahn–Banach 定理，Baire 纲定理与依赖选择，开映射定理只需可数选择；也讲 Solovay 模型和 Shelah 的模型中的泛函分析，并列出未解决的问题。引用：第 8、9、22、39 章，附录"未解决的问题"、附录"年表"。
- **进阶。** E. Schechter, *Handbook of Analysis and Its Foundations*, Academic Press, 1997。供自学用的分析学手册，三十章分四部分：Sets and Orderings、Algebra、Topology and Uniformity、Topological Vector Spaces；Chapter 6 题为 "Constructivism and Choice"。序言说，多数存在性证明依靠紧性、完备性或选择公理，书中对这三者特别注意；序言还把依赖选择公理、超滤子引理和 Hahn–Banach 定理作为选择公理的较弱形式加以比较。作者的网页列出书中收录的选择公理、超滤子引理、依赖选择公理和 Hahn–Banach 定理的各种形式。第 11 章所引 Martino 和 Valiunas 的 Theorem 2.2，取自这本书中 (HB7) 与 (HB13) 的等价。接续：第 7、9、22 章。
- **专门。** N. H. Bingham, A. J. Ostaszewski, "Set Theory and the Analyst"（arXiv:1801.09149）。写给分析学家的综述：分析学家对选择公理的几种态度，依赖选择公理为什么是分析学的"天然盟友"，以及 Solovay 关于依赖选择公理和测度论的说明。引用：第 7、39 章，附录"年表"。

## 描述集合论、决定性与一致化

- **入门。** A. Tserunyan, *Introduction to Descriptive Set Theory*（讲义，2026 年 10 月 25 日版）。波兰空间与 Baire 纲（Sections 1–9），Bernstein 集（Example 7.3），Borel 层级（Section 11），解析集（Section 13），博弈与决定性（Section 9.D、Theorem 14.17），正则性质（Sections 15–16），描述组合学（Section 22）。引用：第 0.6 节，第 10、14、24、25 章。
- **入门。** Y. Khomskii, *Unbeatable Strategies*（讲义，Bonn 的 HIM 学期项目 "Stochastic Dynamics in Economics and Finance"，2013 年 6 月 10 日版）。无穷博弈的入门讲义：用选择公理造出双方都没有必胜策略的博弈（Theorem 3.9），开集和闭集博弈的 Gale–Stewart 定理（Theorem 4.6），决定性公理推出实数集的可数选择（Lemma 4.14），决定性推出 Lebesgue 可测、Baire 性质和完全集性质（Sections 6–7）。引用：第 14、24 章。
- **进阶。** Y. N. Moschovakis, *Descriptive Set Theory*, 第二版, Mathematical Surveys and Monographs 155, American Mathematical Society, 2009（作者主页上有书稿）。Borel 集和解析集（Chapters 1–2），一致化定理（Chapter 4），可构造宇宙中的射影集和 Solovay 的结果（Chapter 5），决定性（Chapter 6），可构造宇宙与 Shoenfield 绝对性（Chapter 8 的 8D–8F）。全书以依赖选择公理为前提，用到完整选择公理的结果列在 7F。引用：第 16、25、26、27、37、38 章，附录"年表"。
- **进阶。** A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156, Springer, 1995。五部分依次是波兰空间、Borel 集、解析集、余解析集和射影集，其中讲 Baire 纲、波兰群、标准 Borel 空间、测度、一致化、Borel 决定性与博弈、Borel 层级、正则性质、余解析集上的 rank、scale 与一致化、射影决定性；附录讲序数、基数和良基关系。接续：第 14、24、25、26、38 章。
- **进阶。** S. M. Srivastava, *A Course on Borel Sets*, Graduate Texts in Mathematics 180, Springer, 1998。五章依次是基数与序数、拓扑预备知识、标准 Borel 空间、解析集与余解析集、选择定理与一致化定理。接续：第 25、26 章。
- **专门。** D. A. Martin, *Determinacy of Infinitely Long Games*（书稿，2018 年 9 月版，作者的 UCLA 网页）。Section 1.2 讲开集博弈，那里的说明指出，局面的集合没有典范良序时证明要用选择公理；Chapter 2 证明 Borel 决定性；Section 4.1 讲 Martin 1970 年的方法，并说明射影决定性不能在 ZFC 中证明。引用：第 24 章。
- **专门。** P. B. Larson, "A brief history of determinacy"，最初发表于 *Handbook of the History of Logic* 第 6 卷；修订本收入 *Large Cardinals, Determinacy and Other Topics: The Cabal Seminar, Volume IV*, Lecture Notes in Logic 49, Association for Symbolic Logic, 2020（作者网页上有修订本）。决定性的历史：Ulam 在苏格兰问题集中的问题，Gale 和 Stewart 的结果，Mycielski 和 Steinhaus 提出决定性公理，决定性公理与依赖选择公理和可数选择公理的关系，Friedman 的定理和 Martin 的 Borel 决定性证明，Woodin 基数与 $\mathbf{L}(\mathbb{R})$。引用：第 14、21、24、39 章，附录"年表"。
- **专门。** A. S. Kechris, A. S. Marks, *Descriptive Graph Combinatorics*（2020 年 10 月 9 日的稿本）。可定义的图的组合学，第 13 章 13.7 节的结果出自它的 Chapter 11。引用：第 13 章。

## 大基数

- **进阶。** A. Karagila, *Lecture Notes: Large Cardinals*（作者主页，2026 年 4 月 13 日版）。可测基数和它上面的超滤子（Section 3.1，其后说明在 ZF 中 $\omega_1$ 可以是可测基数），Woodin 基数（Chapter 5），可扩张基数推出超紧基数（Theorem 6.28），Kunen 不相容性定理（Section 8.1）。引用：第 23 章，附录"未解决的问题"。
- **进阶。** A. Kanamori, *The Higher Infinite: Large Cardinals in Set Theory from Their Beginnings*, 第 2 版, Springer Monographs in Mathematics, Springer, 2003。七章依次是 Preliminaries、Beginnings、Partition Properties、Forcing and Sets of Reals、Aspects of Measurability、Strong Hypotheses 和 Determinacy。接续：第 23、24 章。
- **专门。** P. Koellner, "Large Cardinals and Determinacy", *Stanford Encyclopedia of Philosophy*（2013 年首次发表）。§1 讲大基数怎样按相容性强度排成层级，§2 讲可构造宇宙中的反例和 $\mathbf{L}(\mathbb{R})$，§3 讲决定性及其推出的正则性质，§4 讲大基数推出 $\mathbf{L}(\mathbb{R})$ 中的决定性，§5 比较几种不同的看法。引用：第 14、21、23、24、25、37、39 章，附录"年表"。
- **专门。** J. D. Hamkins, G. Kirmayer, N. L. Perlmutter, "Generalizations of the Kunen inconsistency"（arXiv:1106.1951）。Kunen 不相容性定理的几种推广（Section 6），以及仍未解决的问题（Section 7）。引用：第 23 章，附录"未解决的问题"。

## 超滤子、模型论与组合

- **入门。** M. Bodirsky, *Model Theory*（TU Dresden 课程讲义，2026 年 6 月 25 日稿）。Chapter 2 讲滤子、超滤子、超积、Łoś 定理和紧致性定理的超积证明，Section 2.6 由紧致性定理反推超滤子引理；Chapter 3 讲 Löwenheim–Skolem 定理，Section 5.2 讲饱和结构。引用：第 0.1 节，第 12 章。
- **入门。** H. J. Keisler, *Foundations of Infinitesimal Calculus*（作者主页上 2022 年 6 月 19 日的版本）。用超实数讲微积分，Section 1G 用超幂构造超实数，前言讲非标准分析的来历。引用：第 12 章。
- **入门。** R. Diestel, *Graph Theory*, 第六版, Springer, 2025（作者网站上有免费的预览章节）。Chapter 8 讲无穷图：生成树的两种构造、Kőnig 的无穷性引理、de Bruijn–Erdős 定理的三个证明，章末注记比较各种紧致性论证的强弱。引用：第 13 章。
- **进阶。** J. S. Milne, *Fields and Galois Theory*（讲义，5.10 版，2022 年）。Chapter 6 讲代数闭包，给出存在性的几个证明，说明可数域的代数闭包可以逐个添加根得到，并指出素理想的存在与超滤子引理等价。引用：第 0.6 节，第 28 章。

## 反推数学与可计算性

- **入门。** W. Dean, A. Naibo, "Recursive Functions", *Stanford Encyclopedia of Philosophy*（2024 年修订）。可计算函数、Church–Turing 论题、程序的编号、停机问题和算术层级。引用：第 0.6 节，第 43 章。
- **入门。** B. Eastaugh, "Reverse Mathematics", *Stanford Encyclopedia of Philosophy*（2024 年首次发表）。反推数学的入门条目：它要回答的问题和它的历史（§1），以及若干定理的强度，例如不动点定理（§4.1）。引用：第 28、42 章。
- **进阶。** S. G. Simpson, *Subsystems of Second Order Arithmetic*, 第二版, Cambridge University Press 与 Association for Symbolic Logic, 2009（作者主页上公开第 I 章）。第 I 章是全书的概述：二阶算术，五个子系统 $\mathrm{RCA}_0$、$\mathrm{WKL}_0$、$\mathrm{ACA}_0$、$\mathrm{ATR}_0$、$\Pi^1_1\text{-}\mathrm{CA}_0$，与每个子系统等价的普通数学定理，ω 模型和保守性，并指引到各章的完整证明。引用：第 28、36、46 章。
- **进阶。** D. D. Dzhafarov, C. Mummert, "Reverse mathematics and equivalents of the axiom of choice"（arXiv:1009.3242v3，2010）。选择公理的若干等价形式在二阶算术中的类比各自等价于哪个子系统，例如可数偏序集上的 Zorn 引理。引用：第 28 章。
- **专门。** V. Brattka, G. Gherardi, A. Pauly, "Weihrauch complexity in computable analysis"（arXiv:1707.03202v4）。可计算分析中 Weihrauch 归约的综述；第 28 章 28.6 节所用的实现函数与选择公理的关系在它的 Section 3。引用：第 28 章。
- **专门。** J. Avigad, S. Feferman, "Gödel's functional ('Dialectica') interpretation"，载 S. R. Buss 编 *Handbook of Proof Theory*（Elsevier）第 V 章（Avigad 主页上有稿本）。Gödel 的函数解释和系统 T，以及怎样用 bar 递归解释依赖选择。引用：第 43 章。

## 构造性数学、类型论与范畴论

- **入门。** D. Bridges, E. Palmgren, H. Ishihara, "Constructive Mathematics", *Stanford Encyclopedia of Philosophy*（2022 年修订）。BHK 解释，构造性数学的几个流派，可数选择和依赖选择在其中的地位，以及选择公理推出排中律。引用：第 30、35 章。
- **入门。** J. Moschovakis, "Intuitionistic Logic", *Stanford Encyclopedia of Philosophy*（2022 年修订）。Brouwer 对排中律的批评（§1），直觉主义算术的存在性质（§4.2）。引用：第 30、35 章。
- **入门。** P. Dybjer, E. Palmgren, "Intuitionistic Type Theory", *Stanford Encyclopedia of Philosophy*（2024 年修订版）。Martin-Löf 类型论的入门：依赖积与依赖和、命题即类型、类型论中的选择公理，外延与内涵的相等类型，以及同伦类型论。引用：第 31 章。
- **入门。** T. Leinster, *Basic Category Theory*（Cambridge University Press，2014；arXiv:1612.09375）。范畴、函子、自然同构和范畴等价，选择公理在范畴语言中的说法（满态射有右逆），Section 3.3 列出 ETCS 的十条公理。引用：第 32 章。
- **入门。** T. Leinster, "Rethinking set theory", *American Mathematical Monthly* 121 (2014), 403–415（arXiv:1212.6543）。用十条公理刻画集合与函数组成的范畴，即 ETCS，并讨论它与 ZFC 的关系。引用：第 32 章。
- **进阶。** L. Crosilla, "Set Theory: Constructive and Intuitionistic ZF", *Stanford Encyclopedia of Philosophy*。直觉主义集合论 IZF 和构造性集合论 CZF 的公理，构造性的选择原理，附录证明选择公理推出排中律。引用：第 30 章。
- **进阶。** C. McCarty, S. Shapiro, A. Klev, "The axiom of choice is false intuitionistically (in most contexts)", *Bulletin of Symbolic Logic* 29 (2023), 71–96。函数与运算的区别，Goodman 和 Myhill 的定理，Bishop 对选择的看法，以及可实现性解释。引用：第 30 章。
- **进阶。** The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of Mathematics*（Institute for Advanced Study, 2013）。Chapter 1 讲依赖类型论，Chapter 3 讲命题截断、排中律和截断后的选择公理（Section 3.8）。引用：第 31 章。
- **进阶。** P. Martin-Löf, *Intuitionistic Type Theory*（G. Sambin 记录的 1980 年 Padua 讲座，Bibliopolis, 1984）。其中 "The axiom of choice" 一节在类型论中证明选择公理。同一作者的 "100 years of Zermelo's axiom of choice: what was the problem with it?", *The Computer Journal* 49 (2006) 345–350 讨论选择公理与外延性的关系，即第 31 章 31.5 节的题目。引用：第 31 章。
- **进阶。** J. van Oosten, *Topos Theory*（乌得勒支大学讲义，2024 年 2 月 5 日版）。函子范畴、切片范畴和内部语言，Section 5 讲布尔 topos 和 topos 中的选择公理。引用：第 32 章。
- **进阶。** M. A. Shulman, "Set theory for category theory"（arXiv:0810.1279）。范畴论需要哪些集合论：大范畴与全局选择（Section 7），ETCS 与有界 Zermelo 集合论（Sections 13–14）。引用：第 32 章。
- **进阶。** J. Avigad, R. Zach, "The Epsilon Calculus", *Stanford Encyclopedia of Philosophy*（2024 年 7 月修订）。Hilbert 的 ε 算子、两个 ε 定理与 Herbrand 定理，Bourbaki 的记号，以及在语言学中的应用。引用：第 32、43、45 章。
- **进阶。** J. Avigad, L. de Moura, S. Kong, S. Ullrich, *Theorem Proving in Lean 4*（lean-lang.org 上的在线版）。Chapter 12 "Axioms and Computation" 讲这个证明助手在类型论之上加入的命题外延性、商构造和选择公理，以及由它们推出排中律。引用：第 31、43、44 章。

## 无点拓扑

- **入门。** G. Manuell, "Pointfree topology and constructive mathematics"（TACL 2022 暑期学校讲义，arXiv:2304.06000v2）。框架与 locale、点与空间式、由生成元和关系给出的框架、locale 的乘积和紧性（Section 4.1）。引用：第 33 章。
- **进阶。** S. Vickers, "Locales and toposes as spaces"，载 *Handbook of Spatial Logics*（Springer, 2007）（作者网页上有这篇文章）。从空间到 locale、完全素滤子与 sober 空间、没有点的 locale。引用：第 33 章。
- **进阶。** S. Vickers, "Some constructive roads to Tychonoff"，载 L. Crosilla, P. Schuster 编 *From Sets and Types to Topology and Analysis*（Oxford, 2005）（作者网页上有这篇文章）。Tychonoff 定理与选择公理，locale 乘积的紧性与乘积空间的紧性的区别，以及几种构造性证明的比较。引用：第 33 章。
- **进阶。** P. T. Johnstone, *Stone Spaces*, Cambridge Studies in Advanced Mathematics 3, Cambridge University Press, 1982。七章依次是 Preliminaries、Introduction to locales、Compact Hausdorff spaces、Continuous real-valued functions、Representations of rings、Profiniteness and duality、Continuous lattices。第 33 章 33.3 节和历史注记转述 Coquand 对书中 locale 的 Tychonoff 定理证明的评论，文献注记依据 Vickers 称它为 locale 理论的标准入门书。接续：第 33 章。

## 别的集合论

- **入门。** T. Forster, "Quine's New Foundations"，SEP（2006 年首次发表，2025 年 4 月 2 日修订）。分层公式、NF 的公理，NF 中的 Cantor 定理为什么不能照常证明，以及 Specker 证明 NF 否定选择公理。引用：第 34 章。
- **入门。** M. R. Holmes, "Alternative Axiomatic Set Theories"，SEP（2006 年首次发表，2021 年 9 月 21 日修订）。ZFC 之外的几种集合论：类理论、简单类型论与 NF、正集合论。引用：第 32、34 章。
- **进阶。** M. R. Holmes, *Elementary Set Theory with a Universal Set*（Cahiers du Centre de logique 10，1998；作者网页上 2012 年修订的在线版）。在有全集的集合论 NFU 中从头讲起，Chapter 14 讲选择公理，Section 17.4 证明 Specker 的定理。引用：第 34 章。

## 哲学

- **入门。** P. Maddy, "Believing the Axioms. I", *The Journal of Symbolic Logic* 53 (1988), 481–511；"Believing the Axioms. II", 同卷 736–764。集合论学者凭什么相信各条公理：内在的理由与外在的证据，选择公理的辩护和争论。引用：第 36 章。
- **入门。** S. Feferman, "Does mathematics need new axioms?", *American Mathematical Monthly*（1999）（作者网页上有这篇文章）。讨论数学是否需要新的公理；第 14 至 15 页提出猜想：在科学中应用的数学实际上都能在可以化归为 $\mathrm{PA}$ 的系统中形式化。引用：第 36、46 章。
- **入门。** P. Koellner, "The Continuum Hypothesis", *Stanford Encyclopedia of Philosophy*（2013 年首次发表）。Gödel 和 Cohen 的独立性结果，以及此后对连续统假设能否判定的几种看法，包括脱殊多宇宙。引用：第 0.5 节，第 21、37 章。
- **进阶。** P. Koellner, "Independence and Large Cardinals", *Stanford Encyclopedia of Philosophy*（2010 年首次发表）。独立性现象和大基数作为相容性强度的刻度。引用：第 36、37 章。
- **进阶。** J. D. Hamkins, "The set-theoretic multiverse"（arXiv:1108.4223v1）。多宇宙观：集合论有许多同样合法的宇宙；Section 7 讨论对选择公理不成立的模型应作何看法。引用：第 37 章。
- **进阶。** J. D. Hamkins, "Nonlinearity and illfoundedness in the hierarchy of large cardinal consistency strength"（arXiv:2208.07445）。反对"自然的理论按相容性强度排成一列"的说法，给出不可比较的例子。引用：第 37 章。
- **进阶。** M. Colyvan, "Indispensability Arguments in the Philosophy of Mathematics", *Stanford Encyclopedia of Philosophy*（1998 年首次发表，2023 年 3 月 6 日实质修订）。Quine 和 Putnam 的不可或缺性论证及其批评。引用：第 46 章。

## 应用

- **进阶。** G. Teschl, *Mathematical Methods in Quantum Mechanics, With Applications to Schrödinger Operators*（AMS Graduate Studies in Mathematics 99，2009 年；作者主页上的在线版）。量子力学的公理、Hilbert 空间、自伴算子和谐振子。引用：第 40 章。
- **专门。** B. Blackadar, I. Farah, A. Karagila, "Hilbert spaces without the countable axiom of choice"（arXiv:2304.09602v3，2023 年）。没有可数选择公理时 Hilbert 空间理论的哪些部分仍然成立，包括没有规范正交基的 Hilbert 空间。引用：第 40 章。
- **入门。** A. N. Kolmogorov, *Foundations of the Theory of Probability*, 第二版英译本，N. Morrison 编译（Chelsea, 1956）。概率论的公理化，包括可数可加性（Axiom VI）和扩张定理。引用：第 41 章。
- **进阶。** G. Shafer, V. Vovk, "The Sources of Kolmogorov's Grundbegriffe", *Statistical Science* 21 (2006), 70–98（arXiv:math/0606533）。Kolmogorov 的公理之前的历史：Borel、Steinhaus、Fréchet 等人的工作。引用：第 41 章。
- **进阶。** D. P. Bertsekas, S. E. Shreve, *Stochastic Optimal Control: The Discrete-Time Case*, Academic Press, 1978（作者主页上有扫描版）。随机最优控制中的可测性问题，Proposition 7.49 是 Jankov–von Neumann 的一致化定理。引用：第 26、41 章。
- **进阶。** K. J. Arrow, *Social Choice and Individual Values*, Cowles Commission Monograph 12, Wiley, 1951（Cowles 基金会网站上有扫描本）。Arrow 不可能定理的原始陈述（Chapter V）。引用：第 42 章。
- **进阶。** B. Eastaugh, "Arrow's theorem, ultrafilters, and reverse mathematics"（arXiv:2306.06471v2，2024 年）。用超滤子证明 Arrow 定理，以及选民无穷时的情形在反推数学中的强度。引用：第 42、44 章。
- **进阶。** A. M. Pitts, *Lecture Notes on Denotational Semantics*（剑桥大学 2018/19 学年讲义）。程序语义，while 循环的意义由不动点定理给出。引用：第 43 章。
- **入门。** S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*（Cambridge University Press，2014 年；作者主页上的在线版）。PAC 可学习性和 VC 维的教材。引用：第 44 章。
- **专门。** S. Ben-David, P. Hrubeš, S. Moran, A. Shpilka, A. Yehudayoff, "On a learning problem that is independent of the set theory ZFC axioms"（arXiv:1711.05195v1，2017 年）。一个学习问题能否解决取决于连续统的大小，因而独立于 ZFC。引用：第 44 章。
- **进阶。** Y. Winter, "Choice Functions and the Scopal Semantics of Indefinites", *Linguistics and Philosophy* 20 (1997), 399–467。用选择函数解释不定名词短语的辖域。引用：第 45 章。

## 文献注记

各条的书目信息、内容说明和章节对应依据引用它的各章的文献注记。标"接续"的十部书，出版信息和目录见下列公开页面：

- Ferreirós 的书：Open Library 上 1999 年本（第 2 次印刷）的书目记录，有全书目录；EconPapers 上 2007 年第 2 版的书目记录。
- Moore 的书：Cambridge Core 上 *The Journal of Symbolic Logic* 第 49 卷（1984）对它的书评条目，其题名给出丛书、出版者、年份和页数；Open Library 的书目记录；书商网站 schweitzer-online.de 上 2011 年平装重印本（1982 年第一版的重印）的书目页，有全书目录和序言的开头几句。
- Herrlich、Kechris、Srivastava 和 Kanamori 的书：Open Library 的书目记录，以及 schweitzer-online.de 上的书目页，有出版者的内容简介和目录（Kanamori 的书是 2003 年第 2 版 2008 年的平装本）。
- Rubin 和 Rubin 的书：Elsevier 网上书店的书目页，有内容简介和目录；Cambridge Core 上 *The Journal of Symbolic Logic* 第 52 卷（1987）对它的书评条目。
- Tomkowicz 和 Wagon 的书：Cambridge Core 上这本书的页面，有出版信息、内容简介和目录。
- Schechter 的书：作者在 Vanderbilt University 的网页，有全书的简要目录、序言和关于选择公理各种形式的说明；Open Library 的书目记录。
- Johnstone 的书：Open Library 的书目记录和美国国会图书馆的目录页。

Larson 的文章的两个版本据作者网页上的修订本首页的脚注和 Association for Symbolic Logic 网站上 Lecture Notes in Logic 第 49 卷的页面。
