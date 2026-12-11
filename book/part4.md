# 第四部分 相容性与独立性

> 把命题 *A* 作为新公理加入，就它以确定的方式规定了任意无穷集这个含糊的概念而言，似乎给出了集合论公理的一个自然的完备化。
>
> The proposition *A* added as a new axiom seems to give a natural completion of the axioms of set theory, in so far as it determines the vague notion of an arbitrary infinite set in a definite way.
>
> Kurt Gödel，*The Consistency of the Axiom of Choice and of the Generalized Continuum-Hypothesis*（1938）

许多人曾想从 Euclid 几何的其他公理推出平行公理，都没有成功。后来人们在一个圆盘里画出一种几何，把与圆周垂直的圆弧和过圆心的弦都当作"直线"，其余公理照样成立，平行公理却不成立。只要平面几何本身不矛盾，平行公理就推不出来。选择公理也是这样：要证明它和它的否定都不能由 ZF 推出，就得造出满足 ZF 的公理的世界，使它在一个里成立，在另一个里不成立。这一部分回答：这样的世界怎样造，怎样判断其中什么成立，得到的结论确切地说了什么。

第 15 章准备工具：ZF 的模型是什么；"如果 ZF 相容，那么加上一条公理仍然相容"这类相对相容性的结论证明了什么；哪些概念在模型里和模型外意思相同。它还给出一个完整的例子：去掉正则公理的 ZF 如果相容，加上正则公理仍然相容。第 16 章造出第一个与选择公理有关的模型，即 Gödel 的可构造宇宙：从空集出发一层层往上，每层只收进能用公式从下面一层描述的子集。引文中的命题 *A* 说的正是"每个集合都在这个宇宙中"。这里有一个由公式给出的良序，选择公理因而成立，连续统假设及其推广也成立。结论是：如果 ZF 相容，加上选择公理仍然相容。

接下来造选择公理不成立的世界。第 17 章的办法最直观：加入彼此无法区分的对象，只保留对调这些对象时不变的东西，第 1 章的袜子例子在这里成为严格的证明。这样的置换模型属于带原子的集合论，一部分结论能借 Jech–Sochor 嵌入定理搬回 ZF。第 18 章不用这些对象。Cohen 的力迫法从一个只有可数多个元素的模型出发，在外面造出新的实数，加进去得到更大的模型；一次加入无穷多个彼此无法区分的新实数，再只保留对称的集合，就得到对称扩张。结论是：如果 ZF 相容，ZF 不能证明选择公理，连实数集族的可数选择也不能证明；同一前提下，ZFC 也不能证明连续统假设。第 19 章把另外几个模型摆在一起：全体实数是可数多个可数集之并的 Feferman–Lévy 模型，依赖选择公理成立、每个实数集都 Lebesgue 可测的 Solovay 模型，以及每个不可数的良序基数都能用可数多步走到的 Gitik 模型。Feferman–Lévy 模型只需 ZF 相容；Solovay 模型要假设 ZFC 加上一个不可达基数仍然相容，假设 ZFC 相容，ZFC 不能证明这样大的基数存在；Gitik 模型的前提更强。

这一部分是全书最难的部分，其他部分大多只用到它的结论。它用到第 0.1 节的模型和相容性，以及第 5 章的序数和累积层级；第 17 章和第 19 章还用到第 7 章的弱选择原理，第 19 章用到第 10 章的不可测集。第 7 章"不能反过来"的箭头和第三部分各章"假设 ZF 相容，ZF 不能证明"的结论，靠的大多是这里的方法；第五部分在这些世界里讨论集合论与分析。只想知道选择公理做了什么的读者可以跳过这一部分；想弄清独立性怎样证明的读者，应先读第 5 章。

引文出处：K. Gödel, "The Consistency of the Axiom of Choice and of the Generalized Continuum-Hypothesis", *Proceedings of the National Academy of Sciences of the U.S.A.* 24 (1938), 556–557，引文在第 557 页，命题 *A* 是第 556 页所说的"Every set is constructible"。据 PubMed Central 上这篇文章的页面（PMC1077160）所展示的原刊扫描页；*Stanford Encyclopedia of Philosophy* 的条目 "Kurt Gödel" 第 2.4.4 节也引了这句话，在 *A* 之后加了说明"(i.e., V = L)"。
