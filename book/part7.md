# 第七部分 其他基础理论中的选择公理

> 此外，层、置换表示、代数空间等方面的经验表明，适用于几何的"集合论"不仅应当适用于脱离时间、空间、定义环等等的*抽象*集合，也应当适用于确实沿着这些参数变化的更一般的集合。对这样的集合，逻辑通常是"直觉主义的"（就其形式性质而言），选择公理通常不成立，一个集合通常也不由它在 1 上定义的点决定。
>
> Further, experience with sheaves, permutation representations, algebraic spaces, etc., shows that a "set theory" for geometry should apply not only to *abstract* sets divorced from time, space, ring of definition, etc., but also to more general sets which do in fact develop along such parameters. For such sets, usually logic is "intuitionistic" (in its formal properties) usually the axiom of choice is false, and usually a set is not determined by its points defined over 1 only.
>
> F. William Lawvere，*Quantifiers and sheaves*（1970）

同一块大陆可以画在不同的地图上：有的画法保持面积，有的保持角度，没有一种画法什么都保持。哪些性质属于大陆本身，哪些只属于某种画法，要把几种地图摆在一起才看得出。数学也可以写在不同的基础理论上，选择公理在其中的处境各不相同。在有的理论里，证明"存在"就得拿出对象，选择公理几乎不用证明。在有的理论里，接受它就得接受每个命题非真即假。在许多可以做数学的体系里它不成立，还有的理论能否定它。这一部分回答两个问题：离开 ZF，选择公理的地位怎样随基础理论改变；它在 ZF 中的作用，哪些来自数学本身，哪些来自 ZF 的写法。

第 30 章从构造性数学开始，它要求每个"存在"都给出对象，推理中不用排中律，即"每个命题或者成立或者不成立"这条原理。在这种逻辑上的集合论中，Diaconescu 定理说选择公理推出排中律。Bishop 的构造性数学却仍然接受可数选择和依赖选择，因为自然数有标准的表示；也有人主张连可数选择也不用。第 31 章讲类型论，那里一个命题的证明本身是一个对象，"存在"的证明带着所说的那个对象。选择公理于是成了两行就能证完的定理。把"存在"换回只断言存在的意思，它又恢复集合论中的强度，并且推出排中律。章末看几种证明助手（检查形式证明的计算机程序）怎样对待选择公理。

第 32 章换一种基础：只谈对象和对象之间的映射，即范畴论。选择公理在这里写成"每个满态射都有右逆"，满态射是满射在范畴中的对应物。topos 是这样一类可以在其中做数学的体系，引文说的就是它们；在 topos 中，选择公理推出排中律，并且分成整体的和局部的两种说法。第 33 章把拓扑学改写成只谈开集、不谈点的无点拓扑，这种写法下的 Tychonoff 定理在 ZF 中就能证明。对紧 Hausdorff 空间的乘积，以及把每个布尔代数实现为一族集合的 Stone 表示定理，选择原理的作用是保证空间有足够多的点。一般的 Tychonoff 定理不同。由它推出选择公理时所用的那种空间（第 6 章）有开集分辨不出的点；改成只谈开集的写法时，这些点已经丢掉。第 34 章讲 Quine 的新基础系统，其中有一个以全体集合为元素的集合，Specker 证明这个系统否定选择公理；同一章还讲另一种避开悖论的办法，正集合论。

这一部分取用第一、二部分的选择公理和它的等价命题，第 7 章的弱选择原理，第 0.1 节的自然演绎，以及第 28 章的可计算分析；第 33 章还用到第 9 章的拓扑定理和 Hahn–Banach 定理。第八部分的第 35 章讨论非构造性的存在证明时回到第 30 章，第九部分的第 43 章讲计算机科学时用到第 30 至 32 章。初读全书时可以跳过这一部分；第 30 章是第 31、32 章的前提，第 34 章可以单独读。

引文出处：F. W. Lawvere, "Quantifiers and sheaves", *Actes du Congrès International des Mathématiciens*（Nice，1970），Tome 1, Gauthier-Villars, 1971, 329–334，引文在第 329 页。据国际数学联盟（mathunion.org）公开的会议文集扫描本。
