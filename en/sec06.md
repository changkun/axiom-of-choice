# Section 0.6: Background from Other Fields Used in Later Chapters

To get from one grid point to another on squared paper, one can say "3 squares right, 2 squares up", with negative numbers for left and down. The two steps "1 square right" and "1 square up" combine to give every route, and each route in only one way. The same holds with "1 square right" and "1 square diagonally up and to the right" instead. For example, "3 squares right, 2 squares up" is 2 diagonal steps followed by 1 step right. Linear algebra calls such a set of steps a basis.

Later chapters also use some concepts from linear algebra, abstract algebra, point-set topology, measure theory, functional analysis, and computability theory. This section gives their definitions and frequently used facts, with a small example for each concept, and does not develop the theories themselves. Several of these facts are often used in textbooks without comment, yet in fact require the axiom of choice of Chapter 1 or a weak form of it (Chapter 7). For each such fact, this section says which principle is needed and names the chapter that discusses it. All theorems of this section but one are proved in ZF.

## Linear algebra

Steps can be added, and they can be multiplied by numbers. The first question is which sets the "numbers" can be taken from.

::: {.definition label="Definition 0.6.1" title="Field"}
Let $K$ be a set with an addition $+$, a multiplication $\cdot$, and two distinct elements $0$ and $1$. It is called a **field** if the following hold. Addition and multiplication are both commutative and associative, and multiplication distributes over addition. Every $x\in K$ satisfies $x+0=x$ and $x\cdot 1=x$. Every $x$ has a $y$ with $x+y=0$. Every $x\neq 0$ has a $y$ with $x\cdot y=1$, and this $y$ is written $x^{-1}$.
:::

By the laws of operations and the reciprocals listed in Section 0.4, $\mathbb{Q}$, $\mathbb{R}$, and $\mathbb{C}$ are all fields. $\mathbb{Z}$ is not a field, because there is no integer $y$ with $2y=1$.

::: {.definition label="Definition 0.6.2" title="Vector space"}
Let $K$ be a field. Suppose that a set $V$ has an addition $(u,v)\mapsto u+v$ and a scalar multiplication $(a,v)\mapsto av$ ($a\in K$, $u,v\in V$). Then $V$ is called a **vector space** over $K$, and its elements are called vectors, if the following hold. Addition is commutative and associative. There is $0\in V$ such that every $v$ satisfies $v+0=v$, and every $v$ has a $w$ with $v+w=0$. Moreover $(ab)v=a(bv)$, $1v=v$, $a(u+v)=au+av$, and $(a+b)v=av+bv$.
:::

Let $V$ be a vector space over $K$. A vector of the form $a_1v_1+\dots+a_nv_n$ ($a_i\in K$, $v_i\in V$; for $n=0$ it is $0$) is called a **linear combination** of $v_1,\dots,v_n$. The set of all linear combinations of finitely many vectors of $S\subseteq V$ is called the set **spanned** by $S$; when it equals $V$, one says that $S$ spans $V$. A subset that contains $0$ and is closed under addition and scalar multiplication is called a **subspace**, and the set spanned by $S$ is the smallest subspace containing $S$. If, for any finitely many distinct vectors $v_1,\dots,v_n$ of $S$, the equation $a_1v_1+\dots+a_nv_n=0$ yields only $a_1=\dots=a_n=0$, then $S$ is called **linearly independent**; otherwise it is called linearly dependent. A linearly independent subset that spans $V$ is called a **basis** of $V$. Every vector is a linear combination of finitely many vectors of the basis. Leaving out terms with coefficient $0$, it can be written so in only one way; otherwise subtracting two such expressions would contradict linear independence.

::: {.example label="Example 0.6.1" title="The plane, polynomials, and the real numbers"}
The set $K^n$ of $n$-tuples with components in $K$, with componentwise addition and scalar multiplication, is a vector space over $K$. In $\mathbb{R}^2$, $e_1=(1,0)$ and $e_2=(0,1)$ form a basis, and $(3,2)=3e_1+2e_2$ is the "3 squares right, 2 squares up" of the beginning. $\{(1,0),(1,1)\}$ is also a basis: $(x,y)=(x-y)(1,0)+y(1,1)$, and $a(1,0)+b(1,1)=(a+b,b)=0$ implies $a=b=0$. $\{(1,0),(1,1),(0,1)\}$ spans $\mathbb{R}^2$ but is linearly dependent, because $(1,0)-(1,1)+(0,1)=0$.

The polynomials with coefficients in $K$ form a vector space over $K$, and $1,x,x^2,\dots$ form a basis. $\mathbb{R}$ is a vector space over $\mathbb{Q}$, where scalar multiplication is the multiplication of a real number by a rational number. In it, $\{1,\sqrt{2}\}$ is linearly independent: if $a+b\sqrt{2}=0$ and $b\neq 0$, then $\sqrt{2}=-a/b$ is rational, which contradicts Example 0.4.7; so $b=0$, and then $a=0$.
:::

When finitely many vectors span a space, some of them already form a basis: leave out vectors that are not needed until none can be left out.

::: {.theorem label="Theorem 0.6.1" title="A vector space spanned by a finite set has a basis [ZF]"}
Let $V$ be a vector space over a field $K$, and let a finite set $S\subseteq V$ span $V$. Then some subset of $S$ is a basis of $V$.
:::

::: {.proof}
The subsets of $S$ are all finite (Theorem 0.5.5), and those that span $V$ include at least $S$ itself. By Theorem 0.4.4, the numbers of elements of these subsets have a least value; take a subset $B$ that spans $V$ and has the least number of elements. Suppose that $B$ is linearly dependent, that is, there are distinct $v_1,\dots,v_n\in B$ and $a_1,\dots,a_n$, not all $0$, with $a_1v_1+\dots+a_nv_n=0$; we may assume $a_1\neq 0$. Then $v_1=-a_1^{-1}(a_2v_2+\dots+a_nv_n)$, so every linear combination of vectors of $B$ is a linear combination of vectors of $B\setminus\{v_1\}$. Hence $B\setminus\{v_1\}$ also spans $V$ but has fewer elements, a contradiction. So $B$ is a basis. The proof takes only one subset $B$; this is the existential elimination of Chapter 1 and does not use the axiom of choice.
:::

Without the condition "finite", the statement "every vector space has a basis" is equivalent to the axiom of choice (Chapter 6, Theorem 6.8). A basis of $\mathbb{R}$ as a vector space over $\mathbb{Q}$ is called a Hamel basis; Chapter 8 discusses it.

## Abstract algebra

Addition of integers, multiplication of nonzero rational numbers, and composition of bijections from a set to itself all combine two elements into one element. They obey the same few laws.

::: {.definition label="Definition 0.6.3" title="Group"}
Let $G$ be a set with an operation $(x,y)\mapsto xy$. It is called a **group** if the operation is associative, there is $e\in G$ such that every $x$ satisfies $xe=ex=x$, and every $x$ has a $y$ with $xy=yx=e$. The element $e$ is called the identity element; by associativity, $y$ is uniquely determined by $x$, and it is called the inverse, written $x^{-1}$. If any $x$ and $y$ satisfy $xy=yx$, then $G$ is called an **abelian group**. The operation is then often written as addition, the identity element as $0$, and the inverse as $-x$.
:::

A subset that contains $e$ and is closed under the operation and under taking inverses is called a **subgroup**. Let $G$ and $H$ be groups. A function $f\colon G\to H$ satisfying $f(xy)=f(x)f(y)$ is called a **homomorphism**. A homomorphism that is a bijection is called an **isomorphism**, and an isomorphism from $G$ to $G$ is called an **automorphism** of $G$. For other structures such as rings, fields, and vector spaces, a bijection that preserves all the operations is likewise called an isomorphism. An isomorphism from a structure to itself is called an automorphism.

::: {.example label="Example 0.6.2" title="Some groups"}
$(\mathbb{Z},+)$ is an abelian group, and the even numbers form a subgroup of it. $x\mapsto -x$ is an automorphism of this group; $x\mapsto 2x$ is a homomorphism but not a surjection, so it is not an automorphism. The nonzero rational numbers form an abelian group under multiplication. The bijection that sends $a+bi$ to $a-bi$ preserves the addition and the multiplication of complex numbers, and is an automorphism of the field $\mathbb{C}$.
:::

Arrange the letters $a$, $b$ and their opposites $a^{-1}$, $b^{-1}$ in strings of finite length, for example $ab^{-1}a$, with the rule that adjacent $aa^{-1}$, $a^{-1}a$, $bb^{-1}$, $b^{-1}b$ can be canceled. Figure 0.6.1 draws such strings as a tree: starting from the center, each step writes one letter at the end, never going back the way it came. In general, let $X$ be a set, and for each $x\in X$ add a new symbol $x^{-1}$ (for example, take the ordered pairs $(x,1)$ and $(x,-1)$ to represent $x$ and $x^{-1}$). A finite sequence of these symbols is called a word. A word that contains no adjacent $xx^{-1}$ or $x^{-1}x$ is called a reduced word. The empty sequence is called the empty word, and it is also a reduced word. The product of two reduced words is obtained by concatenating them and then repeatedly canceling adjacent $xx^{-1}$ and $x^{-1}x$ until no more cancellation is possible.

![Figure 0.6.1 Part of the free group on the letters a and b. The center is the empty word. A step to the right from a point means writing a at the end of the word; a step to the left writes the opposite of a, a step up writes b, and a step down writes the opposite of b. No step goes back the way it came, so the word at each point is a reduced word. The figure shows the seventeen reduced words of length at most 2, and they are all different.](../figures/en/svg/sec06-free-group.svg)

::: {.theorem label="Theorem 0.6.2" title="Free group [ZF]"}
Let $X$ be a set.

1. Canceling repeatedly in a word until no more cancellation is possible gives the same reduced word, whatever the order of the cancellations. The reduced words on $X$, with the multiplication above, form a group whose identity element is the empty word.
2. Let $G$ be a group and $g\colon X\to G$. There is exactly one homomorphism $h$ from this group to $G$ such that every $x\in X$ satisfies $h(x)=g(x)$, where $x$ is regarded as the reduced word with a single letter.
:::

**Proof idea.** The first half of item 1 is proved by induction on the length of the word. The difficulty is the case of two cancellations that share a letter. For example, in $aa^{-1}a$ one can cancel the first two letters or the last two, and both give $a$. Once this first half is known, $(uv)w$ and $u(vw)$ are both the result of canceling in the concatenation $uvw$, so the multiplication is associative. The inverse of $x_1\cdots x_n$ is the word obtained by writing the letters in reverse order and replacing each by its opposite. In item 2, $h$ replaces each $x$ in a reduced word by $g(x)$ and each $x^{-1}$ by $g(x)^{-1}$, and then multiplies in $G$. Words are finite sequences and cancellation is an operation of finitely many steps, so the proof does not use the axiom of choice. For a full proof, see the bibliographic notes.

This group is called the **free group** on $X$, written $F_X$. For $X=\{a,b\}$, $(ab)(b^{-1}a)=aa$; $ab$ and $ba$ are different reduced words, so $F_X$ is not an abelian group. Taking $G=(\mathbb{Z},+)$, $g(a)=1$, $g(b)=0$ in item 2 of Theorem 0.6.2 gives a homomorphism $h$. It sends each reduced word to the number of occurrences of $a$ in it minus the number of occurrences of $a^{-1}$. Chapter 11 uses a decomposition of this group to prove the Hausdorff paradox and the Banach–Tarski theorem, and Chapter 8 discusses the subgroups of free groups.

::: {.definition label="Definition 0.6.4" title="Rings and ideals"}
Let $R$ be a set with an addition, a multiplication, and elements $0$ and $1$. It is called a **ring** if the following hold. Under addition, $R$ is an abelian group with identity element $0$. Multiplication is associative, and $1x=x1=x$. Moreover $x(y+z)=xy+xz$ and $(y+z)x=yx+zx$. A ring whose multiplication is commutative is called a **commutative ring**. Let $R$ be a commutative ring. An additive subgroup $I$ of $R$ is called an **ideal** if $x\in I$ and $r\in R$ imply $rx\in I$. An ideal not equal to $R$ is called a **proper ideal**. A proper ideal not contained in any other proper ideal is called a **maximal ideal**. A proper ideal $P$ is called a **prime ideal** if $xy\in P$ implies $x\in P$ or $y\in P$.
:::

A field is a commutative ring with $0\neq 1$ in which every nonzero element has a multiplicative inverse. An ideal $I$ is proper if and only if $1\notin I$, because if $1\in I$, then every $r=r\cdot 1$ belongs to $I$. For $a\in R$, $(a)=\{ra:r\in R\}$ is an ideal.

::: {.example label="Example 0.6.3" title="Ideals of the ring of integers"}
In $\mathbb{Z}$, $(n)$ consists of the multiples of $n$. When $p$ is a prime, $p\mid xy$ implies $p\mid x$ or $p\mid y$, so $(p)$ is a prime ideal. It is also a maximal ideal. Suppose that an ideal $J$ properly contains $(p)$, and take $x\in J$ not divisible by $p$. Then the greatest common divisor of $x$ and $p$ is $1$, so there are integers $r$ and $s$ with $rx+sp=1$, and hence $1\in J$. $(0)$ is a prime ideal, because the product of two nonzero integers is not zero; it is not a maximal ideal, because it is properly contained in $(2)$. $(6)$ is not a prime ideal: $2\cdot 3\in(6)$, while neither $2$ nor $3$ belongs to $(6)$.

Replace the modulus $3$ of Example 0.3.4 by a positive integer $n$, and write $\mathbb{Z}/n$ for the quotient set. With the operations $[x]+[y]=[x+y]$ and $[x][y]=[xy]$, the results do not depend on the representatives (for the same reason as in Section 0.4), and $\mathbb{Z}/n$ is a commutative ring. The $\mathbb{Z}/12$ of Example 6.11 in Chapter 6 is such a ring. When $p$ is a prime and $[x]\neq[0]$, the $r$ above satisfies $[r][x]=[1]$, so $\mathbb{Z}/p$ is a field. Since $[2][3]=[0]$, while in a field the product of two nonzero elements is not zero, $\mathbb{Z}/6$ is not a field.
:::

In $\mathbb{Z}$, the maximal ideal $(p)$ is at the same time a prime ideal. In every commutative ring, maximal ideals are prime ideals.

::: {.theorem label="Theorem 0.6.3" title="Maximal ideals are prime ideals [ZF]"}
Let $R$ be a commutative ring and $M$ a maximal ideal of $R$. Then $M$ is a prime ideal.
:::

::: {.proof}
Suppose that $ab\in M$ and $a\notin M$. Let $J=\{m+ra:m\in M,\ r\in R\}$. The set $J$ is closed under addition, under taking negatives, and under multiplication by elements of $R$, so it is an ideal. It contains $M$ and $a$, so it properly contains $M$. By the maximality of $M$, $J$ is not a proper ideal, so $1\in J$, that is, there are $m\in M$ and $r\in R$ with $1=m+ra$. Then $b=mb+r(ab)$, and $mb$ and $r(ab)$ both belong to $M$, so $b\in M$.
:::

The statement "every commutative ring with $0\neq 1$ has a maximal ideal" is equivalent to the axiom of choice (Chapter 6, Theorem 6.9). The statement "every commutative ring with $0\neq 1$ has a prime ideal" is equivalent to the ultrafilter lemma of Chapter 7. The maximal ideals of $\mathbb{Z}$ and of $\mathbb{Z}/12$ can be written down directly, without these principles.

Let $K$ and $L$ be fields with $K\subseteq L$. If the operations of $K$ are the restrictions of those of $L$, then $L$ is called an **extension field** of $K$. An element of $L$ is called an **algebraic element** over $K$ if it is a root of some nonzero polynomial with coefficients in $K$. If every nonconstant polynomial with coefficients in $L$ has a root in $L$, then $L$ is called an **algebraically closed field**. An extension field $L$ of $K$ is called an **algebraic closure** of $K$ if it is an algebraically closed field and all its elements are algebraic elements over $K$.

::: {.example label="Example 0.6.4" title="Algebraic closures"}
The polynomial $x^2+1$ has no root in $\mathbb{R}$, so $\mathbb{R}$ is not an algebraically closed field. The fundamental theorem of algebra says that $\mathbb{C}$ is an algebraically closed field. The number $a+bi$ is a root of the real polynomial $(x-a)^2+b^2$, so $\mathbb{C}$ is an algebraic closure of $\mathbb{R}$. The elements of $\mathbb{C}$ that are algebraic over $\mathbb{Q}$ form a field; it is an algebraic closure of $\mathbb{Q}$, and $\sqrt{2}$ and $i$ both belong to it.
:::

Every field $K$ has an algebraic closure, and between any two algebraic closures of $K$ there is an isomorphism that sends each element of $K$ to itself. Both statements can be derived from the ultrafilter lemma (Chapters 7 and 8). For a countable field such as $\mathbb{Q}$, an algebraic closure can be constructed by adding roots of polynomials one at a time (Chapter 8).

## Point-set topology

To say that a point is "close to" a set, one need not measure distances; it is enough to know which sets count as regions around a point. On the real line, the open interval $(x-r,x+r)$ is a region around $x$.

::: {.definition label="Definition 0.6.5" title="Topological space"}
A family $\tau$ of subsets of a set $X$ is called a topology on $X$ if $\varnothing,X\in\tau$, the intersection of two members of $\tau$ belongs to $\tau$, and $\mathcal{U}\subseteq\tau$ implies $\bigcup\mathcal{U}\in\tau$. In that case $(X,\tau)$ is called a **topological space**. The members of $\tau$ are called **open sets**, and the complement in $X$ of an open set is called a **closed set**.
:::

::: {.example label="Example 0.6.5" title="Three topologies"}
A set $U\subseteq\mathbb{R}$ is called an open set if for each $x\in U$ there is $r>0$ such that the open interval $(x-r,x+r)\subseteq U$; this is the usual topology on $\mathbb{R}$. Open intervals are open sets, closed intervals are closed sets, and the half-open interval $[0,1)$ is neither. All the subsets of $X$ form a topology on $X$, called the **discrete topology**. When Chapter 6 proves that Tychonoff's theorem implies the axiom of choice, it uses on $Y=X\cup\{*\}$ the topology $\{\varnothing,\{*\},Y\}$, which has only three open sets.
:::

Let $A\subseteq X$. The intersection of all closed sets containing $A$ is the smallest closed set containing $A$; it is called the **closure** of $A$, written $\operatorname{cl}A$. The union of all open sets contained in $A$ is the largest open set contained in $A$; it is called the **interior** of $A$, written $\operatorname{int}A$. Taking complements shows that $x\in\operatorname{cl}A$ if and only if every open set containing $x$ meets $A$. If $\operatorname{cl}A=X$, that is, every nonempty open set meets $A$, then $A$ is said to be **dense** in $X$. In $\mathbb{R}$, the closure of the open interval $(0,1)$ is $[0,1]$, and $\operatorname{int}[0,1]$ is the open interval $(0,1)$. There is a rational number between any two different real numbers, so $\mathbb{Q}$ is dense, while $\operatorname{int}\mathbb{Q}=\varnothing$.

Let $X$ and $Y$ be topological spaces. If the preimage under $f\colon X\to Y$ of every open set of $Y$ is an open set, then $f$ is called a **continuous map**. For functions from $\mathbb{R}$ to $\mathbb{R}$, this is equivalent to the usual $\varepsilon$-$\delta$ definition. For example, $x\mapsto 2x$ is continuous: the preimage of an open set $U$ is $\{y/2:y\in U\}$, which is again an open set. If any two distinct points $x$ and $y$ lie in two disjoint open sets, one in each, then $X$ is called a **Hausdorff space**. $\mathbb{R}$ is a Hausdorff space: take $r=|x-y|/2$ ($|x|$ is the absolute value defined in Section 0.4); then the open intervals $(x-r,x+r)$ and $(y-r,y+r)$ are disjoint. The space $Y$ of Example 0.6.5 is not: the only open set containing a point $x\neq *$ is $Y$, which also contains $*$.

A family of open sets whose union is $X$ is called an **open cover** of $X$. If every open cover of $X$ has finitely many members whose union is already $X$, then $X$ is called a **compact space**. For $Y\subseteq X$, the sets of the form $U\cap Y$ ($U$ an open set of $X$) form a topology on $Y$, called the subspace topology. To say that $Y$ is compact means that it is a compact space in the subspace topology. In other words, whenever a family of open sets of $X$ has a union containing $Y$, finitely many of its members have a union containing $Y$. Finite topological spaces are all compact. The open interval $(0,1)$ is not compact. The open intervals $(1/(n+2),1)$ ($n\in\mathbb{N}$) form an open cover of it, and the union of finitely many of them is some open interval $(1/(m+2),1)$, which does not contain $1/(m+2)$.

::: {.theorem label="Theorem 0.6.4" title="Closed intervals are compact [ZF]"}
Let $a\le b$ be real numbers. Then the closed interval $[a,b]$ is a compact space in the subspace topology.
:::

::: {.proof}
Let $\mathcal{U}$ be a family of open sets of $\mathbb{R}$ whose union contains $[a,b]$. Let $S$ consist of those $x\in[a,b]$ for which finitely many members of $\mathcal{U}$ have a union containing $[a,x]$. Then $a\in S$, and $S$ has $b$ as an upper bound; by Theorem 0.4.6, let $s=\sup S$, so that $a\le s\le b$. Take $U\in\mathcal{U}$ with $s\in U$, and take $r>0$ such that the open interval $(s-r,s+r)\subseteq U$. Since $s-r$ is not an upper bound of $S$, take $x\in S$ with $x>s-r$, and then take finitely many members $U_1,\dots,U_k$ of $\mathcal{U}$ whose union contains $[a,x]$. For every $y\in[a,b]$ with $x\le y<s+r$, it follows that $[a,y]\subseteq U_1\cup\dots\cup U_k\cup U$, so $y\in S$. If $s<b$, then taking $y=\min(b,s+r/2)$ gives an element of $S$ greater than $s$, a contradiction. So $s=b$, and taking $y=b$ gives the conclusion. In the proof, $U$, $r$, $x$, and $U_1,\dots,U_k$ are each taken once, all by existential elimination, and the axiom of choice is not used.
:::

Take a family of closed sets in a compact space $X$. If any finitely many of them have a nonempty intersection, then the intersection of the whole family is nonempty. Otherwise their complements form an open cover, and finitely many of the complements already cover $X$. The intersection of the corresponding finitely many closed sets is then empty, a contradiction. This is precisely what Chapter 6 uses when it proves that Tychonoff's theorem implies the axiom of choice.

Let $(X_i)_{i\in I}$ be a family of topological spaces and $X=\prod_{i\in I}X_i$. For a finite set $J\subseteq I$ and open sets $U_j$ of $X_j$ ($j\in J$), the set $\{x\in X:\text{every }j\in J\text{ satisfies }x(j)\in U_j\}$ is called a basic open set; it restricts only finitely many coordinates. If each point of $G\subseteq X$ belongs to some basic open set contained in $G$, then $G$ is called an open set. The topology obtained in this way is called the **product topology**. Each projection $x\mapsto x(i)$ is continuous, because the preimage $\{x:x(i)\in U\}$ of an open set $U$ of $X_i$ is a basic open set.

::: {.example label="Example 0.6.6" title="The space of binary sequences"}
Give $\{0,1\}$ the discrete topology, and give $\{0,1\}^{\mathbb{N}}$ the product topology. For a finite string $s=s_0s_1\cdots s_{n-1}$ made of $0$ and $1$, write $N_s$ for the set of sequences that begin with $s$. It is a basic open set; for example, $N_{01}$ consists of the sequences with $x(0)=0$ and $x(1)=1$. Every basic open set is a union of finitely many sets $N_s$, so the open sets are the unions of finitely or infinitely many sets $N_s$. The space $\{0,1\}^{\mathbb{N}}$ is compact, and this can already be proved in ZF. Tychonoff's theorem, which asserts the same conclusion for arbitrarily many compact spaces, is equivalent to the axiom of choice (Chapter 6, Theorem 6.10).
:::

## Metric spaces and Baire category

::: {.definition label="Definition 0.6.6" title="Metric space"}
A function $d\colon X\times X\to\mathbb{R}$ on a set $X$ is called a metric if $d(x,y)\ge 0$, $d(x,y)=0$ if and only if $x=y$, $d(x,y)=d(y,x)$, and $d(x,z)\le d(x,y)+d(y,z)$; then $(X,d)$ is called a **metric space**. The set $B(x,r)=\{y\in X:d(x,y)<r\}$ is called an open ball. If for each point $x$ of $U$ there is $r>0$ with $B(x,r)\subseteq U$, then $U$ is called an open set. The topological properties of a metric space all refer to the topology obtained in this way.
:::

Open balls are open sets: when $y\in B(x,r)$, the triangle inequality gives $B(y,r-d(x,y))\subseteq B(x,r)$.

A sequence $(x_n)_{n\in\mathbb{N}}$ in $X$ is a function from $\mathbb{N}$ to $X$. If for each $\varepsilon>0$ there is $N$ such that $d(x_n,x)<\varepsilon$ whenever $n\ge N$, then the sequence is said to **converge** to $x$. If for each $\varepsilon>0$ there is $N$ such that $d(x_m,x_n)<\varepsilon$ whenever $m,n\ge N$, then it is called a Cauchy sequence. A metric space in which every Cauchy sequence converges is called a **complete metric space**. A topological space that has a countable dense subset is called **separable**.

::: {.example label="Example 0.6.7" title="The real numbers and binary sequences"}
The metric $d(x,y)=|x-y|$ gives the topology of $\mathbb{R}$ of Example 0.6.5, and its open balls are the open intervals. $\mathbb{R}$ is complete, and it is separable because $\mathbb{Q}$ is dense. $\mathbb{Q}$ with the same metric is not complete: the decimal truncations $1,1.4,1.41,\dots$ of $\sqrt{2}$ form a Cauchy sequence in $\mathbb{Q}$ that has no limit in $\mathbb{Q}$.

On $\{0,1\}^{\mathbb{N}}$, let $d(x,x)=0$, and for $x\neq y$ let $d(x,y)=2^{-n}$, where $n$ is the least natural number with $x(n)\neq y(n)$. This is a metric, and the open ball $B(x,2^{-n})$ is exactly $N_s$ with $s=x(0)x(1)\cdots x(n)$, so the metric gives the product topology of Example 0.6.6. From some term on, a Cauchy sequence no longer changes its first $n$ coordinates; taking the final value of each coordinate gives its limit, so this space is complete. The sequences with only finitely many coordinates equal to $1$ form a countable set, and each $N_s$ contains one of them, so the space is separable.
:::

In a metric space, the limit of a sequence in $A$ belongs to $\operatorname{cl}A$. Conversely, suppose that $x\in\operatorname{cl}A$; taking one element from each $A\cap B(x,2^{-n})$ gives a sequence converging to $x$. When there is no rule to follow, this requires the axiom of countable choice of Chapter 7. For all metric spaces, characterizing the closure by sequences is equivalent to the axiom of countable choice, and so is characterizing continuous maps by sequences. (The latter is sequential continuity: in Chapter 2, Definition 2.1, replace the real numbers by points of a metric space.) For all subsets of $\mathbb{R}$, characterizing the closure by sequences is equivalent to countable choice for families of subsets of $\mathbb{R}$. On the other hand, a function from $\mathbb{R}$ to $\mathbb{R}$ is continuous if and only if it is sequentially continuous. This can be proved in ZF (Chapter 2, Theorem 2.5). At a single point the situation is different. If $\mathbb{R}$ has an infinite subset that is Dedekind-finite (Chapter 2, Definition 2.2), then there is a function that is sequentially continuous at a point but not continuous at that point. Chapter 20 discusses this situation (Theorem 20.12).

If $\operatorname{int}\operatorname{cl}A=\varnothing$, then $A$ is said to be **nowhere dense**. If there is a sequence of nowhere dense sets $(A_n)_{n\in\mathbb{N}}$ with $A=\bigcup_{n\in\mathbb{N}}A_n$, then $A$ is called a **meager set**. In $\mathbb{R}$, singletons and $\mathbb{Z}$ are nowhere dense. $\mathbb{Q}$ is dense, yet it is a meager set: take the bijection $e$ from $\mathbb{N}$ to $\mathbb{Q}$ of Example 0.5.2; then $\mathbb{Q}=\bigcup_{n}\{e(n)\}$. Likewise, every countable subset of $\mathbb{R}$ is a meager set. Can a complete metric space be a meager set? The following statement is called the **Baire category theorem**: in every complete metric space, the intersection of countably many dense open sets is dense.

::: {.theorem label="Theorem 0.6.5" title="Baire category theorem for separable complete metric spaces [ZF]"}
Let $(X,d)$ be a separable complete metric space and $(U_n)_{n\in\mathbb{N}}$ a sequence of dense open sets. Then $\bigcap_{n\in\mathbb{N}}U_n$ is dense.
:::

::: {.proof}
Let $V$ be a nonempty open set; it is to be shown that $V$ meets $\bigcap_nU_n$. Take a countable dense subset $D$. It meets $V$, so it is nonempty; by Theorem 0.5.5, take a surjection $e\colon\mathbb{N}\to D$. By Example 0.5.2, $\mathbb{N}\times\mathbb{Q}$ is equinumerous with $\mathbb{N}$. Fix a bijection, and use it to arrange the pairs $(k,r)\in\mathbb{N}\times\mathbb{Q}$ with $r>0$ in a sequence, where $(k,r)$ stands for the closed ball $K(k,r)=\{y:d(e(k),y)\le r\}$.

For a nonempty open set $W$ and a natural number $n$, there is $(k,r)$ with $r<2^{-n}$ and $K(k,r)\subseteq W\cap U_n$. To find one, use that $U_n$ is dense: take $y\in W\cap U_n$ and $t>0$ with $B(y,t)\subseteq W\cap U_n$. Then take $k$ with $d(e(k),y)<t/3$ and a rational number $r$ with $0<r<\min(t/3,2^{-n})$. Now $K(k,r)\subseteq B(y,t)$. Let $g(n,W)$ be the first pair $(k,r)$ in the arrangement that satisfies the condition. By the recursion theorem (carrying the step number along, as in the proof of Theorem 0.5.9), there is a sequence $(k_n,r_n)$ with $(k_0,r_0)=g(0,V)$ and $(k_{n+1},r_{n+1})=g\bigl(n+1,B(e(k_n),r_n)\bigr)$. Then $K(k_0,r_0)\subseteq V\cap U_0$ and $K(k_{n+1},r_{n+1})\subseteq K(k_n,r_n)\cap U_{n+1}$.

Let $c_n=e(k_n)$. For $m\ge n$, $c_m\in K(k_n,r_n)$ and $d(c_m,c_n)\le r_n<2^{-n}$, so $(c_n)$ is a Cauchy sequence and converges to some $x$. From $d(c_n,x)\le r_n+d(c_m,x)$, letting $m$ grow gives $d(c_n,x)\le r_n$, that is, $x\in K(k_n,r_n)\subseteq U_n$. Also $x\in K(k_0,r_0)\subseteq V$. The proof fixes only $D$, $e$, and one bijection, and after that each step takes the first closed ball in the arrangement, so the axiom of choice is not used.
:::

Hence a nonempty separable complete metric space $X$ is not a meager set. If $X=\bigcup_nA_n$ with each $A_n$ nowhere dense, then the sets $X\setminus\operatorname{cl}A_n$ form a sequence of dense open sets, yet their intersection is empty, a contradiction. In particular, $\mathbb{R}$ is not a meager set and is therefore uncountable. Without the condition of separability, each step of the proof needs to take a point from an open ball with no rule to follow. In ZF, the Baire category theorem is equivalent to the axiom of dependent choice of Chapter 7.

If there is an open set $U$ such that $(A\setminus U)\cup(U\setminus A)$ is a meager set, then $A$ is said to have the **Baire property**. Open sets clearly have the Baire property. A closed set $F$ has it too. Take $U=\operatorname{int}F\subseteq F$; the set to be examined is then $F\setminus U$, which is closed. Every open set it contains is contained in $\operatorname{int}F$, that is, in $U$, and so is empty. Its interior is therefore empty, and it is nowhere dense. Chapters 10, 11, 22, and 24 discuss sets with the Baire property.

If a topological space $X$ is separable and some complete metric gives its topology, then $X$ is called a **Polish space**. $\mathbb{R}$, the closed interval $[0,1]$, and $\{0,1\}^{\mathbb{N}}$ are all Polish spaces. Let $x\in A\subseteq X$. If there is an open set $U$ with $U\cap A=\{x\}$, then $x$ is called an **isolated point** of $A$. A closed set without isolated points is called a **perfect set**. $[0,1]$ is a perfect set; $\{0\}\cup\{1/(n+1):n\in\mathbb{N}\}$ is a closed set, but $1$ is an isolated point of it; $\mathbb{Q}$ has no isolated points but is not a closed set. The perfect set property of Chapter 24 uses this concept.

Starting from $C_0=[0,1]$, divide each closed interval of $C_n$ into three equal parts and remove the middle open interval; this gives $C_{n+1}$. Figure 0.6.2 draws $C_0$ to $C_3$. $C_n$ consists of $2^n$ closed intervals of length $3^{-n}$. The set $C=\bigcap_{n\in\mathbb{N}}C_n$ is called the **Cantor set**.

![Figure 0.6.2 The first steps of the Cantor set. The top row is the closed interval C0 from 0 to 1. Each row below divides each closed interval of the row above into three equal parts and removes the middle open interval, giving C1, C2, and C3 in turn. Under each interval of C1 and C2 is written the binary string that labels it: at each step, taking the left third is marked 0 and taking the right third is marked 1. C3 consists of eight closed intervals, with total length 8/27.](../figures/en/svg/sec06-cantor.svg)

::: {.example label="Example 0.6.8" title="The Cantor set"}
By the labels of the figure, a binary sequence $x$ determines a sequence of nested intervals, the $n$th of which has left endpoint $\sum_{k<n,\ x(k)=1}2\cdot 3^{-(k+1)}$. Let $A=\{k:x(k)=1\}$; these left endpoints are the $s_A(n)$ of the proof of Theorem 0.5.9, and the intersection of the intervals is exactly one point $x_A$. Conversely, each point of $C$ belongs to exactly one interval of each $C_n$, and this determines a binary sequence. So $C=\{x_A:A\subseteq\mathbb{N}\}$, and by the proof of Theorem 0.5.9, $C$ is equinumerous with $\mathcal{P}(\mathbb{N})$, and hence with $\mathbb{R}$.

$C$ is an intersection of closed sets, so it is closed. Since $C\subseteq C_n$ and $C_n$ contains no interval of length greater than $3^{-n}$, the interior of $C$ is empty, and $C$ is nowhere dense. $C$ has no isolated points. The interval of $C_n$ that contains $x\in C$ has both endpoints in $C$, and at least one of them is not equal to $x$. As $n$ grows, the interval becomes arbitrarily short. So $C$ is a perfect set.
:::

## Measure theory

The length of an interval, the area of a figure, and the probability of an event each assign a nonnegative number to a set, and disjoint parts add up. Measure theory asks which sets can be assigned a value, and whether countably many disjoint parts can be added.

::: {.definition label="Definition 0.6.7" title="σ-algebras and measures"}
Let $X$ be a set. A family $\Sigma$ of subsets of $X$ is called a **σ-algebra** on $X$ if $\varnothing\in\Sigma$, $E\in\Sigma$ implies $X\setminus E\in\Sigma$, and the union of every sequence of sets $(E_n)_{n\in\mathbb{N}}$ in $\Sigma$ belongs to $\Sigma$. Its members are called **measurable sets**. A function $\mu\colon\Sigma\to[0,\infty]$ is called a **measure** if $\mu(\varnothing)=0$ and every sequence of pairwise disjoint sets $(E_n)_{n\in\mathbb{N}}$ in $\Sigma$ satisfies
$$
\mu\Bigl(\bigcup_{n\in\mathbb{N}}E_n\Bigr)=\sum_{n=0}^{\infty}\mu(E_n),
$$
and this equation is called **countable additivity**. A measure with $\mu(X)=1$ is called a **probability measure**.
:::

Here $[0,\infty]$ consists of the nonnegative real numbers together with one more element $\infty$, greater than all of them. The sum of a series of nonnegative terms is the supremum of its partial sums. When the partial sums have no upper bound or some term is $\infty$, the sum is $\infty$. If $\mu(E\cup F)=\mu(E)+\mu(F)$ is required only of two disjoint members, then $\mu$ is said to have **finite additivity**. Countable additivity implies finite additivity: take $E_0=E$, $E_1=F$, and all other $E_n=\varnothing$. Chapter 11 discusses functions that are defined on all subsets and have only finite additivity. A set contained in some $E\in\Sigma$ with $\mu(E)=0$ is called a **null set**.

::: {.example label="Example 0.6.9" title="A probability measure"}
$\mathcal{P}(X)$ is a σ-algebra. Take $a\in X$, and let $\mu(E)=1$ when $a\in E$ and $\mu(E)=0$ otherwise. In a sequence of pairwise disjoint sets at most one contains $a$, so $\mu$ is countably additive, and it is a probability measure.
:::

Let $X$ be a topological space. The σ-algebras that contain all open sets include at least $\mathcal{P}(X)$. Their intersection is again a σ-algebra, namely the smallest σ-algebra containing all open sets. Its members are called **Borel sets**. Open sets and closed sets are all Borel sets. In $\mathbb{R}$, singletons are closed sets, so $\mathbb{Q}=\bigcup_n\{e(n)\}$ and its complement, the set of irrational numbers, are both Borel sets.

In general, a function $\theta\colon\mathcal{P}(X)\to[0,\infty]$ is called an **outer measure** if $\theta(\varnothing)=0$, $A\subseteq B$ implies $\theta(A)\le\theta(B)$, and every sequence of subsets $(A_n)_{n\in\mathbb{N}}$ satisfies $\theta(\bigcup_nA_n)\le\sum_n\theta(A_n)$. For $A\subseteq\mathbb{R}$, let $m^*(A)$ be the infimum (the greatest lower bound) of the sums $\sum_{n=0}^{\infty}(b_n-a_n)$, taken over the sequences of half-open intervals $[a_n,b_n)$ ($a_n\le b_n$) whose union contains $A$. The value $m^*(A)$ is called the Lebesgue outer measure of $A$. If every $Y\subseteq\mathbb{R}$ satisfies $m^*(Y)=m^*(Y\cap A)+m^*(Y\setminus A)$, then $A$ is called a Lebesgue measurable set; in this case $m^*(A)$ is written $m(A)$ and is called the **Lebesgue measure** of $A$. For $A\subseteq\mathbb{R}$ and a real number $x$, write $A+x=\{a+x:a\in A\}$. Suppose that for every $A$ in the domain of $\mu$ and every real number $x$, the set $A+x$ is also in the domain and $\mu(A+x)=\mu(A)$. Then $\mu$ is said to have **translation invariance**.

::: {.theorem label="Theorem 0.6.6" title="Elementary properties of Lebesgue outer measure [ZF]"}
1. $m^*(\varnothing)=0$; $A\subseteq B$ implies $m^*(A)\le m^*(B)$; $m^*(A\cup B)\le m^*(A)+m^*(B)$.
2. Every $A\subseteq\mathbb{R}$ and every real number $x$ satisfy $m^*(A+x)=m^*(A)$.
3. Countable subsets of $\mathbb{R}$ have outer measure $0$.
4. For $a\le b$, $m^*([a,b))=m^*([a,b])=b-a$.
5. A set $A$ with $m^*(A)=0$ is a Lebesgue measurable set.
:::

::: {.proof}
(1) The empty set is covered by the sequence each of whose terms is $[0,0)$. A sequence of intervals that covers $B$ also covers $A$. For the last inequality, there is nothing to prove when $m^*(A)$ or $m^*(B)$ is $\infty$. Otherwise let $\varepsilon>0$. Take a sequence of intervals covering $A$ with total length at most $m^*(A)+\varepsilon$, and one covering $B$ with total length at most $m^*(B)+\varepsilon$. Interleaving the two sequences into one gives a sequence that covers $A\cup B$ and has total length at most $m^*(A)+m^*(B)+2\varepsilon$. (2) Translating a sequence of intervals by $x$ does not change its total length. (3) Let $A$ be nonempty and countable, and by Theorem 0.5.5 take a surjection $e\colon\mathbb{N}\to A$. The intervals $[e(n),e(n)+\varepsilon 2^{-n-1})$ cover $A$ and have total length $\varepsilon$. (4) For $\le$, cover $[a,b)$ by itself and $[a,b]$ by $[a,b+\varepsilon)$. For $\ge$, first take $[a,b]$. Extend the half-open intervals covering it slightly to the left into open intervals, reduce to a finite cover by Theorem 0.6.4, and then induct on the number of intervals. This routine verification is omitted; see the bibliographic notes. Since $[a,b]$ is the union of $[a,b)$ and $\{b\}$, (1) and (3) give $m^*([a,b])\le m^*([a,b))$, so $\ge$ also holds for $[a,b)$. (5) Let $Y\subseteq\mathbb{R}$. By (1), $m^*(Y\cap A)+m^*(Y\setminus A)\le 0+m^*(Y)\le m^*(Y\cap A)+m^*(Y\setminus A)$. Each time, the proof takes only finitely many objects.
:::

For example, $C\subseteq C_n$, and $C_n$ is the union of $2^n$ closed intervals of length $3^{-n}$. By items 1 and 4, $m^*(C)\le(2/3)^n$ holds for every $n$, so $m^*(C)=0$. By item 5 of Theorem 0.6.6, the Cantor set $C$ is a Lebesgue measurable set with $m(C)=0$, yet it is equinumerous with $\mathbb{R}$.

On the Lebesgue measurable sets, $m$ is countably additive. The proof has to take, for each of infinitely many sets, a sequence of intervals that covers it, and so it uses choice.

::: {.theorem label="Theorem 0.6.7" title="Lebesgue measure [countable choice]"}
1. $m^*$ is an outer measure on $\mathbb{R}$.
2. The Lebesgue measurable sets form a σ-algebra on $\mathbb{R}$ that contains all Borel sets, and $m$ is a measure on this σ-algebra.
3. If $E$ is a Lebesgue measurable set, then so is $E+x$, and $m(E+x)=m(E)$.
:::

**Proof idea.** Item 1: given $(A_n)_{n\in\mathbb{N}}$ and $\varepsilon>0$, take for each $n$ a sequence of half-open intervals that covers $A_n$ and has total length at most $m^*(A_n)+\varepsilon 2^{-n-1}$. Then use a bijection from $\mathbb{N}\times\mathbb{N}$ to $\mathbb{N}$ (Example 0.5.2) to arrange the countably many sequences into one. Choice is used in taking the sequences: for each $n$ such sequences of intervals exist, but no rule says which one to take. This is the axiom of countable choice of Chapter 7. Item 2 is Carathéodory's method. Using only the three properties of an outer measure, one proves two things. The sets satisfying the equation in the definition of Lebesgue measurable sets form a σ-algebra, and $m^*$ is countably additive on it. Then one verifies that each half-line $\{y:y<c\}$ is measurable. From this it follows that every open set is measurable, because an open set is the union of countably many open intervals with rational endpoints. This part uses choice no further. Item 3 follows from item 2 of Theorem 0.6.6. For a full proof, see the bibliographic notes.

Without countable choice, this theorem can fail. Chapter 19 gives a model of ZF in which $\mathbb{R}$ is the union of a sequence of countable sets $(A_n)_{n\in\mathbb{N}}$. In this model, let $B_n=A_n\setminus\bigcup_{k<n}A_k$. These sets are pairwise disjoint and all countable, and their union is $\mathbb{R}$. By Theorem 0.6.6 they all have outer measure $0$ and are Lebesgue measurable sets. If $m$ were countably additive, then $m(\mathbb{R})=0$, which contradicts $m^*([0,1))=1$. Likewise, each $A_n$ is a meager set, while by Theorem 0.6.5 $\mathbb{R}$ is not a meager set. So in this model the union of countably many meager sets need not be a meager set. With the axiom of countable choice, it always is: take for each meager set a sequence of nowhere dense sets, and arrange all of them into one sequence. Assuming that ZF is consistent, ZF proves neither that $m$ is countably additive nor that the union of countably many meager sets is a meager set. Chapter 10 uses the axiom of choice to construct Lebesgue nonmeasurable sets.

## Functional analysis

Adding length to a vector space makes it possible to speak of convergence and continuity.

::: {.definition label="Definition 0.6.8" title="Norms and inner products"}
Let $V$ be a vector space over $\mathbb{R}$ or $\mathbb{C}$; this field is called the field of scalars. A function $x\mapsto\|x\|$ is called a **norm** if $\|x\|\ge 0$, $\|x\|=0$ if and only if $x=0$, $\|ax\|=|a|\,\|x\|$ ($|a|$ is the absolute value of Section 0.4, which is the modulus when $a$ is a complex number), and $\|x+y\|\le\|x\|+\|y\|$. The space $V$ together with a norm is called a **normed space**. The function $d(x,y)=\|x-y\|$ is a metric, and a normed space that is complete in this metric is called a **Banach space**. An **inner product** on $V$ is a function $(x,y)\mapsto\langle x,y\rangle$ with values in the field of scalars that has three properties. It is linear in the first variable. The value $\langle y,x\rangle$ is the complex conjugate of $\langle x,y\rangle$ (the $a-bi$ that corresponds to $a+bi$ in Example 0.6.2). When $x\neq 0$, $\langle x,x\rangle$ is a positive real number. The function $\|x\|=\sqrt{\langle x,x\rangle}$ is a norm, and a space that is complete in it is called a **Hilbert space**.
:::

::: {.example label="Example 0.6.10" title="Two sequence spaces"}
The bounded sequences of real numbers $x=(x_n)_{n\in\mathbb{N}}$, with termwise addition and scalar multiplication, form a vector space over $\mathbb{R}$, and $\|x\|=\sup_n|x_n|$ is a norm. This space is a Banach space; limits can be found coordinate by coordinate, and the verification is omitted. It is not separable: two different binary sequences are at distance $1$. Suppose that $D$ is a countable dense subset. Take a surjection $e\colon\mathbb{N}\to D$, and for each binary sequence $s$ let $h(s)$ be the least $k$ with $\|e(k)-s\|<1/2$. Then $h(s)=h(t)$ implies $\|s-t\|<1$, that is, $s=t$, so $h$ is an injection from $\{0,1\}^{\mathbb{N}}$ to $\mathbb{N}$, which contradicts the uncountability of $\{0,1\}^{\mathbb{N}}$ (Section 0.5).

The set of all real sequences whose sum of squares converges is written $\ell^2$. The function $\langle x,y\rangle=\sum_nx_ny_n$ is an inner product (since $|x_ny_n|\le(x_n^2+y_n^2)/2$, the series converges), and $\ell^2$ is a Hilbert space. It is separable: the sequences with only finitely many terms other than $0$ and with all terms rational form a countable dense subset.
:::

Let $V$ and $W$ be vector spaces over the same field. A function $T\colon V\to W$ satisfying $T(x+y)=Tx+Ty$ and $T(ax)=aTx$ is called a **linear operator**; when $W$ is the field of scalars itself, it is called a **linear functional**. Let $V$ and $W$ be normed spaces. If there is a real number $c$ such that every $x$ satisfies $\|Tx\|\le c\|x\|$, then $T$ is called a **bounded linear operator**.

::: {.theorem label="Theorem 0.6.8" title="Boundedness and continuity [ZF]"}
A linear operator $T\colon V\to W$ between normed spaces is a continuous map if and only if it is a bounded linear operator.
:::

::: {.proof}
Suppose that $\|Tx\|\le c\|x\|$. Replacing $c$ by $\max(c,0)$ keeps the inequality true, so one may assume $c\ge 0$. For an open set $U$ of $W$ and $x\in T^{-1}[U]$, take $r>0$ with $B(Tx,r)\subseteq U$. If $\|y-x\|<r/(c+1)$, then $\|Ty-Tx\|=\|T(y-x)\|<r$, so $B(x,r/(c+1))\subseteq T^{-1}[U]$, and the preimage is an open set. Conversely, suppose that $T$ is continuous. Since $T0=0$ and the open ball $B(0,1)$ is an open set, $T^{-1}[B(0,1)]$ is an open set containing $0$; take $\delta>0$ such that $B(0,\delta)$ is contained in it. For $x\neq 0$, the vector $y=\frac{\delta}{2\|x\|}x$ satisfies $\|y\|<\delta$, so $\|Ty\|<1$, that is, $\|Tx\|<\frac{2}{\delta}\|x\|$. For $x=0$, $T0=0$, and both sides are $0$. So $c=2/\delta$ satisfies the definition, and $T$ is a bounded linear operator.
:::

The bounded linear functionals on a normed space $V$, with pointwise addition and scalar multiplication, form a vector space, and $\|f\|=\sup\{|f(x)|:\|x\|\le 1\}$ is a norm on it. This normed space is called the **dual space** of $V$, written $V^*$. On the space of bounded sequences of real numbers, $f(x)=x_0$ is a bounded linear functional with $\|f\|=1$. On $\ell^2$, for fixed $y$, $x\mapsto\langle x,y\rangle$ is a bounded linear functional, because $|\langle x,y\rangle|\le\|x\|\,\|y\|$. Whether a nonzero normed space always has a nonzero bounded linear functional is answered by the Hahn–Banach theorem; Chapters 7 and 9 discuss the choice principles it requires. Whether there are discontinuous linear functionals is discussed in Chapters 8 and 22.

## Computability and the arithmetical hierarchy

To decide whether $7919$ is a prime, one can divide it by $2$ through $7918$ in turn, and after finitely many steps one is certain to get the answer. The following definition makes "computable by such steps" precise. Write $\vec n=(n_1,\dots,n_k)$.

::: {.definition label="Definition 0.6.9" title="Computable functions"}
The members of the smallest class of functions from $\mathbb{N}^k$ ($k\ge 1$) to $\mathbb{N}$ that satisfies the following conditions are called **computable functions**:

1. the constant function $0$, the successor function $n\mapsto n+1$, and the projections $\vec n\mapsto n_i$ belong to the class;
2. it is closed under composition: if $h$ and $g_1,\dots,g_m$ belong to it, then $\vec n\mapsto h(g_1(\vec n),\dots,g_m(\vec n))$ belongs to it;
3. it is closed under primitive recursion: if $g$ and $h$ belong to it, then the $f$ determined by $f(\vec n,0)=g(\vec n)$ and $f(\vec n,y+1)=h(\vec n,y,f(\vec n,y))$ belongs to it;
4. it is closed under minimization: if $g$ belongs to it and for every $\vec n$ there is $y$ with $g(\vec n,y)=0$, then the function that sends $\vec n$ to the least such $y$ belongs to it.
:::

Addition is obtained by primitive recursion from $f(n,0)=n$ and $f(n,y+1)=f(n,y)+1$, and multiplication is then obtained from addition. Other ways of making "algorithm" precise, such as Turing machines, give the same class of functions. The Church–Turing thesis asserts that the functions computable by an algorithm are exactly this class. If the characteristic function of $R\subseteq\mathbb{N}^k$ is computable, then $R$ is called a **decidable predicate**. "$n$ is a prime" and "$m\le n$" are decidable predicates; the halting problem for Turing machines gives an undecidable predicate.

Add the relation symbol $<$ to the language of arithmetic of Example 0.1.1 and interpret it in $\mathbb{N}$ as the usual order. The sentences of this language are called **arithmetical statements**, and their quantifiers range over the natural numbers. Quantifiers of the form $\forall x<t\,\varphi$ and $\exists x<t\,\varphi$ (where the term $t$ does not contain $x$) are called bounded quantifiers. A formula is called a $\Sigma^0_n$ formula if it begins with $n$ alternating blocks of quantifiers, the first of them a block of existential quantifiers, and its remaining part contains only bounded quantifiers. If the first block is universal, it is called a $\Pi^0_n$ formula. Classifying formulas, and the predicates they define, in this way gives the **arithmetical hierarchy**. The predicates that can be defined both by a $\Sigma^0_1$ formula and by a $\Pi^0_1$ formula are exactly the decidable predicates. For each $n\ge 1$ there is a predicate that can be defined by a $\Pi^0_n$ formula but not by a $\Sigma^0_n$ formula, so the levels are all different.

::: {.example label="Example 0.6.11" title="The levels of two conjectures"}
"$p$ is a prime" can be written with bounded quantifiers only. Goldbach's conjecture says that every even number greater than $2$ is the sum of two primes. It is written $\forall n\,\varphi(n)$, where $\varphi(n)$ says "$n$ is not an even number greater than $2$, or there are $p<n$ and $q<n$, both prime, with $p+q=n$". This formula contains only bounded quantifiers, so the conjecture is a $\Pi^0_1$ statement. If the conjecture does not hold, there is a counterexample $n$, and a finite computation on $n$ suffices to confirm the counterexample. The twin prime conjecture, "for every $m$ there is $p>m$ such that $p$ and $p+2$ are both prime", is a $\Pi^0_2$ statement.
:::

Chapter 27 proves that the arithmetical statements provable in ZF together with the axiom of choice are also provable in ZF. Chapter 28 also uses these concepts when it discusses subsystems of second-order arithmetic.

## Lean formalization

All eight theorems of this section have formal proofs in Lean. They are all in the library `AC`, which is built on Mathlib, and are divided by topic among four files under `lean/AC/Sec06/`. The formulation is the same as in Chapter 6: sets are written as types, and subsets as `Set α`. Fields, vector spaces, groups, commutative rings and ideals, metric spaces, and normed spaces are Mathlib's `Field`, `Module`, `Group`, `CommRing` and `Ideal`, `MetricSpace`, and `NormedSpace`. These agree with the definitions of this section. The part on computability and the arithmetical hierarchy has no numbered theorems and no Lean declarations.

**How the statements are written.** The basis of Theorem 0.6.1 is, as in Chapter 6, a subset that is linearly independent (`LinearIndepOn K id B`) and spans $V$ (`Submodule.span K B = ⊤`). The words of Theorem 0.6.2 are lists `List (X × Bool)`, with $(x,1)$ and $(x,-1)$ written `(x, true)` and `(x, false)`. Mathlib's `FreeGroup.Red` is repeated cancellation, and `FreeGroup.IsReduced` says that the word contains no adjacent $xx^{-1}$ or $x^{-1}x$. The two main declarations of item 1 are as follows, where `u.1` is the reduced word `u` as a list, and `++` is concatenation:

```lean
theorem exists_unique_reduced {X : Type u} (L : List (X × Bool)) :
    ∃! L', FreeGroup.Red L L' ∧ FreeGroup.IsReduced L'

theorem ReducedWord.red_mul {X : Type u} (u v : ReducedWord X) :
    FreeGroup.Red (u.1 ++ v.1) (u * v).1
```

The group structure `AC.Sec06.ReducedWord.instGroup` on the type `ReducedWord X` of reduced words is carried over from Mathlib's `FreeGroup X`. Mathlib defines the free group as the set of equivalence classes of words under cancellation, and `FreeGroup.toWord` sends each equivalence class to the unique reduced word in it. The declaration `red_mul` says that the product is the reduced word obtained by concatenating and canceling. By `exists_unique_reduced` there is only one such word, so this is exactly the multiplication of the text. `ReducedWord.one_val` says that the identity element is the empty word. Item 2 is stated for the same group, and the reduced word with a single letter is `ReducedWord.of x`.

Theorem 0.6.4 is written according to the explanation of compactness of a subspace in the text. When the union `⋃₀ 𝒰` of a family `𝒰` of open sets of $\mathbb{R}$ contains `Icc a b`, that is, $[a,b]$, some finite subfamily `𝒱` has a union containing it. Completeness in Theorem 0.6.5 is Mathlib's `CompleteSpace`, which is defined by Cauchy filters (filters are defined in Chapter 7). For metric spaces it is equivalent to the convergence of every Cauchy sequence (`Metric.complete_of_cauchySeq_tendsto`). Separability is `SeparableSpace`. Meager sets, the Baire property, and perfect sets are written in `lean/AC/Sec06/Topology.lean` as `IsMeagerSet`, `HasBaireProperty`, and `IsPerfectSet`. They follow the definitions of this section and apply to arbitrary topological spaces. Later chapters use these definitions, for example Chapters 10, 22, 24, and 25. Nowhere density is Mathlib's `IsNowhereDense`, that is, the interior of the closure is empty, and `isPerfectSet_iff_perfect` proves that being a perfect set is the same as Mathlib's `Perfect`. The field of scalars of Theorem 0.6.8 is written `RCLike 𝕜`, which Mathlib uses to treat $\mathbb{R}$ and $\mathbb{C}$ together.

The statements of measure theory follow the definitions of the text and do not use Mathlib's measures. `ℝ≥0∞` is $[0,\infty]$, and `ENNReal.ofReal` regards a nonnegative real number as an element of it. `∑'` is the sum of a series, `⨅` is the infimum, and `Ico a b` is $[a,b)$:

```lean
def IsIcoCover (A : Set ℝ) (a b : ℕ → ℝ) : Prop :=
  (∀ n, a n ≤ b n) ∧ A ⊆ ⋃ n, Ico (a n) (b n)

noncomputable def lebesgueOuter (A : Set ℝ) : ℝ≥0∞ :=
  ⨅ (a : ℕ → ℝ) (b : ℕ → ℝ) (_ : IsIcoCover A a b), ∑' n, ENNReal.ofReal (b n - a n)
```

Lebesgue measurable sets, outer measures, σ-algebras, and measures are `IsLebesgueMeasurable`, `IsOuterMeasure`, `IsSigmaAlgebra`, and `IsMeasureOn`, each following the text clause by clause. A measure is written as a function defined on all subsets, and its values outside the σ-algebra play no role. Borel sets are written `MeasurableSet[borel ℝ] E`, where `borel ℝ` is the smallest σ-algebra containing all open sets. The set $A+x$ is written as the image `(· + x) '' A`. Countability is Mathlib's `Set.Countable`, that is, having an injection into $\mathbb{N}$, which by Theorem 0.5.5 agrees with Definition 0.5.3.

**Which proofs follow the text.** Theorems 0.6.1, 0.6.3, 0.6.4, 0.6.6, 0.6.7, and 0.6.8 follow the argument of the text. Theorem 0.6.1 takes, among the subsets spanning $V$, one with the least number of elements. Theorem 0.6.8, as in the text, first replaces $c$ by $\max(c,0)$, so that the radius $r/(c+1)$ is positive. In item 3 of Theorem 0.6.6 and item 1 of Theorem 0.6.7, the $\varepsilon 2^{-n-1}$ is replaced by a sequence of positive numbers whose sum is less than $\varepsilon$ (`ENNReal.exists_pos_sum_of_countable`). The text omits the verification of $\ge$ in item 4 of Theorem 0.6.6. Here the Lean proof uses Mathlib's Lebesgue measure `volume`. The theorem `MeasureTheory.measure_iUnion_le` says that the measure of the union of countably many sets is at most the sum of the measures of the sets. By it, `Real.volume_Icc`, and `Real.volume_Ico`, the total length of every covering sequence is at least $b-a$. Carathéodory's method in item 2 of Theorem 0.6.7 cites Mathlib's results for general outer measures, `MeasureTheory.OuterMeasure.isCaratheodory_iUnion` and `MeasureTheory.OuterMeasure.f_iUnion`. The measurability of half-lines is verified as in the text, and `borel_eq_generateFrom_Iio` then gives the measurability of Borel sets. Theorem 0.6.2 cites `FreeGroup.Red.church_rosser` and `FreeGroup.lift`, and Theorem 0.6.5 cites `dense_iInter_of_isOpen_nat`. Mathlib also has `exists_linearIndependent` (which does not require finiteness), `Ideal.IsMaximal.isPrime`, `isCompact_Icc`, and `SemilinearMapClass.bound_of_continuous`.

**Choice and the axiom reports.** How to read the reports, and how to read the rows that take a choice principle as a hypothesis, is explained in the section "Lean formalization" of Chapter 1. The report of every row of the table below contains `Classical.choice`; it comes from Mathlib and does not show whether the theorem needs the axiom of choice. Theorem 0.6.7 is labeled [countable choice], and its items 1 and 2 take as a hypothesis the axiom of countable choice on the lowest level of types:

```lean
theorem isOuterMeasure_lebesgueOuter (hCC : CountableChoice.{0}) :
    IsOuterMeasure lebesgueOuter
```

The hypothesis is used only in the step where the text uses choice, taking a sequence of covering intervals for each $A_n$. `Nat.pairEquiv` then arranges them into one sequence. Item 2 uses item 1 and carries the same hypothesis; item 3 uses only item 2 of Theorem 0.6.6 and has no hypothesis. The axiom of countable choice is itself provable in `AC`. So these two rows confirm that the argument as written is correct, and do not show that the hypothesis is necessary. All the other theorems are [ZF] and have no hypotheses, and Lean does not check that their proofs avoid choice either. This is especially so for Theorem 0.6.5: Mathlib's proof does not use separability, but uses the axiom of choice to fix a closed ball for each point and each radius. The condition of separability is written into the statement so that the statement is the same as the theorem of the text. Lean confirms that this statement holds, not that it is provable in ZF. The same goes for the $\ge$ of item 4 of Theorem 0.6.6. When Mathlib proves the inequality cited there, it takes a covering sequence for each set. This is exactly the step in which Theorem 0.6.7 uses countable choice.

| Text | Lean declaration | File | Axiom report |
| --- | --- | --- | --- |
| Theorem 0.6.1 | `AC.Sec06.exists_basis_subset_of_finite` | [AC/Sec06/Algebra.lean](../lean/AC/Sec06/Algebra.lean) | has `Classical.choice` |
| Theorem 0.6.2(1) | `AC.Sec06.exists_unique_reduced`, `AC.Sec06.ReducedWord.red_mul`, `AC.Sec06.ReducedWord.one_val` | [AC/Sec06/Algebra.lean](../lean/AC/Sec06/Algebra.lean) | has `Classical.choice` |
| Theorem 0.6.2(2) | `AC.Sec06.ReducedWord.exists_unique_hom` | [AC/Sec06/Algebra.lean](../lean/AC/Sec06/Algebra.lean) | has `Classical.choice` |
| Theorem 0.6.3 | `AC.Sec06.isPrime_of_isMaximal` | [AC/Sec06/Algebra.lean](../lean/AC/Sec06/Algebra.lean) | has `Classical.choice` |
| Theorem 0.6.4 | `AC.Sec06.Icc_finite_subcover` | [AC/Sec06/Topology.lean](../lean/AC/Sec06/Topology.lean) | has `Classical.choice` |
| Theorem 0.6.5 | `AC.Sec06.baire_of_separable` | [AC/Sec06/Topology.lean](../lean/AC/Sec06/Topology.lean) | has `Classical.choice` |
| Theorem 0.6.6(1) | `AC.Sec06.lebesgueOuter_empty`, `AC.Sec06.lebesgueOuter_mono`, `AC.Sec06.lebesgueOuter_union_le` | [AC/Sec06/Measure.lean](../lean/AC/Sec06/Measure.lean) | has `Classical.choice` |
| Theorem 0.6.6(2) | `AC.Sec06.lebesgueOuter_translate` | [AC/Sec06/Measure.lean](../lean/AC/Sec06/Measure.lean) | has `Classical.choice` |
| Theorem 0.6.6(3) | `AC.Sec06.lebesgueOuter_countable` | [AC/Sec06/Measure.lean](../lean/AC/Sec06/Measure.lean) | has `Classical.choice` |
| Theorem 0.6.6(4) | `AC.Sec06.lebesgueOuter_Ico_Icc` | [AC/Sec06/Measure.lean](../lean/AC/Sec06/Measure.lean) | has `Classical.choice` |
| Theorem 0.6.6(5) | `AC.Sec06.isLebesgueMeasurable_of_null` | [AC/Sec06/Measure.lean](../lean/AC/Sec06/Measure.lean) | has `Classical.choice` |
| Theorem 0.6.7(1) | `AC.Sec06.isOuterMeasure_lebesgueOuter` | [AC/Sec06/Measure.lean](../lean/AC/Sec06/Measure.lean) | has `Classical.choice` |
| Theorem 0.6.7(2) | `AC.Sec06.lebesgue_sigmaAlgebra_measure` | [AC/Sec06/Measure.lean](../lean/AC/Sec06/Measure.lean) | has `Classical.choice` |
| Theorem 0.6.7(3) | `AC.Sec06.isLebesgueMeasurable_translate` | [AC/Sec06/Measure.lean](../lean/AC/Sec06/Measure.lean) | has `Classical.choice` |
| Theorem 0.6.8 | `AC.Sec06.continuous_iff_bounded` | [AC/Sec06/Normed.lean](../lean/AC/Sec06/Normed.lean) | has `Classical.choice` |

## Bibliographic notes

Where the full proofs are found:

- Fields and vector spaces: J. S. Milne, *Fields and Galois Theory* (lecture notes, version 5.10, 2022), Definition 1.1; S. Axler, *Linear Algebra Done Right* (4th edition, 2024), 1.20, 2.2, 2.4, 2.15, 2.26, where the field of scalars is $\mathbb{R}$ or $\mathbb{C}$. Theorem 0.6.1: 2.30 of Axler's book removes one by one the vectors that lie in the set spanned by the vectors before them, and reaches the same conclusion.
- Groups, subgroups, homomorphisms, and automorphisms: J. S. Milne, *Group Theory* (lecture notes, version 4.01, 2025), Definition 1.1, 1.6, Definition 1.20, the definition of a subgroup in chapter 1 (before Example 1.12), and the passage "Automorphisms of groups" at the beginning of chapter 3. Theorem 0.6.2: Proposition 2.1, 2.2, 2.3 in the section "Free groups" of chapter 2 of the same notes.
- Rings, ideals, and algebraic closures: Milne, *Fields and Galois Theory*, the passage "Rings" in chapter 1, Definition 1.44, Proposition 1.46, Corollary 1.47; in chapter 6, Proposition 6.3 (Zorn's lemma implies that maximal ideals exist), Remark 6.4 (the existence of prime ideals is equivalent to the ultrafilter lemma), the third proof of the existence of algebraic closures, and Theorem 6.6 and Remark 6.7 (the isomorphism uses only the ultrafilter lemma); the beginning of chapter 6 also explains that an algebraic closure of a countable field can be constructed by adding roots one at a time. Theorem 0.6.3 and Example 0.6.3: T. W. Judson, *Abstract Algebra: Theory and Applications* (LibreTexts edition), Corollary 16.40, Example 16.36, and Example 16.39 in Section 16.6. That bases of vector spaces, maximal ideals, and Tychonoff's theorem are equivalent to the axiom of choice, and that the existence of algebraic closures is weaker than the axiom of choice: J. L. Bell, "The Axiom of Choice" (*Stanford Encyclopedia of Philosophy*, revised 2021), Section 4.
- Topological spaces, continuous maps, Hausdorff spaces, compactness, and density: D. H. Fremlin, *Measure Theory*, the appendix to volume 2, 2A3A, 2A3B, 2A3E, 2A3N, 2A3U; product topologies, nowhere dense sets, and meager sets: the appendix to volume 3, 3A3I, 3A3K, 3A3F. Theorem 0.6.4: part (b)(i) of the proof of 2A2F in volume 2 uses the same supremum argument; 561B of volume 5 points out that the Heine–Borel theorem holds in ZF, and 561D gives the compactness in ZF of countable products such as $\{0,1\}^{\mathbb{N}}$.
- Sequences and choice: H. Herrlich, "Choice principles in elementary topology and analysis" (*Commentationes Mathematicae Universitatis Carolinae* 38, 1997), items 1 and 9 of Theorem 1.1 and the remark after it on functions from $\mathbb{R}$ to $\mathbb{R}$, and items 1, 3, and 17 of Theorem 2.4.
- Metric spaces, Baire category, Polish spaces, and perfect sets: A. Tserunyan, *Introduction to Descriptive Set Theory* (lecture notes, October 2026 version), Definition 1.1, the beginning of section 4 and Caution 4.1, Definition 6.1, Proposition 6.2, Definition 6.4, Proposition 6.9, Theorem 6.12, Definition 9.1, and the argument in the proof of Proposition 9.2 that closed sets have the Baire property. Theorem 0.6.5: 561E(a) of volume 5 of Fremlin gives the same argument for complete metric spaces with a well-orderable dense subset; Herrlich's paper points out after Theorem 2.4 that the separable case holds in ZF and that the axiom of dependent choice implies the general case. The general case is equivalent to the axiom of dependent choice: J. Brown and L. O. Clark, "A groupoid formulation of the Baire category theorem" (arXiv:1209.2912), section 1, which cites papers by C. E. Blair from 1977 and by R. Goldblatt from 1985.
- Measure: Fremlin, volume 1, 111A, 111G, 112A, 112D, 113A, 113C, 114C, 114D, 114E, 114G, translation invariance 134A, the Cantor set 134G. Theorem 0.6.6: 565B of volume 5 proves items 1 and 4 in ZF, and the beginning of §565 points out that without countable choice $m^*$ can fail to be an outer measure; the full proof of item 4 is in 114D(b) of volume 1. Theorem 0.6.7: 113C, 114D, 114G, and 134A of volume 1; 566B of volume 5 explains that countable choice suffices to complete these proofs. The model in which $\mathbb{R}$ is the union of countably many countable sets: 561A of volume 5 (citing a result of Feferman and Lévy from 1963).
- Normed spaces, Banach spaces, bounded linear operators, and dual spaces: the appendix to volume 2 of Fremlin, 2A4B, 2A4D, 2A4F (Theorem 0.6.8 is its part (c)), 2A4G, 2A4H; inner products and Hilbert spaces: the appendix to volume 3, 3A5M; the completeness of the $\ell^p$ spaces in ZF: 561Xa of volume 5.
- Computable functions and the arithmetical hierarchy: W. Dean and A. Naibo, "Recursive Functions" (*Stanford Encyclopedia of Philosophy*, revised 2024), Section 1.6 (the Church–Turing thesis), Definition 2.5 (which defines the partial recursive functions; those defined everywhere are called recursive functions, that is, the computable functions of this section), Definition 3.1, Corollary 3.1 (the halting set is undecidable), Definition 3.14, 3.15, Proposition 3.8, and Theorem 3.10.
