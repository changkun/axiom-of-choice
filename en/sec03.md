# Section 0.3: Relations, Functions, and Orders

A cinema ticket reads "row 5, seat 8". Swap the two numbers, and "row 8, seat 5" is a different seat. The numbers are the same two, but their order has changed, and so has the seat. A set does not record order; as Example 0.2.2 noted, $\{5,8\}=\{8,5\}$. To represent a seat, one needs a kind of "pair" that remembers which member comes first. With it, other things can be written as sets too. A record of tickets sold consists of pairs, each made of a ticket and its seat. Pairs can also record which of two seats is further forward: each is made of the seat in front and the seat behind.

This section uses the axioms of Section 0.2 to build such a pair, in which one member comes first, and uses it to define relations and functions. It then defines two special kinds of relation: equivalence relations, which divide the elements into classes, and orders, which arrange elements one before another. All these objects are sets. All the statements of the later chapters are formulated with these concepts. The examples use the natural numbers, the integers, the rational numbers, and the real numbers, together with their ordering by size and divisibility. The construction of these numbers as sets is in Section 0.4; here only their familiar properties are used.

## Ordered pairs and Cartesian products

To make a set remember that $a$ comes first and $b$ second, one can let $a$ appear twice: once alone, and once together with $b$.

::: {.definition label="Definition 0.3.1" title="Ordered pair"}
The **ordered pair** of sets $a$ and $b$ is the set
$$
(a,b)=\{\{a\},\{a,b\}\}.
$$
Here $a$ is called its first **component**, and $b$ its second component.
:::

By the axiom of pairing, $\{a\}$, $\{a,b\}$, and the unordered pair formed from these two sets are all sets, so $(a,b)$ is a set. This definition was given by Kuratowski in 1921. The following theorem shows that it remembers the order.

::: {.theorem label="Theorem 0.3.1" title="Condition for equality of ordered pairs [ZF]"}
For sets $a$, $b$, $c$, $d$, $(a,b)=(c,d)$ if and only if $a=c$ and $b=d$.
:::

::: {.proof}
If $a=c$ and $b=d$, the two sides are the same set. Conversely, suppose that $(a,b)=(c,d)$.

It is first shown that $a=c$. The set $\{a\}$ is an element of $(a,b)$, that is, of $(c,d)=\{\{c\},\{c,d\}\}$, so $\{a\}=\{c\}$ or $\{a\}=\{c,d\}$. In both cases $c\in\{a\}$, so $c=a$.

Next it is shown that $b=d$. If $a=b$, then $(c,d)=(a,b)=\{\{a\}\}$, so $\{c,d\}=\{a\}$ and $d=a=b$. If $a\neq b$, then $\{a,b\}$ is an element of $(c,d)$, and $\{a,b\}\neq\{c\}$, since otherwise $a$ and $b$ would both equal $c$. So $\{a,b\}=\{c,d\}$, and $b$ equals $c$ or $d$. Since $c=a\neq b$, $b=d$.
:::

For more than two components, ordered pairs are used repeatedly: $(a_1,a_2,a_3)=((a_1,a_2),a_3)$. In general, for $n\ge 3$, $(a_1,\dots,a_n)=((a_1,\dots,a_{n-1}),a_n)$. A set obtained in this way is called a **tuple**, and $a_1,\dots,a_n$ are its components. A tuple with $n$ components is called an $n$-tuple. An ordered pair is a $2$-tuple, and a tuple with only one component is that component itself. By repeated use of Theorem 0.3.1, two $n$-tuples are equal if and only if their corresponding components are all equal.

Let $A$ and $B$ be sets. The class consisting of all ordered pairs $(a,b)$ with $a\in A$ and $b\in B$ is called the **Cartesian product** of $A$ and $B$, written $A\times B$. The following theorem shows that it is a set.

::: {.theorem label="Theorem 0.3.2" title="Existence of Cartesian products [ZF]"}
Let $A$ and $B$ be sets. There is exactly one set whose elements are precisely the ordered pairs $(a,b)$ with $a\in A$ and $b\in B$.
:::

::: {.proof}
By Theorem 0.2.1, there is at most one such set. Let $a\in A$ and $b\in B$. Both $a$ and $b$ belong to $A\cup B$, so $\{a\}$ and $\{a,b\}$ are both subsets of $A\cup B$, that is, elements of $\mathcal{P}(A\cup B)$. Hence $(a,b)$ is a subset of $\mathcal{P}(A\cup B)$, that is, an element of $\mathcal{P}(\mathcal{P}(A\cup B))$. By Theorem 0.2.2 and the power set axiom, $\mathcal{P}(\mathcal{P}(A\cup B))$ is a set. Applying the separation schema to it, with the formula $\exists a\in A\,\exists b\in B\,(z=(a,b))$ and with $A$ and $B$ as parameters, gives a set whose elements are exactly these ordered pairs. As explained in Section 0.2, the notation for ordered pairs in the formula can be translated back into a form that contains only $\in$.
:::

When $A$ or $B$ is the empty set, no ordered pair satisfies the condition, and $A\times B=\varnothing$. The Cartesian product of several sets is obtained step by step: for $n\ge 3$, $A_1\times\cdots\times A_n=(A_1\times\cdots\times A_{n-1})\times A_n$. Its elements are exactly the $n$-tuples whose $k$-th component belongs to $A_k$ ($k=1,\dots,n$). The Cartesian product of $n$ copies of $M$ is written $M^n$, that is, $M^1=M$ and $M^n=M^{n-1}\times M$. Its elements are exactly the $n$-tuples all of whose components belong to $M$. The $M^n$ that Section 0.1 uses to interpret the symbols of a structure is this one.

::: {.example label="Example 0.3.1" title="Ordered pairs and Cartesian products"}
$(1,2)=\{\{1\},\{1,2\}\}$ and $(2,1)=\{\{2\},\{1,2\}\}$. The first set has the element $\{1\}$ and the second does not, so $(1,2)\neq(2,1)$. The pair $(2,2)=\{\{2\},\{2\}\}=\{\{2\}\}$ has only one element. Let $A=\{1,2\}$ and $B=\{2,3\}$. Then
$$
A\times B=\{(1,2),(1,3),(2,2),(2,3)\},\qquad B\times A=\{(2,1),(2,2),(3,1),(3,2)\}.
$$
The two have only one common element, $(2,2)$, so the Cartesian product depends on the order of the two sets.
:::

## Relations and functions

A set every element of which is an ordered pair is called a **relation**. One also writes $x\,R\,y$ for $(x,y)\in R$. If $R\subseteq A\times B$, then $R$ is called a relation from $A$ to $B$. If $R\subseteq A\times A$, then $R$ is called a relation on $A$. In general, a subset of $M^n$ is called an $n$-ary relation on $M$, and the structures of Section 0.1 interpret $n$-ary relation symbols as such sets.

The class $\operatorname{dom}R=\{x:\exists y\,((x,y)\in R)\}$ is called the **domain** of $R$, and the class $\operatorname{ran}R=\{y:\exists x\,((x,y)\in R)\}$ is called the **range** of $R$. Both are sets. If $(x,y)\in R$, then $\{x,y\}$ is an element of $(x,y)$, so $x$ and $y$ both belong to $\bigcup\bigcup R$. Applying the separation schema to $\bigcup\bigcup R$ gives the result.

::: {.example label="Example 0.3.2" title="The less-than relation on a three-element set"}
The structure $(\{1,2,3\},<)$ for the language of orders in Section 0.1 interprets $<$ as the set $R=\{(1,2),(1,3),(2,3)\}$. The set $\{1,2,3\}^2$ has $9$ elements, and $R$ is the subset consisting of $3$ of them, so $R$ is a relation on $\{1,2,3\}$. Here $1\,R\,2$ holds and $2\,R\,1$ does not; $\operatorname{dom}R=\{1,2\}$ and $\operatorname{ran}R=\{2,3\}$.
:::

A relation $f$ is called a **function** if for every $x\in\operatorname{dom}f$ there is exactly one $y$ such that $(x,y)\in f$. This $y$ is written $f(x)$ and is called the value of $f$ at $x$. Functions are also called maps. The notation $f\colon X\to Y$ means that $f$ is a function, $\operatorname{dom}f=X$, and $\operatorname{ran}f\subseteq Y$. Then $f$ is called a function from $X$ to $Y$. The set of ordered pairs of a function is also called the **graph** of the function; under the definition here, a function is its graph. By the axiom of extensionality, two functions are equal if and only if they have the same domain and the same value at every point.

The replacement schema of Section 0.2 uses a formula $\psi$ to make each element $x$ of $X$ correspond to exactly one $F(x)$; the $F$ there is not a set. Take the formula "there is $y$ such that $\psi(x,y)$ and $p=(x,y)$" in the replacement schema. Each element $x$ of $X$ then corresponds to exactly one $p$, namely $(x,F(x))$, so $\{(x,F(x)):x\in X\}$ is a set. It is a function with domain $X$, written $x\mapsto F(x)$. So when a correspondence given by a formula is restricted to a set, the resulting function is itself a set. For example, the formula of Example 0.2.7 says "the only element of $y$ is $x$". On $X=\{a,b,c\}$ it gives the function $\{(a,\{a\}),(b,\{b\}),(c,\{c\})\}$. The range of this function is the set $\{\{a\},\{b\},\{c\}\}$ obtained in Example 0.2.7.

The set of all functions from $X$ to $Y$ is written $Y^X$. Its elements are all subsets of $X\times Y$, so it can be separated out of $\mathcal{P}(X\times Y)$ by the separation schema. The empty set has no elements, so the condition "every element is an ordered pair" holds for it vacuously, and the empty set is a relation. It is also the only function whose domain is the empty set; hence $Y^{\varnothing}=\{\varnothing\}$.

A superscript therefore has two uses. When the superscript is a set $X$, $Y^X$ is the set of all functions from $X$ to $Y$. When the superscript is a positive integer $n$, $M^n$ is the set of $n$-tuples all of whose components belong to $M$. In Section 0.4 the natural numbers also become sets. Even then $M^n$ is read in the second way, not as the set of functions from $n$ to $M$.

Let $f\colon X\to Y$, $A\subseteq X$, and $B\subseteq Y$. The set $f[A]=\{f(x):x\in A\}$ is called the **image** of $A$, and $f^{-1}[B]=\{x\in X:f(x)\in B\}$ is called the **preimage** of $B$. By the separation schema, the image can be separated out of $Y$ and the preimage out of $X$. The square brackets distinguish them from the value $f(x)$.

If $x\neq x'$ implies $f(x)\neq f(x')$, then $f$ is called an **injection**. If $\operatorname{ran}f=Y$, that is, every $y\in Y$ equals some $f(x)$, then $f$ is called a **surjection**. A function that is both an injection and a surjection is called a **bijection**. The set $f$ does not record $Y$, so when $f$ is said to be a surjection or a bijection, $Y$ is given by the context.

Now let $g\colon Y\to Z$. The set $g\circ f=\{(x,g(f(x))):x\in X\}$ is called the **composition** of $g$ and $f$; it is a function from $X$ to $Z$. Composition is associative: for $h\colon Z\to W$, $h\circ(g\circ f)$ and $(h\circ g)\circ f$ both send $x$ to $h(g(f(x)))$, and so they are equal. The set $\mathrm{id}_X=\{(x,x):x\in X\}$ is called the **identity function** on $X$. The set $f\restriction A=\{(x,y)\in f:x\in A\}$ is called the **restriction** of $f$ to $A$; it is the function with domain $A$ that takes the same values as $f$ on $A$.

If $f$ is a bijection, then $f^{-1}=\{(y,x):(x,y)\in f\}$ is a function from $Y$ to $X$. By surjectivity, every $y\in Y$ equals some $f(x)$, and by injectivity, there is only one such $x$. The function $f^{-1}$ is called the **inverse function** of $f$; it satisfies $f^{-1}\circ f=\mathrm{id}_X$ and $f\circ f^{-1}=\mathrm{id}_Y$. The composition, the identity function, the restriction, and the inverse function can each be separated out of the corresponding Cartesian product by the separation schema.

::: {.example label="Example 0.3.3" title="Functions on a three-element set"}
Let $a\neq b$, $X=\{1,2,3\}$, $Y=\{a,b\}$, and $f=\{(1,a),(2,a),(3,b)\}$. Then $f$ is a function from $X$ to $Y$, with $\operatorname{dom}f=X$ and $\operatorname{ran}f=Y$, so it is a surjection; since $f(1)=f(2)$, it is not an injection. Now take a set $c$ different from $a$ and $b$. The same $f$ is also a function from $X$ to $\{a,b,c\}$, and as such a function it is not a surjection. The $R$ of Example 0.3.2 is not a function, because $1$ corresponds to two elements, $2$ and $3$. Here $f[\{1,2\}]=\{a\}$, $f^{-1}[\{a\}]=\{1,2\}$, and $f^{-1}[\{b\}]=\{3\}$. The restriction $f\restriction\{1,3\}=\{(1,a),(3,b)\}$ is a bijection from $\{1,3\}$ to $Y$, and its inverse function is $\{(a,1),(b,3)\}$.

Take $g\colon Y\to X$ with $g(a)=1$ and $g(b)=3$. Then $f\circ g=\{(a,a),(b,b)\}=\mathrm{id}_Y$, whereas $g\circ f=\{(1,1),(2,1),(3,3)\}\neq\mathrm{id}_X$. The set $Y^X$ has $2\times 2\times 2=8$ elements: each of $1$, $2$, $3$ corresponds to $a$ or $b$.
:::

The $g$ in the example takes one element from each preimage $f^{-1}[\{y\}]$, so $f\circ g=\mathrm{id}_Y$. The statement that every surjection has such a $g$ is equivalent to the axiom of choice stated in Chapter 1 (Theorem 6.3 of Chapter 6).

## Equivalence relations and quotient sets

Let $R$ be a relation on $A$. If $x\,R\,x$ for every $x\in A$, then $R$ is called **reflexive**. If $x\,R\,y$ implies $y\,R\,x$, then $R$ is called **symmetric**. If $x\,R\,y$ and $y\,R\,x$ imply $x=y$, then $R$ is called **antisymmetric**. If $x\,R\,y$ and $y\,R\,z$ imply $x\,R\,z$, then $R$ is called **transitive**. A relation that is reflexive, symmetric, and transitive is called an **equivalence relation**, and is often written $\sim$.

Let $\sim$ be an equivalence relation on $A$. For $x\in A$, the set $[x]=\{y\in A:x\sim y\}$ is called the **equivalence class** of $x$; it is obtained by the separation schema. The set of all equivalence classes, $A/{\sim}=\{[x]:x\in A\}$, is called the **quotient set** of $A$ by $\sim$. It is obtained by the replacement schema, and it can also be separated out of $\mathcal{P}(A)$ by the separation schema. An element of an equivalence class is called a **representative** of that equivalence class.

Let $\mathcal{A}$ be a set whose elements are all nonempty subsets of $A$. If no two different elements of it have an element in common, and $\bigcup\mathcal{A}=A$, then $\mathcal{A}$ is called a **partition** of $A$.

::: {.example label="Example 0.3.4" title="Congruence modulo 3"}
On the set of integers $\mathbb{Z}$, define $x\sim y$ to hold if and only if $x-y$ is divisible by $3$. The number $x-x=0$ is divisible by $3$. If $x-y$ is divisible by $3$, so is $y-x$. If $x-y$ and $y-z$ are both divisible by $3$, so is their sum $x-z$. Hence $\sim$ is an equivalence relation. There are three equivalence classes:
$$
[0]=\{\dots,-3,0,3,\dots\},\quad [1]=\{\dots,-2,1,4,\dots\},\quad [2]=\{\dots,-1,2,5,\dots\}.
$$
Further, $[3]=[0]$ and $[4]=[1]$, and the quotient set $\mathbb{Z}/{\sim}=\{[0],[1],[2]\}$ is a partition of $\mathbb{Z}$. The numbers $0$, $3$, $-3$ are all representatives of $[0]$. Taking the least nonnegative number from each equivalence class gives $\{0,1,2\}$, which has exactly one element in common with each equivalence class.

The relation "$x$ and $y$ differ by at most $1$" on $\mathbb{Z}$ is reflexive and symmetric but not transitive. For example, $0$ and $1$ differ by at most $1$, and so do $1$ and $2$, yet $0$ and $2$ differ by $2$. The two extreme equivalence relations on $A$ are the equality relation $\{(x,x):x\in A\}$ and $A\times A$. Every equivalence class of the equality relation has only one element. When $A$ is nonempty, the relation $A\times A$ has only one equivalence class, $A$. The equality relation is both symmetric and antisymmetric.
:::

The next theorem says that equivalence relations and partitions are two ways of describing the same thing. The equivalence classes divide $A$ into pieces that do not overlap, and conversely, every such division comes from an equivalence relation.

::: {.theorem label="Theorem 0.3.3" title="Equivalence classes and partitions [ZF]"}
Let $\sim$ be an equivalence relation on a set $A$, and let $x,y\in A$.

1. $x\in[x]$.
2. $[x]=[y]$ if and only if $x\sim y$.
3. Any two equivalence classes are either equal or have no element in common. Hence $A/{\sim}$ is a partition of $A$.
4. Conversely, let $\mathcal{A}$ be a partition of $A$, and let $E$ be the relation on $A$ such that $x\,E\,y$ if and only if some element of $\mathcal{A}$ contains both $x$ and $y$. Then $E$ is an equivalence relation, and $A/E=\mathcal{A}$.
:::

::: {.proof}
(1) By reflexivity, $x\sim x$, so $x\in[x]$.

(2) Suppose that $[x]=[y]$. By (1), $y\in[y]=[x]$, that is, $x\sim y$. Conversely, suppose that $x\sim y$. If $z\in[y]$, then $y\sim z$, and by transitivity $x\sim z$, that is, $z\in[x]$; so $[y]\subseteq[x]$. By symmetry $y\sim x$, and in the same way $[x]\subseteq[y]$. Hence $[x]=[y]$.

(3) Suppose that $z$ belongs to both $[x]$ and $[y]$. Then $x\sim z$ and $y\sim z$. By symmetry $z\sim y$, by transitivity $x\sim y$, and then by (2), $[x]=[y]$. By (1), every equivalence class is nonempty, and every element $x$ of $A$ belongs to the equivalence class $[x]$. The equivalence classes are all subsets of $A$, so their union is $A$.

(4) The relation $E$ can be separated out of $A\times A$ by the separation schema. Every element of $A$ belongs to some element of $\mathcal{A}$, so $E$ is reflexive. The definition of $E$ is symmetric in $x$ and $y$. Suppose that $x\,E\,y$ and $y\,E\,z$, that is, there are $C,D\in\mathcal{A}$ with $x,y\in C$ and $y,z\in D$. Then $y$ is a common element of $C$ and $D$, while two different elements of a partition have no element in common, so $C=D$ and $x\,E\,z$. Let $x\in A$, and let $C$ be the element of $\mathcal{A}$ that contains $x$. If $y\in C$, then $y$ belongs to $A$, because $C\subseteq A$, and $x\,E\,y$; so $C\subseteq[x]$. If $y\in[x]$, there is $D\in\mathcal{A}$ containing $x$ and $y$; $D$ and $C$ have the common element $x$, so $D=C$ and $y\in C$. Hence $[x]=C$, and every equivalence class belongs to $\mathcal{A}$. Conversely, every element $C$ of $\mathcal{A}$ is nonempty; take $x\in C$, and then $C=[x]$. Hence $A/E=\mathcal{A}$.
:::

Taking exactly one representative from each equivalence class gives a subset $T$ of $A$ that has exactly one element in common with each equivalence class. By Definition 1.3 of Chapter 1, $T$ is a transversal of the quotient set $A/{\sim}$. The set $\{0,1,2\}$ in Example 0.3.4 is given by a rule: take the least nonnegative number from each equivalence class.

Many uses of the axiom of choice amount to taking one representative from each equivalence class. By Theorem 0.3.3, the elements of a quotient set are nonempty and no two of them have an element in common. Theorem 1.4 of Chapter 1 says that every set consisting of nonempty sets, no two of which have an element in common, has a transversal. This statement is equivalent to the axiom of choice.

For example, on the set of real numbers, call two real numbers equivalent when their difference is a rational number. The number $x-x=0$ is rational; if $x-y$ is a rational number, so is $y-x$; the sum of two rational numbers is a rational number. So this is an equivalence relation. Example 6.5 of Chapter 6 sends each real number to the equivalence class containing it and so obtains a surjection. Getting a $g$ like the one in Example 0.3.3 requires taking one real number from each equivalence class. Whether this can be done without the axiom of choice is discussed in Chapter 19.

## Indexed families of sets, index sets, and products

In ZF the values of a function are all sets. When a function is regarded as a collection of sets, the following terminology is used. Let $I$ be a set. A function $i\mapsto A_i$ with domain $I$ is called an **indexed family of sets** with **index set** $I$, and is written $(A_i)_{i\in I}$. The union of its range $\{A_i:i\in I\}$ is written $\bigcup_{i\in I}A_i$; its elements are exactly the sets that belong to some $A_i$. Different $i$ can correspond to the same set, so an indexed family of sets records, besides these sets, the index of each of them. For example, when $I=\{1,2\}$ and $A_1=A_2=\{a\}$, the indexed family of sets $\{(1,\{a\}),(2,\{a\})\}$ has two terms, while its range $\{\{a\}\}$ has only one element.

The **product** of an indexed family of sets $(A_i)_{i\in I}$ is
$$
\prod_{i\in I}A_i=\Bigl\{f\in\Bigl(\bigcup_{i\in I}A_i\Bigr)^I:f(i)\in A_i\text{ for every }i\in I\Bigr\},
$$
and each of its elements takes one element from each $A_i$. The product is separated out of $\bigl(\bigcup_{i\in I}A_i\bigr)^I$ by the separation schema, so it is always a set. When every $A_i$ equals one and the same set $B$, the product is $B^I$. Chapter 1 calls the elements of the product choice functions. The statement that the product is nonempty when every $A_i$ is nonempty is equivalent to the axiom of choice (Theorem 1.3 of Chapter 1). When the indexed family of sets has only finitely many terms, the statement holds in ZF (Theorem 1.1 of Chapter 1). Finite sets are defined in Section 0.5.

::: {.example label="Example 0.3.5" title="A family of three sets"}
Take, as in Example 1.1 of Chapter 1, $I=\{1,2,3\}$, $A_1=\{a,b\}$, $A_2=\{c\}$, $A_3=\{d,e\}$, where $a$, $b$, $c$, $d$, $e$ are pairwise distinct. Then $\bigcup_{i\in I}A_i=\{a,b,c,d,e\}$. The product has four elements, one of which is $\{(1,a),(2,c),(3,e)\}$. Corresponding to it is the element $(a,c,e)=((a,c),e)$ of the Cartesian product $A_1\times A_2\times A_3$, and the two are not the same set. By Theorem 0.3.1, the ordered pairs $(1,a)$, $(2,c)$, $(3,e)$, whose first components differ, are pairwise distinct, so the function has three elements. The triple $(a,c,e)$ equals $\{\{(a,c)\},\{(a,c),e\}\}$ and has at most two elements. A triple is determined by its three components (Theorem 0.3.1), and a function in the product is determined by its values at $1$, $2$, $3$. So sending $(x_1,x_2,x_3)$ to $\{(1,x_1),(2,x_2),(3,x_3)\}$ is a bijection from $A_1\times A_2\times A_3$ to the product. The two are usually identified by means of this bijection; Example 1.5 of Chapter 1 treats triples as elements of the product in this way.
:::

The objects defined so far are all obtained from the axioms of Section 0.2. The following table lists, for each object, which set it is or out of which set it is separated, and the axioms used.

| Object | As a set | Axioms used |
| --- | --- | --- |
| $(a,b)$ | $\{\{a\},\{a,b\}\}$ | axiom of pairing |
| $A\times B$ | subset of $\mathcal{P}(\mathcal{P}(A\cup B))$ | axiom of pairing, axiom of union, power set axiom, separation schema |
| $\operatorname{dom}R$, $\operatorname{ran}R$ | subset of $\bigcup\bigcup R$ | axiom of union, separation schema |
| $\{(x,F(x)):x\in X\}$ | function given by a formula | replacement schema |
| $Y^X$ | subset of $\mathcal{P}(X\times Y)$ | power set axiom, separation schema |
| $f[A]$, $f^{-1}[B]$ | subset of $Y$, subset of $X$ | separation schema |
| $g\circ f$, $\mathrm{id}_X$, $f\restriction A$, $f^{-1}$ | subset of a Cartesian product | separation schema |
| $[x]$, $A/{\sim}$ | subset of $A$, subset of $\mathcal{P}(A)$ | power set axiom, separation schema |
| $\prod_{i\in I}A_i$ | subset of $\bigl(\bigcup_{i\in I}A_i\bigr)^I$ | axiom of union, power set axiom, separation schema |

None of these objects requires the axiom of choice to exist. The axiom of choice concerns two other assertions, both met above. One is that the product is nonempty when every $A_i$ is nonempty (Theorem 1.3 of Chapter 1). The other is that a set consisting of nonempty sets, no two of which have an element in common, has a transversal (Theorem 1.4 of Chapter 1). Both are equivalent to the axiom of choice.

## Partial orders, linear orders, and well-orders

Divisibility and the size of numbers both arrange some numbers one above another, each in its own way. Take divisibility first, and draw $1$, $2$, $3$, $6$ as points. If $x$ divides $y$ and there is no third number $z$ with $x$ dividing $z$ and $z$ dividing $y$, draw $x$ below $y$ and join the two points by a line segment. In what follows, one point is said to be above another if it can be reached from the other by moving upward along line segments all the way. The number $1$ divides the other three numbers, and they are all above $1$. The numbers $2$ and $3$ both divide $6$ but neither divides the other, and neither is above the other.

Now take size. Arrange the integers in a column by size from bottom to top and join each two adjacent numbers by a line segment. Of any two different integers, one is always above the other, and the column goes on downward without end. Here the natural numbers include $0$, and the set of all natural numbers is written $\mathbb{N}$. The natural numbers are also arranged in a column in this way, and the lowest point is $0$. Figure 0.3.1 draws these three arrangements.

![Figure 0.3.1 Three arrangements. On the left are 1, 2, 3, 6; where two numbers are joined by a line segment, the lower number divides the upper one. The number 1 is at the bottom, 6 at the top, and 2 and 3 in the middle, with no line segment between them, and neither is above the other. In the middle are the integers, arranged in a column from bottom to top in increasing order. The ellipses at the top and bottom ends show that the column goes on without end both upward and downward, so there is no lowest point. On the right are the natural numbers, also arranged in a column from bottom to top in increasing order. Only the top end has an ellipsis, and the lowest point is 0.](../figures/en/svg/sec03-orders.svg)

Let $\le$ be a relation on a set $P$. If $\le$ is reflexive, antisymmetric, and transitive, it is called a **partial order** on $P$, and the ordered pair $(P,\le)$ is called a **partially ordered set**. A partial order is often written $\le$, even when it is not the order of numbers by size; applied to numbers, $\le$ means the usual less-than-or-equal relation. When no confusion arises, one also says that $P$ is a partially ordered set. The three arrangements of Figure 0.3.1 are all partial orders, where $x\le y$ means that $x=y$ or $y$ is above $x$.

If $x\le y$ or $y\le x$, then $x$ and $y$ are called **comparable**. A partial order in which any two elements are comparable is called a **linear order**. On the left of the figure, $2$ and $3$ are not comparable, so the left arrangement is not a linear order. The two columns in the middle and on the right are linear orders.

If $a\in P$ and $a\le x$ for every $x\in P$, then $a$ is called a **least element** of $P$. If $x\le a$ for every $x\in P$, then $a$ is called a **greatest element**. On the left of the figure, $1$ is the least element and $6$ the greatest element. The column in the middle has no lowest point, and so it has no least element.

A least element of a subset $S\subseteq P$ is an element $a$ of $S$ with $a\le x$ for every $x\in S$. If a linear order $\le$ is such that every nonempty subset of $P$ has a least element, it is called a **well-order**, and $(P,\le)$ is called a **well-ordered set**. In the figure, the natural numbers on the right form a well-ordered set, and the integers in the middle do not.

::: {.example label="Example 0.3.6" title="Three partially ordered sets"}
On $P=\{1,2,3,6\}$, let $x\le y$ mean that $x$ divides $y$. Every number divides itself; two positive integers that divide each other are equal; if $x$ divides $y$ and $y$ divides $z$, then $x$ divides $z$. So this is a partial order. Here $1$ is the least element, $6$ is the greatest element, and $2$ and $3$ are not comparable, so this partial order is not a linear order. With the usual order by size, $(\mathbb{Z},\le)$ is a linear order. But $\mathbb{Z}$ itself has no least element, and neither does the subset of negative integers, so it is not a well-ordered set. The pair $(\mathbb{N},\le)$ is a well-ordered set, which is proved in Section 0.4. For example, the least element of the subset of even numbers is $0$. Inclusion also gives a partial order: the relation $\subseteq$ on $\mathcal{P}(\{1,2\})$ is a partial order, $\varnothing$ is the least element, and $\{1\}$ and $\{2\}$ are not comparable.
:::

A partial order can also be recorded by its strict part alone. A relation $<$ on a set $P$ is called a **strict partial order** if it is **irreflexive**, that is, there is no $x\in P$ with $x<x$, and transitive. Then $x<y$ and $y<x$ never hold together, since otherwise transitivity would give $x<x$. From a partial order $\le$, letting $x<y$ mean that $x\le y$ and $x\neq y$ gives a strict partial order. Irreflexivity is clear; transitivity needs antisymmetry. Suppose that $x<y$ and $y<z$. Then $x\le z$, and if $x=z$, then $x\le y$ and $y\le x$, so $x=y$, a contradiction. Conversely, from a strict partial order $<$, letting $x\le y$ mean that $x<y$ or $x=y$ gives a partial order. These two steps are inverse to each other, so a partial order and its corresponding strict partial order can stand in for each other. For example, on the $P$ of Example 0.3.6, $x<y$ means that $x$ divides $y$ and $x\neq y$.

If a strict partial order $<$ on $P$ is such that any elements $x$, $y$ of $P$ satisfy one of $x<y$, $x=y$, $y<x$, it is called a **strict linear order**. The partial order corresponding to it is a linear order. The three axioms O1 to O3 of Example 0.1.4 say exactly that $<$ is a strict linear order, and the $R$ of Example 0.3.2 is a strict linear order on $\{1,2,3\}$. The usual less-than relation on the integers is also a strict linear order. On $\mathcal{P}(\{1,2\})$, "is included in and not equal to" is a strict partial order but not a strict linear order. A strict linear order that corresponds to a well-order is also called a well-order.

## Maximal elements, chains, and upper bounds

Return to $1$, $2$, $3$, $6$ on the left of Figure 0.3.1: $6$ is above every other point. Remove $6$, leaving $1$, $2$, $3$. Neither $2$ nor $3$ has another point above it, but neither of them is above the other, so no point is above every other point. In the column of natural numbers, every number has yet another number above it. Put one more point $m$ beside this column, joined to no point: $m$ has no other point above it, yet it is not above $0$. Figure 0.3.2 draws these three situations.

![Figure 0.3.2 In the three arrangements, the points with no other point above them are drawn in double-line boxes. On the left are 1, 2, 3, 6, as on the left of Figure 0.3.1. The number 6 is above every other point, and it is the only point with a double-line box. In the middle are 1, 2, 3, with 1 at the bottom and 2 and 3 above it. Neither 2 nor 3 has another point above it, and both have double-line boxes. There is no line segment between them, so no point is above every other point. On the right are the natural numbers, arranged in a column from bottom to top and extending only upward. Every number has yet another number above it, so none of them has a double-line box. Beside them is one more point m, joined to no point. No other point is above it, so it has a double-line box. It is drawn higher than 0, yet it is not above 0, nor above any natural number.](../figures/en/svg/sec03-maximal.svg)

Let $(P,\le)$ be a partially ordered set. An element $m\in P$ is called a **maximal element** if $m\le x$ implies $x=m$, that is, if no element of $P$ is larger than it. Likewise, if $x\le m$ implies $x=m$, then $m$ is called a **minimal element**. A greatest element $a$ requires $x\le a$ for every $x$, whereas a maximal element only requires that no element be larger than it. The points in double-line boxes in Figure 0.3.2 are the maximal elements. On the left, $6$ is the greatest element and also the only maximal element. In the middle $2$ and $3$, and on the right $m$, are all maximal elements, but none of them is a greatest element.

::: {.example label="Example 0.3.7" title="Maximal elements and greatest elements"}
In $\{1,2,3,6\}$, every number divides $6$, so $6$ is the greatest element. Each of the other three numbers divides $6$ without being equal to $6$, and none of them is a maximal element. In $\{1,2,3\}$, no number is divisible by both $2$ and $3$, so there is no greatest element, while $2$ and $3$ are both maximal elements. Now take a set $m$ that does not belong to $\mathbb{N}$, for example $m=\mathbb{N}$, by Theorem 0.2.3. On $\mathbb{N}\cup\{m\}$, stipulate that two natural numbers are compared by their usual size, that $m\le m$, and that $m$ is comparable with no natural number. This is a partial order. Every natural number $n$ is less than $n+1$, so it is not a maximal element. The only maximal element is $m$, but $0\le m$ does not hold, so $m$ is not a greatest element.
:::

The next theorem compares the two concepts: a greatest element is always a maximal element, and in a linear order a maximal element is also always a greatest element.

::: {.theorem label="Theorem 0.3.4" title="Greatest and maximal elements [ZF]"}
Let $(P,\le)$ be a partially ordered set.

1. $P$ has at most one greatest element.
2. If $a$ is a greatest element, then $a$ is a maximal element, and it is the only maximal element.
3. If $\le$ is a linear order, then every maximal element is a greatest element.

With $\le$ reversed, these three items hold in the same way for least elements and minimal elements.
:::

::: {.proof}
(1) Let $a$ and $b$ both be greatest elements. Then $a\le b$ and $b\le a$, and by antisymmetry $a=b$.

(2) Let $a$ be a greatest element. If $a\le x$, then, since also $x\le a$, antisymmetry gives $x=a$; so $a$ is a maximal element. If $m$ is also a maximal element, then $m\le a$, and by the maximality of $m$, $a=m$.

(3) Let $m$ be a maximal element and $x\in P$. Then $x$ and $m$ are comparable: either $x\le m$ or $m\le x$. If $m\le x$, maximality gives $x=m$, and then reflexivity gives $x\le m$. In both cases $x\le m$, so $m$ is a greatest element.

Replacing each ordered pair $(x,y)$ of $\le$ by $(y,x)$ gives a relation on $P$, which can be separated out of $P\times P$ by the separation schema. Reflexivity, antisymmetry, and transitivity still hold after the swap, so it is still a partial order, and it is a linear order if $\le$ is one. Its greatest elements and maximal elements are exactly the least elements and minimal elements of $\le$. Applying (1) to (3) to it gives the last sentence.
:::

The partially ordered set $\mathbb{N}\cup\{m\}$ of Example 0.3.7 shows that the converse of item 2 fails: a unique maximal element need not be a greatest element. Item 3 says that in a linear order there is no difference between the two.

Let $(P,\le)$ be a partially ordered set. A subset $C\subseteq P$ is called a **chain** if any two of its elements are comparable; the empty set is a chain. To restrict a partial order to a subset is to intersect it with the Cartesian product of the subset with itself. The result is still a partial order, because reflexivity, antisymmetry, and transitivity involve only elements of the subset. So $\le$ restricted to a chain is a linear order.

Upper bounds are defined for arbitrary subsets, not only for chains. Let $S\subseteq P$. An element $u\in P$ is called an **upper bound** of $S$ if $s\le u$ for every $s\in S$. An upper bound need not belong to $S$.

::: {.example label="Example 0.3.8" title="Chains and upper bounds"}
In $\{1,2,3,6\}$ the subset $\{1,2,6\}$ is a chain, $\{2,3\}$ is not a chain, and $6$ is an upper bound of both subsets. In $\{1,2,3\}$ the subset $\{2,3\}$ has no upper bound; the only upper bound of the chain $\{1,2\}$ is $2$, and that of the chain $\{1,3\}$ is $3$. In $\mathbb{N}\cup\{m\}$ the subset $\mathbb{N}$ is a chain, and it has no upper bound. No natural number is greater than or equal to all natural numbers, and $m$ is not comparable with the natural numbers. Every element is an upper bound of the empty chain.
:::

Zorn's lemma of Chapter 6 (Theorem 6.2) says: if every chain of a partially ordered set has an upper bound in it, then the partially ordered set has a maximal element. The lemma is equivalent to the axiom of choice. It gives a maximal element, in general not a greatest element. In the set $\{1,2,3\}$ of Example 0.3.8 every chain has an upper bound; the set has two maximal elements and no greatest element.

## Lean formalization

The four theorems of this section are all written as declarations in Lean 4, and all of them have proofs. The formulation is the same as in Section 0.2. Each declaration says that Foundation's theory `𝗭𝗙` proves a sentence of the language of set theory, and this sentence is the statement in the text. The section "Lean formalization" of Section 0.2 explains how to read the notation and how Foundation's `𝗭𝗙` differs from Definition 0.2.1. Each item of Theorem 0.3.3 and of Theorem 0.3.4 has its own declaration, and each of the two sentences of item 3 of Theorem 0.3.3 has one. The last sentence of Theorem 0.3.4 restates the first three items for least elements and minimal elements. Each of these restated items also has a declaration, listed in the table below in the same row as the corresponding item.

Ordered pairs are expressed by Foundation's defining formula for the Kuratowski ordered pair. The formula `!kpair.dfn p a b` says that $p$ is $(a,b)$, that is, the elements of $p$ are exactly $\{a\}$ and $\{a,b\}$. Theorem 0.3.1 is written as follows:

```lean
theorem pair_eq_iff :
    𝗭𝗙 ⊢ (“∀ a b c d, ∃ p q, !kpair.dfn p a b ∧ !kpair.dfn q c d ∧ (p = q ↔ a = c ∧ b = d)” :
      SetTheorySentence)
```

A relation is a set $R$, and $x\,R\,y$ is written $(x,y)\in R$, which in a formula reads "there is a set $p$ that is the ordered pair $(x,y)$, and $p\in R$". Equivalence relations, equivalence classes, quotient sets, partitions, partial orders, linear orders, greatest elements, least elements, maximal elements, and minimal elements are each written as a formula, clause by clause following the definitions of this section. In Lean each formula is also written as a property of sets in a model. The two correspond clause by clause, and Lean proves that they are equivalent in every model of `𝗭𝗙`. Whether a formula is the definition of this section has to be judged by reading it against the text.

Below are the formula for maximal elements and item 3 of Theorem 0.3.4. `SetTheorySemisentence 3` is a formula with three empty places. The formula `!IsMaximalElem.dfn m P R` puts `m`, `P`, `R` into these three places in order and says that $m$ is a maximal element of $P$ with respect to $R$.

```lean
def IsMaximalElem.dfn : SetTheorySemisentence 3 :=
  “m P R. m ∈ P ∧ ∀ x ∈ P, (∃ p, !kpair.dfn p m x ∧ p ∈ R) → x = m”

theorem maximal_greatest :
    𝗭𝗙 ⊢ (“∀ P R, !IsLinearOrderOn.dfn R P → ∀ m, !IsMaximalElem.dfn m P R →
      !IsGreatestElem.dfn m P R” : SetTheorySentence)
```

The Lean statements differ from the text in four points of formulation. First, "$R$ is a relation on $A$" is written as: every element of $R$ is an ordered pair formed from two elements of $A$, which is what $R\subseteq A\times A$ says. Second, a partially ordered set $(P,\le)$ is written as two sets, $P$ and a relation $R$ on $P$, rather than as the ordered pair formed from them. The formulas for maximal and minimal elements state $x\in P$, which the definition in the text, "$m\le x$ implies $x=m$", does not write out. Since the elements of $R$ are all ordered pairs of elements of $P$, the two mean the same. Third, the two ordered pairs of Theorem 0.3.1, the equivalence classes and the quotient set in Theorem 0.3.3, and the relation $E$ of item 4 are written in the sentences as "there is a set $c$ whose elements are exactly ...". By Theorem 0.2.1 there is only one such set, so it is the set in the text; the sentence also says that it exists. Fourth, $A/E=\mathcal{A}$ in item 4 is written as: the elements of $\mathcal{A}$ are exactly the equivalence classes of the elements of $A$ with respect to $E$.

The method of proof is the same as in Section 0.2. The sentence is first verified to hold in every model of `𝗭𝗙`, and provability then follows by the completeness theorem (Theorem 0.1.2). The arguments in the models are all the proofs of the text. For Theorem 0.3.1, $a=c$ is first obtained from $\{a\}\in(c,d)$, and then the two cases $a=b$ and $a\neq b$ are treated. Theorem 0.3.2 cites Foundation's Cartesian product `A ×ˢ B` and its lemma `mem_prod_iff`. This set is exactly the set separated out of $\mathcal{P}(\mathcal{P}(A\cup B))$ by the separation schema with the formula of the text. Uniqueness uses the argument of Theorem 0.2.1. Theorem 0.3.3 is written item by item following the proof in the text. The separation schema gives the equivalence classes out of $A$, the quotient set out of $\mathcal{P}(A)$, and the relation $E$ out of $A\times A$. The first three items of Theorem 0.3.4 are written following the proof in the text. The last sentence also follows the method of the text. Reversing each ordered pair of $R$ gives a relation that is separated out of $P\times P$ by the separation schema. It is a partial order on $P$, and a linear order when $R$ is one. Its greatest and maximal elements are exactly the least and minimal elements of $R$, and the first three items are applied to it.

For each declaration Lean gives an axiom report, which lists the axioms of Lean that its proof uses directly or indirectly. How to read it is explained in the section "Lean formalization" of Chapter 1. The report of every declaration in this section includes `Classical.choice`. This axiom comes from arguments at the level of Lean, for example Foundation's proof of the completeness theorem. So the reports cannot show whether a theorem needs the axiom of choice. The statement itself is "`𝗭𝗙` proves a certain sentence", and the axioms of `𝗭𝗙` do not include the axiom of choice. So Lean confirms that these sentences are provable in Foundation's `𝗭𝗙`. By the comparison of the two formulations in Section 0.2, they are then provable in ZF as given by Definition 0.2.1, which is exactly what the label [ZF] says.

| Text | Lean declaration | File | Axiom report |
| --- | --- | --- | --- |
| Theorem 0.3.1 | `AC.Sec03.pair_eq_iff` | [AC/Sec03.lean](../lean/AC/Sec03.lean) | has `Classical.choice` |
| Theorem 0.3.2 | `AC.Sec03.exists_unique_prod` | [AC/Sec03.lean](../lean/AC/Sec03.lean) | has `Classical.choice` |
| Theorem 0.3.3(1) | `AC.Sec03.mem_eqvClass_self` | [AC/Sec03.lean](../lean/AC/Sec03.lean) | has `Classical.choice` |
| Theorem 0.3.3(2) | `AC.Sec03.eqvClass_eq_iff` | [AC/Sec03.lean](../lean/AC/Sec03.lean) | has `Classical.choice` |
| Theorem 0.3.3(3) | `AC.Sec03.eqvClass_eq_or_disjoint`, `AC.Sec03.quotientSet_isPartition` | [AC/Sec03.lean](../lean/AC/Sec03.lean) | has `Classical.choice` |
| Theorem 0.3.3(4) | `AC.Sec03.partition_isQuotientSet` | [AC/Sec03.lean](../lean/AC/Sec03.lean) | has `Classical.choice` |
| Theorem 0.3.4(1) | `AC.Sec03.greatest_unique`, `AC.Sec03.least_unique` | [AC/Sec03.lean](../lean/AC/Sec03.lean) | has `Classical.choice` |
| Theorem 0.3.4(2) | `AC.Sec03.greatest_maximal`, `AC.Sec03.least_minimal` | [AC/Sec03.lean](../lean/AC/Sec03.lean) | has `Classical.choice` |
| Theorem 0.3.4(3) | `AC.Sec03.maximal_greatest`, `AC.Sec03.minimal_least` | [AC/Sec03.lean](../lean/AC/Sec03.lean) | has `Classical.choice` |

## Bibliographic notes

Where the full proofs are found:

- Definition 0.3.1 and Theorem 0.3.1: T. Banakh, *Classical Set Theory: Theory of Sets and Classes* (arXiv:2006.01613, 6th edition, 2026), Section 5, Definition 5.10 and Proposition 5.11; the proof uses Proposition 5.8. T. Button, *Set Theory: An Open Introduction* (Open Logic Project, Fall 2021 edition), Section 2.5, gives the same definition and the step-by-step notation for tuples, and leaves Theorem 0.3.1 as Problem 2.8. The definition is due to Kuratowski; see A. Kanamori, "The Empty Set, the Singleton, and the Ordered Pair" (*The Bulletin of Symbolic Logic*, 2003), p. 291.
- Theorem 0.3.2: Button's book, Section 9.5, Proposition 9.6.
- Relations, functions, and operations on them: chapters 3 and 4 of Button's book; R. Hammack, *Book of Proof* (3rd edition, 2018), chapters 11 and 12; sections 1 and 2 of the supplement "Basic Set Theory" to the entry "Set Theory" (J. Bagaria) of the *Stanford Encyclopedia of Philosophy*. As in this supplement, the functions of this section do not include the $Y$ of $f\colon X\to Y$ as part of the function.
- Theorem 0.3.3: E. Dummit, *Introduction to Proof (part 3): Relations, Orderings, and Functions* (lecture notes, 2023, v. 2.55), Section 3.2.2: "Proposition (Properties of Equivalence Classes)" proves items 1 to 3, and "Theorem (Equivalence Relations and Partitions)" proves item 4. Items 1 to 3 are also in Hammack's book, Theorem 11.1 and Theorem 11.2, and in Button's book, Proposition 3.12.
- Partial orders, strict partial orders, and well-orders: Button's book, Section 3.5 and Section 10.3. A. Karagila, *Axiomatic Set Theory* (lecture notes, edition of November 18, 2025), chapter 2, takes a partial order to be an irreflexive and transitive relation, that is, a strict partial order in the sense of this section.
- Theorem 0.3.4: Dummit's lecture notes, Section 3.3.2, items 1, 4, and 5 of "Proposition (Properties of Extremal Elements)", and the same section also has an example of a unique minimal element that is not a least element; Banakh's book, Exercise 19.11, states the first half of item 2, that a greatest element is a maximal element, and Exercise 19.12 states item 3 and its converse.
- Chains and upper bounds: Banakh's book, Section 35. This statement of Zorn's lemma is in Karagila's lecture notes, Theorem 6.9.
