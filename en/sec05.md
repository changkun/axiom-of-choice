# Section 0.5: The Size of Sets

Before a film begins, one can tell whether there are as many spectators as seats without counting either: ask each spectator to take a seat. If no one is left standing and no seat is left empty, there are as many spectators as seats. This way of comparing only pairs off the things on the two sides one to one and needs no counting, so it also works for infinitely many things. Pair each natural number $n$ with the even number $2n$. Each natural number is then paired with exactly one even number, and each even number with exactly one natural number. The even numbers are only a part of the natural numbers, yet by the standard of pairing there are as many of them as there are natural numbers.

This section compares the sizes of sets by pairing. First the bijections of Section 0.3 are used to define "as many", and from this the finite, infinite, and countable sets are defined. Then three theorems are proved. Every set is strictly smaller than its power set. If each of two sets can be injected into the other, the two have equally many elements. The set of real numbers has as many elements as the power set of the set of natural numbers, and is therefore uncountable. Finally the continuum hypothesis is stated. These theorems are all proved in ZF. A few statements that look equally basic require the axiom of choice of Chapter 1 or a weak form of it. This section points them out where they come up and does not use them in proofs.

## Equinumerosity

::: {.definition label="Definition 0.5.1" title="Equinumerous sets and the comparison of size"}
Let $X$, $Y$ be sets. If there is a bijection from $X$ to $Y$, then $X$ is said to be **equinumerous** with $Y$, written $X\approx Y$. If there is an injection from $X$ to $Y$, one writes $|X|\le|Y|$. If $|X|\le|Y|$ and $X$ is not equinumerous with $Y$, one writes $|X|<|Y|$ and says that $X$ is strictly smaller than $Y$.
:::

The expressions $|X|\le|Y|$ and $|X|<|Y|$ are each read as a whole; this section gives $|X|$ by itself no meaning. A chain such as $|X|<|Y|<|Z|$ means $|X|<|Y|$ and $|Y|<|Z|$, and other chains are read in the same way. Defining $|X|$ as an object, the cardinal of $X$, requires ordinals. Chapter 5 gives this definition. A well-orderable set gets the least ordinal equinumerous with it, and the remaining sets are handled by Scott's trick (Definition 5.11). Under the axiom of choice only the first case occurs.

::: {.theorem label="Theorem 0.5.1" title="Basic properties of equinumerosity and injections [ZF]"}
Let $X$, $Y$, $Z$ be sets.

1. $X\approx X$; $X\approx Y$ implies $Y\approx X$; $X\approx Y$ and $Y\approx Z$ imply $X\approx Z$.
2. $|X|\le|X|$; $|X|\le|Y|$ and $|Y|\le|Z|$ imply $|X|\le|Z|$.
3. $X\subseteq Y$ implies $|X|\le|Y|$; $X\approx Y$ implies $|X|\le|Y|$ and $|Y|\le|X|$.
:::

::: {.proof}
$\mathrm{id}_X$ is a bijection. The inverse function of a bijection $f\colon X\to Y$ is a bijection from $Y$ to $X$. Let $f\colon X\to Y$ and $g\colon Y\to Z$ be injections. Then $g(f(x))=g(f(x'))$ implies $f(x)=f(x')$, which in turn implies $x=x'$, so $g\circ f$ is an injection. The composition of two surjections is clearly a surjection, so the composition of two bijections is a bijection. When $X\subseteq Y$, $\mathrm{id}_X$ is also an injection from $X$ to $Y$. A bijection and its inverse function are both injections.
:::

By item 1, $\approx$ has the three properties of an equivalence relation. But it is not a relation in the sense of Section 0.3, because the totality of all sets does not form a set (Theorem 0.2.4).

::: {.example label="Example 0.5.1" title="Even numbers, integers, and a three-element set"}
Let $E$ be the set of even numbers. The function $n\mapsto 2n$ is a bijection from $\mathbb{N}$ to $E$: by the cancellation law for multiplication, $2m=2n$ implies $m=n$; by definition, every even number is some $2n$. So $\mathbb{N}\approx E$, while $E\subseteq\mathbb{N}$. $E\neq\mathbb{N}$, because $1$ is not even: $2\cdot 0=0$, and $2k\ge 2$ when $k\ge 1$.

It can be verified by induction on $n$ that every natural number has exactly one of the two forms $2k$ and $2k+1$, with $k$ a natural number. The verification is omitted. Let $g\colon\mathbb{N}\to\mathbb{Z}$ send $2k$ to $k$ and $2k+1$ to $-(k+1)$. It gives in turn $0,-1,1,-2,2,\dots$ and is a bijection; its inverse function sends $k\ge 0$ to $2k$ and $k<0$ to $-2k-1$. So $\mathbb{N}\approx\mathbb{Z}$.

Let $a$, $b$, $c$ be pairwise distinct. Then $\{(a,0),(b,1),(c,2)\}$ is a bijection from $\{a,b,c\}$ to $3=\{0,1,2\}$, and $\{a,b,c\}\approx 3$.
:::

## Finite and infinite sets

Counting the elements of $\{a,b,c\}$ means pairing its elements in turn with $0$, $1$, $2$, and the last bijection of Example 0.5.1 does just this. By Section 0.4, the natural number $n$ is precisely the set $\{0,1,\dots,n-1\}$, so "has exactly $n$ elements" can be expressed as "is equinumerous with $n$".

::: {.definition label="Definition 0.5.2" title="Finite and infinite sets"}
If a set $X$ is equinumerous with some natural number, then $X$ is called a **finite set**; otherwise $X$ is called an **infinite set**.
:::

The empty set is equinumerous with $0$ and is a finite set. To say that a finite set "has exactly $n$ elements", one also needs to know that no set is equinumerous with two different natural numbers at once. To say that $\mathbb{N}$ is an infinite set, one needs to know that it is equinumerous with no natural number. Both follow from the theorem below. It says that when $n+1$ apples are put into $n$ drawers, some drawer always holds more than one apple.

::: {.theorem label="Theorem 0.5.2" title="Pigeonhole principle [ZF]"}
1. For every natural number $n$, there is no injection from $S(n)$ to $n$.
2. Let $m$, $n$ be natural numbers. If $m\approx n$, then $m=n$.
3. For every natural number $n$, there is no injection from $\mathbb{N}$ to $n$. In particular, $\mathbb{N}$ is an infinite set.
:::

::: {.proof}
(1) By induction on $n$. There is no function from $S(0)=\{0\}$ to $0=\varnothing$, because its value at $0$ must belong to the empty set. Suppose the claim holds for $n$ and $f\colon S(S(n))\to S(n)$ is an injection. Below, an injection $g$ from $S(n)$ to $n$ is constructed, contradicting the induction hypothesis. Note that $S(S(n))=S(n)\cup\{S(n)\}$ and $S(n)\setminus\{n\}=n$. If no element of $S(n)$ is sent to $n$ by $f$, let $g=f\restriction S(n)$. Otherwise there is exactly one $j\in S(n)$ with $f(j)=n$. Let $\tau\colon S(n)\to S(S(n))$ send $j$ to $S(n)$ and leave the other elements fixed; it is an injection, because $S(n)\notin S(n)$ (Theorem 0.2.3). Let $g=f\circ\tau$; it differs from $f$ only at $j$, where $g(j)=f(S(n))$. In both cases $g$ is an injection, and its values are all values of $f$ at elements not sent to $n$, so they all belong to $S(n)\setminus\{n\}=n$.

(2) Suppose $m\approx n$ and $m\neq n$; we may assume $m<n$. By item 4 of Theorem 0.4.3, no natural number lies between $m$ and $S(m)$, so $S(m)\le n$, that is, $S(m)\subseteq n$ (Section 0.4). Restricting a bijection from $n$ to $m$ to $S(m)$ gives an injection from $S(m)$ to $m$, contradicting (1).

(3) $S(n)$ is a natural number, and its elements are all natural numbers (item 1 of Theorem 0.4.3). An injection from $\mathbb{N}$ to $n$, restricted to $S(n)$, is an injection from $S(n)$ to $n$, contradicting (1). A bijection from $\mathbb{N}$ to $n$ is such an injection, so $\mathbb{N}$ is equinumerous with no natural number.
:::

Item 1 of Theorem 0.5.2 is called the **pigeonhole principle**. By item 2, only one natural number is equinumerous with a finite set $X$, and it is the number of elements of $X$. In Example 0.5.1, $\mathbb{N}$ is equinumerous with $E$, one of its subsets other than itself. Dedekind took this property as the definition of an infinite set in 1888; its relation to Definition 0.5.2 is discussed in Chapter 2, Section 2.3, and in Chapter 20.

An infinite set is equinumerous with no natural number. At least how many elements does it have?

::: {.theorem label="Theorem 0.5.3" title="An infinite set has arbitrarily many elements [ZF]"}
Let $X$ be an infinite set. For every natural number $n$, there is an injection from $n$ to $X$.
:::

::: {.proof}
By induction on $n$; the formula proved is "there is an injection from $n$ to $X$", with $X$ as a parameter. The empty function is an injection from $0$ to $X$. Let $f\colon n\to X$ be an injection. Then $f$ is not a surjection, since otherwise $X\approx n$. Take $x\in X\setminus\operatorname{ran}f$; then $f\cup\{(n,x)\}$ is an injection from $S(n)$ to $X$.
:::

Each step of the induction takes only one element $x$, and the principle of induction combines these steps into the single conclusion "for every $n$ there is an injection". This does not give an injection from $\mathbb{N}$ to $X$. For each $n$ there is more than one injection from $n$ to $X$. To piece them together into one injection from $\mathbb{N}$ to $X$, one must first fix one for every $n$ at the same time. That means taking one element from each of countably many nonempty sets, with no rule that specifies which one to take. This is the same difficulty met in Chapter 1, Section 1.2. "Every infinite set has a subset equinumerous with $\mathbb{N}$" can be proved from the axiom of countable choice (Theorem 2.7 and Theorem 2.8 of Chapter 2, Theorem 7.1 of Chapter 7). Assuming ZF is consistent, it cannot be proved in ZF. What happens without it is discussed in Chapter 20.

## Countable and uncountable sets

Example 0.5.1 arranges the integers in a list $0,-1,1,-2,2,\dots$, whose term $n$ is $g(n)$. The sets that can be arranged in a list in this way, together with the finite sets, are the countable sets defined below. Section 0.1 calls a language with only finitely many or countably infinitely many nonlogical symbols a countable language, and the word "countable" there has this meaning.

::: {.definition label="Definition 0.5.3" title="Countable sets"}
A set equinumerous with $\mathbb{N}$ is called **countably infinite**. A set that is finite or countably infinite is called **countable**, or a countable set. A set that is not a countable set is called an **uncountable set**, and one also says that it is uncountable.
:::

The sets $\mathbb{N}$, $E$, and $\mathbb{Z}$ are all countably infinite, and $\{a,b,c\}$ is a finite countable set. By Theorem 0.5.2, a countably infinite set is not a finite set. The next two theorems reduce countability to the existence of injections and surjections. First consider the subsets of $\mathbb{N}$. List the elements of such a subset in increasing order: term $0$ is its least element, and the term after each term is the least of the elements larger than it. The list either stops at some term or goes on forever.

::: {.theorem label="Theorem 0.5.4" title="Subsets of the set of natural numbers [ZF]"}
Every subset of $\mathbb{N}$ is either a finite set or countably infinite.
:::

::: {.proof}
Let $A\subseteq\mathbb{N}$ be an infinite set. For each $a\in A$, the set $A$ has an element greater than $a$. Otherwise $A\subseteq S(a)$, and by Theorem 0.5.3 there is an injection from $S(S(a))$ to $A$. It is also an injection to $S(a)$, contradicting Theorem 0.5.2. By Theorem 0.4.4, let $g(a)=\min\{b\in A:a<b\}$; the function $g\colon A\to A$ is separated from $A\times A$ by the axiom schema of separation. $A$ is not empty, because the empty set is finite. By the recursion theorem, there is a function $e\colon\mathbb{N}\to A$ with $e(0)=\min A$ and $e(S(n))=g(e(n))$.

Since $e(n)<e(S(n))$, induction on $n$ gives that $m<n$ implies $e(m)<e(n)$, so $e$ is an injection. Suppose some $b\in A$ is not in the range of $e$. Then $e(0)=\min A\le b$ and $e(0)\neq b$, so $e(0)<b$. If $e(n)<b$, then $b\in\{c\in A:e(n)<c\}$, so $e(S(n))\le b$, and in the same way $e(S(n))<b$. By the principle of induction, every $e(n)$ is less than $b$, that is, belongs to $b$. So $e$ is an injection from $\mathbb{N}$ to $b$, contradicting item 3 of Theorem 0.5.2. Hence $e$ is a bijection.
:::

::: {.theorem label="Theorem 0.5.5" title="Several formulations of countability [ZF]"}
Let $X$, $Y$ be sets.

1. The following three are equivalent: $X$ is countable; $|X|\le|\mathbb{N}|$; $X=\varnothing$ or there is a surjection from $\mathbb{N}$ to $X$.
2. If $|X|\le|Y|$ and $Y$ is countable, then $X$ is countable; if $|X|\le|Y|$ and $Y$ is finite, then $X$ is finite. In particular, a subset of a countable set is countable, and a subset of a finite set is finite.
:::

::: {.proof}
(1) Suppose $X$ is countable. When $X\approx\mathbb{N}$, the bijection is the required injection. When $X\approx n$, the elements of $n$ are all natural numbers, and a bijection from $X$ to $n$ is also an injection to $\mathbb{N}$. Conversely, let $f\colon X\to\mathbb{N}$ be an injection. Then $X\approx f[X]$, and by Theorem 0.5.4, $f[X]$ is finite or countably infinite, so $X$ is too.

Again let $f\colon X\to\mathbb{N}$ be an injection, and let $X$ be nonempty. Fix $x_0\in X$. For $n\in f[X]$ let $s(n)$ be the unique $x$ with $f(x)=n$, and otherwise let $s(n)=x_0$. Then $s(f(x))=x$, so $s\colon\mathbb{N}\to X$ is a surjection. Conversely, let $s\colon\mathbb{N}\to X$ be a surjection. For $x\in X$, the preimage $s^{-1}[\{x\}]$ is nonempty; let $f(x)$ be its least element (Theorem 0.4.4). Then $s(f(x))=x$, so $f(x)=f(x')$ implies $x=x'$, and $f$ is an injection. When $X=\varnothing$, the empty function is an injection.

(2) By the composition of injections and (1), $X$ is countable. Suppose $Y\approx n$; then there is an injection from $X$ to $n$. If $X$ were countably infinite, there would be an injection from $\mathbb{N}$ to $n$, contradicting item 3 of Theorem 0.5.2, so $X$ is finite.
:::

Obtaining an injection from a surjection requires taking a preimage for each $x$. Here a rule is available, namely taking the least one, so as in Theorem 1.2 of Chapter 1 the axiom of choice is not needed. For surjections in general, the statement that every surjection has a right inverse is equivalent to the axiom of choice (Theorem 6.3 of Chapter 6).

::: {.example label="Example 0.5.2" title="Pairs of natural numbers and the rational numbers"}
Let $J(m,n)=(m+n)(m+n)+n$. Then $J\colon\mathbb{N}\times\mathbb{N}\to\mathbb{N}$ is an injection. Suppose $J(m,n)=J(m',n')$, and write $d=m+n$ and $d'=m'+n'$. If $d<d'$, then $d+1\le d'$, and
$$
J(m',n')\ge d'd'\ge(d+1)(d+1)=dd+2d+1>dd+n=J(m,n),
$$
because $n\le d$, a contradiction. In the same way $d'<d$ is impossible. So $d=d'$, the cancellation law for addition gives $n=n'$, and then $m=m'$. By Theorem 0.5.5, $\mathbb{N}\times\mathbb{N}$ is countable. The function $n\mapsto(n,0)$ is an injection from $\mathbb{N}$ to it, so by item 2 of Theorem 0.5.5 and Theorem 0.5.2 it is not a finite set, and therefore $\mathbb{N}\times\mathbb{N}\approx\mathbb{N}$.

Replacing each of the two components by the bijection of Example 0.5.1 gives $\mathbb{Z}\times\mathbb{Z}\approx\mathbb{N}\times\mathbb{N}$, so $\mathbb{Z}\times(\mathbb{Z}\setminus\{0\})$, as a subset of it, is countable. It is also nonempty. By Theorem 0.5.5 there is a surjection from $\mathbb{N}$ to $\mathbb{Z}\times(\mathbb{Z}\setminus\{0\})$. Sending $(a,b)$ further to $a/b$ gives a surjection from $\mathbb{N}$ to $\mathbb{Q}$, so $\mathbb{Q}$ is countable. The function $k\mapsto k/1$ is an injection from $\mathbb{N}$ to $\mathbb{Q}$, and the same reasoning shows that $\mathbb{Q}$ is not a finite set, so $\mathbb{Q}\approx\mathbb{N}$. When an injection is obtained from this surjection, each rational number gets the representative with the least index; no representatives are taken arbitrarily for the equivalence classes.
:::

The function $J$ also puts countably many countable sets together into one countable set, provided that an injection into $\mathbb{N}$ is given for each of them.

::: {.theorem label="Theorem 0.5.6" title="Countable unions with given injections [ZF]"}
Let $(A_n)_{n\in\mathbb{N}}$ be an indexed family of sets, and let $(f_n)_{n\in\mathbb{N}}$ also be an indexed family of sets, in which each $f_n$ is an injection from $A_n$ to $\mathbb{N}$. Then $\bigcup_{n\in\mathbb{N}}A_n$ is countable.
:::

::: {.proof}
For $x$ in the union, let $k(x)$ be the least $n$ with $x\in A_n$ (Theorem 0.4.4), and let $F(x)=J\bigl(k(x),f_{k(x)}(x)\bigr)$. Suppose $F(x)=F(y)$. Since $J$ is an injection, Theorem 0.3.1 gives $k(x)=k(y)$, written $k$, and $f_k(x)=f_k(y)$. Both $x$ and $y$ belong to $A_k$, and $f_k$ is an injection, so $x=y$. By Theorem 0.5.5, the union is countable.
:::

Taking $A_0=A$ and $f_0=f$, and $A_n=B$ and $f_n=g$ for $n\ge 1$, shows that the union of two countable sets $A$, $B$ is countable. Here only two injections $f$, $g$ are taken. The theorem requires the family of injections $(f_n)$ to be given. If one knows only that each $A_n$ is countable, then for each $n$ there is an injection. But combining them into one family requires taking one element from each of infinitely many sets of injections. Exercise 1.2 of Chapter 1 asks about this very step. "The union of countably many countable sets is countable" can be proved from the axiom of countable choice of Chapter 7 (Theorem 2.1 of Chapter 2). Assuming ZF is consistent, it cannot be proved in ZF, and Chapter 19 gives a model in which it does not hold.

## Cantor's theorem

The sets of natural numbers, of integers, and of rational numbers are all countable. Is every infinite set countable? Suppose $f$ assigns to each natural number $n$ a subset $f(n)$ of $\mathbb{N}$, and arrange these subsets in a table. Row $n$ corresponds to $f(n)$, and column $m$ holds $1$ if $m\in f(n)$ and $0$ if $m\notin f(n)$. Read off along the diagonal the entry in row $n$ and column $n$, and change $1$ to $0$ and $0$ to $1$; this gives a new row. The set it corresponds to is $D=\{n\in\mathbb{N}:n\notin f(n)\}$. For each $n$, the number $n$ belongs to exactly one of $D$ and $f(n)$, so $D\neq f(n)$, and $D$ is not in the table. Figure 0.5.1 draws the beginning of this table.

![Figure 0.5.1 The diagonal argument. Row n records the set f(n): column m holds 1 if m belongs to f(n) and 0 if it does not; the sets f(0) to f(5) in the table are, in order, the set of even numbers, the empty set, {1,2,3}, the set of all natural numbers, the set of odd numbers, and {0,5}. The cells on the diagonal are framed in teal. The bottom row is D, which reverses every entry on the diagonal and begins 0, 1, 0, 0, 1, 0, so D differs from row n in column n and is none of the rows of the table.](../figures/en/svg/sec05-diagonal.svg)

This argument is called the **diagonal argument**. It uses no property of $\mathbb{N}$ and works for every set, so every set is strictly smaller than its power set.

::: {.theorem label="Theorem 0.5.7" title="Cantor's theorem [ZF]"}
Let $X$ be a set.

1. There is no surjection from $X$ to $\mathcal{P}(X)$.
2. $|X|<|\mathcal{P}(X)|$.
:::

::: {.proof}
(1) Let $f\colon X\to\mathcal{P}(X)$. By the axiom schema of separation, $D=\{x\in X:x\notin f(x)\}$ is a subset of $X$. If there were $d\in X$ with $f(d)=D$, then $d\in D$ if and only if $d\notin f(d)$, that is, if and only if $d\notin D$, a contradiction. So $D$ is not a value of $f$.

(2) The function $x\mapsto\{x\}$ is an injection from $X$ to $\mathcal{P}(X)$, because $\{x\}=\{y\}$ implies $x=y$. A bijection is a surjection, so by (1), $X$ is not equinumerous with $\mathcal{P}(X)$.
:::

This theorem is called **Cantor's theorem**. The set $D$ is determined from $f$ by a formula, and the proof makes no selection. $D$ is written in the same way as $R_A=\{x\in A:x\notin x\}$ in Theorem 0.2.4. There $x$ is compared with itself; here $x$ is compared with $f(x)$. Cantor had already proved in 1874, by another method, that the set of real numbers cannot be put in one-to-one correspondence with the set of natural numbers. In 1891 he put forward the diagonal argument, which he published in a short paper in 1892. He used it to prove that uncountable sets exist, and generalized the method to obtain Theorem 0.5.7.

Each row of Figure 0.5.1 is a function taking the value $0$ or $1$. In general, let $A\subseteq X$; the **characteristic function** $\chi_A\colon X\to\{0,1\}$ of $A$ takes the value $1$ at the elements of $A$ and the value $0$ at the other elements. The function $A\mapsto\chi_A$ is a bijection from $\mathcal{P}(X)$ to $\{0,1\}^X$, whose inverse function sends $u$ to $u^{-1}[\{1\}]$, so $\mathcal{P}(X)\approx\{0,1\}^X$. The elements of $\{0,1\}^{\mathbb{N}}$ are called **binary sequences**, and row $n$ of the table is $\chi_{f(n)}$. $\mathcal{P}(\mathbb{N})$ is nonempty, and if it were countable, then by Theorem 0.5.5 there would be a surjection from $\mathbb{N}$ to it, contradicting Theorem 0.5.7. So $\mathcal{P}(\mathbb{N})$ is an uncountable set, and so is $\{0,1\}^{\mathbb{N}}$, which is equinumerous with it.

## The Cantor–Bernstein theorem

The closed interval $[0,1]$ has one point more than the half-open interval $[0,1)$, namely $1$. Write $X=[0,1]$ and $Y=[0,1)$. The function $g\colon Y\to X$, $g(y)=y$, is an injection. The values of $f\colon X\to Y$, $f(x)=x/2$, belong to $Y$, because $0\le x\le 1$ implies $0\le x/2\le 1/2<1$. Moreover $x/2=x'/2$ implies $x=x'$, so $f$ is also an injection. Are the two sets equinumerous? If $X$ is to be put in one-to-one correspondence with $Y$, the extra point $1$ is not a value of $g$ and can only be sent by $f$, to $1/2$. The point $1/2$ of $X$ could have been sent by the inverse of $g$ to the point $1/2$ of $Y$, but that point is already taken. So it too is sent by $f$, to $1/4$, and so on. The set formed by $1,1/2,1/4,\dots$ is denoted $C$. Let $h$ send each point of $C$ to its half and leave the other points fixed; then $h$ is a bijection from $X$ to $Y$. Figure 0.5.2 draws the paths that $f$ and $g$ trace back and forth, and the $h$ obtained in this way.

![Figure 0.5.2 The back-and-forth maps in the Cantor–Bernstein theorem. X is the closed interval from 0 to 1, Y is the half-open interval from 0 to 1 without 1, f sends x to x/2, and g sends y to y itself. In the left diagram the upper line is X and the lower line is Y; the thin arrows slanting downward are f, and the thin arrows pointing straight up are g. The point 1 of X is not a value of g. Going back and forth along f and g from it passes in X through 1/2, 1/4, 1/8 in turn; 1 and these points belong to C and are drawn as solid teal dots. The labels C₀, C₁, C₂, C₃ above them name the sets in the proof of Theorem 0.5.8 that they belong to. Another path, starting from 3/4 in Y, passes through 3/8, 3/16 and does not enter C. The thick teal arrows of the right diagram are the bijection h: on C they follow f and send 1, 1/2, 1/4, 1/8 to their halves; outside C they point straight down and send 3/4, 3/8 to themselves.](../figures/en/svg/sec05-back-and-forth.svg)

The general case is handled in the same way. The points of $X$ that are not values of $g$ play the role of $1$ in the example above and must be sent out by $f$. The points reached from them along $g\circ f$ are also sent by $f$. All the other points are values of $g$ and are sent back to $Y$ by the inverse of $g$.

::: {.theorem label="Theorem 0.5.8" title="Cantor–Bernstein theorem [ZF]"}
Let $X$, $Y$ be sets. If $|X|\le|Y|$ and $|Y|\le|X|$, then $X\approx Y$.
:::

::: {.proof}
Let $f\colon X\to Y$ and $g\colon Y\to X$ be injections. $Z\mapsto g[f[Z]]$ is a function from $\mathcal{P}(X)$ to $\mathcal{P}(X)$. By the recursion theorem, there is a function $n\mapsto C_n$ with domain $\mathbb{N}$ such that $C_0=X\setminus g[Y]$ and $C_{S(n)}=g[f[C_n]]$. Let $C=\bigcup_{n\in\mathbb{N}}C_n$. Since $g$ is an injection, for $x\in g[Y]$ there is only one $y$ with $g(y)=x$; write it $g^{-1}(x)$. It is the value at $x$ of the inverse function of the bijection $y\mapsto g(y)$ from $Y$ to $g[Y]$. Define $h\colon X\to Y$ as follows: for $x\in C$, let $h(x)=f(x)$; if $x\notin C$, then $x\notin C_0$, that is, $x\in g[Y]$, and let $h(x)=g^{-1}(x)$. The function $h$ is separated from $X\times Y$ by the axiom schema of separation.

$h$ is an injection. Suppose $h(x)=h(x')$. If $x$ and $x'$ both belong to $C$, then $x=x'$ because $f$ is an injection. If neither belongs to $C$, then $x=g(h(x))=g(h(x'))=x'$. There remains the case in which one of them belongs to $C$ and the other does not belong to $C$; we may assume $x\in C_n$ and $x'\notin C$. Then $x'=g(h(x'))=g(h(x))=g(f(x))\in C_{S(n)}\subseteq C$, a contradiction.

$h$ is a surjection. Let $y\in Y$. If $g(y)\notin C$, then $h(g(y))=g^{-1}(g(y))=y$. If $g(y)\in C_n$, then $n\neq 0$, because $g(y)\in g[Y]$; by Example 0.4.1, $n=S(m)$, so there is $x\in C_m$ with $g(y)=g(f(x))$. Since $g$ is an injection, $y=f(x)=h(x)$.
:::

This theorem is called the **Cantor–Bernstein theorem**, and also the Schröder–Bernstein theorem. In the proof, $C_n$, $C$, and $h$ are all given by formulas, and $g^{-1}(x)$ is unique, so no choice is used. A careless proof can use choice in either of two ways. One way is to link the elements into separate paths, back and forth along $f$ and $g$, and to decide for each path whether to use $f$ or the inverse of $g$ on it. On paths that extend without end in both directions, and on paths that close up into a loop, either one works. Deciding path by path without a rule then means infinitely many selections. The proof above treats all paths alike by one rule: outside $C$ it always uses the inverse of $g$. The other way is to well-order $X$ and $Y$ first and then compare their sizes through the well-orders. This uses the well-ordering theorem of Chapter 3 (proved in Theorem 6.1 of Chapter 6). Bernstein proved this theorem in 1897 in Cantor's seminar at Halle. Borel included the proof in his lectures on the theory of functions of 1898, *Leçons sur la théorie des fonctions*. Dedekind also gave a proof of this theorem.

In the example above, $g[Y]=[0,1)$, so $C_0=\{1\}$, $C_1=\{1/2\}$, $C_2=\{1/4\}$, and so on, and $h$ is precisely the bijection on the right of Figure 0.5.2.

By Theorem 0.5.8, $|X|<|Y|$ can also be expressed as follows: $|X|\le|Y|$, while $|Y|\le|X|$ does not hold. $|X|<|Y|$ and $|Y|<|Z|$ imply $|X|<|Z|$. Composition gives $|X|\le|Z|$. If $X\approx Z$, then $|Z|\le|X|\le|Y|$, which together with $|Y|\le|Z|$ gives $Y\approx Z$ by Theorem 0.5.8, a contradiction. So Cantor's theorem gives a sequence of larger and larger sets:
$$
|\mathbb{N}|<|\mathcal{P}(\mathbb{N})|<|\mathcal{P}(\mathcal{P}(\mathbb{N}))|<\cdots.
$$
Do any two sets $X$, $Y$ always satisfy $|X|\le|Y|$ or $|Y|\le|X|$? This statement is equivalent to the axiom of choice (Theorem 6.4 of Chapter 6). Assuming ZF is consistent, it cannot be proved in ZF. Without the axiom of choice, two sets may be such that neither can be injected into the other; Chapter 20 discusses this situation.

## The set of real numbers is uncountable

How much larger is the set of real numbers than the set of natural numbers? The theorem below says that the set of real numbers is equinumerous with $\mathcal{P}(\mathbb{N})$. The proof finds injections in both directions and then applies the Cantor–Bernstein theorem. An injection from the real numbers to $\mathcal{P}(\mathbb{N})$ is almost ready-made: by Section 0.4, a real number is a subset of $\mathbb{Q}$, and $\mathbb{Q}\approx\mathbb{N}$. The other direction sends $A\subseteq\mathbb{N}$ to a sum. The number $0$ in $A$ contributes $2/3$, the number $1$ contributes $2/9$, and the number $2$ contributes $2/27$. Each number contributes one third of what the number before it contributes. So $\{0\}$ corresponds to $2/3$, $\{1\}$ to $2/9$, $\{0,1\}$ to $8/9$, and $\varnothing$ to $0$. Each number contributes more than all the numbers after it contribute together, so different subsets give different numbers. When $A$ is infinite this sum is not defined, and the proof replaces it by a cut formed from the partial sums.

::: {.theorem label="Theorem 0.5.9" title="The set of real numbers is equinumerous with the power set of the set of natural numbers [ZF]"}
$\mathbb{R}\approx\mathcal{P}(\mathbb{N})$, and hence $\mathbb{R}\approx\{0,1\}^{\mathbb{N}}$. $\mathbb{R}$ is an uncountable set.
:::

::: {.proof}
By Example 0.5.2, fix a bijection $e\colon\mathbb{N}\to\mathbb{Q}$. Every real number is a subset of $\mathbb{Q}$ (Definition 0.4.3), and $x\mapsto e^{-1}[x]$ is an injection from $\mathbb{R}$ to $\mathcal{P}(\mathbb{N})$: since $e$ is a surjection, $x=e[e^{-1}[x]]$.

Next, an injection from $\mathcal{P}(\mathbb{N})$ to $\mathbb{R}$ is constructed. By the recursion theorem, let $u_0=1$ and $u_{S(k)}=u_k/3$. These are all positive rational numbers, and $u_k=3u_{S(k)}$. For $A\subseteq\mathbb{N}$, let $s_A(0)=0$; for $k\in A$ let $s_A(S(k))=s_A(k)+2u_{S(k)}$, and for $k\notin A$ let $s_A(S(k))=s_A(k)$. This is the recursion theorem applied to the function $(k,q)\mapsto(S(k),q+c)$ on $\mathbb{N}\times\mathbb{Q}$ with starting point $(0,0)$, where $c$ is $2u_{S(k)}$ when $k\in A$ and $0$ otherwise. The value at $k$ of the resulting function has first component $k$, and its second component is written $s_A(k)$. $s_A(k)$ is nondecreasing in $k$. Induction on $k$ gives $s_A(k)\le 1-u_k$, the induction step using the equation $1-u_k+2u_{S(k)}=1-u_{S(k)}$. Let
$$
x_A=\{q\in\mathbb{Q}:\text{there is }k\in\mathbb{N}\text{ with }q<s_A(k)\}.
$$
Then $x_A$ is a cut. First, $-1<0=s_A(0)$, so $-1\in x_A$; each $s_A(k)<1$, so $1\notin x_A$. Next, $p<q\in x_A$ implies $p\in x_A$. Finally, when $q<s_A(k)$, the average of $q$ and $s_A(k)$ belongs to $x_A$ and is greater than $q$. Since $s_A$ is uniquely determined by $A$, the function $A\mapsto x_A$ can be separated from $\mathcal{P}(\mathbb{N})\times\mathbb{R}$ by the axiom schema of separation.

Let $A\neq B$, and let $m$ be the least natural number that belongs to only one of the two; we may assume $m\in A$ and $m\notin B$. $A$ and $B$ agree on the numbers less than $m$, so induction on $k\le m$ gives $s_A(m)=s_B(m)$, written $c$. Let $r=c+u_{S(m)}$. Then $s_A(S(m))=c+2u_{S(m)}>r$, so $r\in x_A$. On the other hand $s_B(S(m))=c$, and induction on $k\ge S(m)$ gives $s_B(k)\le c+u_{S(m)}-u_k<r$, the induction step using the same equation; for $k\le S(m)$, $s_B(k)\le c<r$. So there is no $k$ with $r<s_B(k)$, and $r\notin x_B$. Hence $x_A\neq x_B$.

By Theorem 0.5.8, $\mathbb{R}\approx\mathcal{P}(\mathbb{N})$. After Cantor's theorem it was shown that $\mathcal{P}(\mathbb{N})\approx\{0,1\}^{\mathbb{N}}$ and that $\mathcal{P}(\mathbb{N})$ is uncountable. If $\mathbb{R}$ were countable, then by item 2 of Theorem 0.5.5, $\mathcal{P}(\mathbb{N})$ would also be countable, a contradiction.
:::

The proof takes only one bijection, $e$; all the other objects are given by formulas. The same proof also shows that $[0,1]\approx\mathbb{R}$: each $x_A$ contains all the negative rational numbers and is contained in $\{q\in\mathbb{Q}:q<1\}$, so it belongs to $[0,1]$. Hence $|\mathbb{R}|\le|\mathcal{P}(\mathbb{N})|\le|[0,1]|\le|\mathbb{R}|$, and by Theorem 0.5.8, $[0,1]\approx\mathbb{R}$. A segment has as many points as the whole line.

## The continuum hypothesis

Of the infinite sets met so far, some are equinumerous with $\mathbb{N}$, for example $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{N}\times\mathbb{N}$, and some are equinumerous with $\mathbb{R}$, for example $[0,1]$, $\mathcal{P}(\mathbb{N})$, and $\{0,1\}^{\mathbb{N}}$. The set of real numbers is also called the continuum. In 1878 Cantor conjectured that every subset of the set of real numbers is either countable or equinumerous with $\mathbb{R}$. The definition below uses the notation of this section to say "there is no other size in between".

::: {.definition label="Definition 0.5.4" title="Continuum hypothesis"}
The **continuum hypothesis** is the statement that there is no set $X$ with $|\mathbb{N}|<|X|<|\mathbb{R}|$. It is denoted $\mathrm{CH}$.
:::

By Theorem 0.5.9, replacing $\mathbb{R}$ in it by $\mathcal{P}(\mathbb{N})$ says the same thing. The relation between Cantor's formulation of 1878, the formulation written with the cardinals of Chapter 5, and this definition is discussed in Chapter 21.

Gödel announced in 1938, and published over the following two years, a proof that, assuming ZFC is consistent, $\mathrm{ZFC}+\mathrm{CH}$ is also consistent. Cohen proved in 1963 that, assuming ZFC is consistent, $\mathrm{ZFC}+\neg\mathrm{CH}$ is also consistent. So, assuming ZFC is consistent, CH is independent of ZFC (Definition 0.1.9). These two results belong to Part 4: Gödel used the constructible universe of Chapter 16, and Cohen used forcing, which Chapter 18 presents. How the independence of CH differs from that of the axiom of choice is discussed in Chapter 21.

The theorems of this section are all proved in ZF. The table below lists several statements that this section mentions but does not use. They look just as basic, yet, assuming ZF is consistent, none of them can be proved in ZF.

| Statement | Principle used to prove it | Where it is discussed |
| --- | --- | --- |
| Every infinite set has a countably infinite subset | Axiom of countable choice | Chapters 2, 7, and 20 |
| The union of countably many countable sets is countable | Axiom of countable choice | Chapters 2, 7, and 19 |
| Any two sets $X$, $Y$ satisfy $\lvert X\rvert\le\lvert Y\rvert$ or $\lvert Y\rvert\le\lvert X\rvert$ | Equivalent to the axiom of choice | Theorem 6.4 of Chapter 6, Chapter 20 |
| Every surjection has a right inverse | Equivalent to the axiom of choice | Theorem 6.3 of Chapter 6 |

## Lean formalization

All nine theorems of this section have formal proofs in Lean. Cantor's theorem and the Cantor–Bernstein theorem are in the library `ACStrict`, which depends only on the Lean core. The other seven are in the library `AC`, which is built on Mathlib.

**How the statements are written.** In `AC`, sets are written as types. `X ≃ Y` is a bijection from `X` to `Y` together with its inverse function, and `X ↪ Y` is an injection from `X` to `Y`. `Nonempty (X ≃ Y)` says that such a bijection exists, that is, $X\approx Y$, and `Nonempty (X ↪ Y)` says $|X|\le|Y|$. The natural number $n=\{0,\dots,n-1\}$ is written `Fin n`, and $S(n)$ is written `Fin (n + 1)`. Mathlib defines `Finite X` as `X` being equinumerous with some `Fin n`, which is precisely Definition 0.5.2, and an infinite set is written `¬ Finite X`. Mathlib defines `Countable` as the existence of an injection into `ℕ`, which is one of the formulations in Theorem 0.5.5. So Definition 0.5.3 is written separately as `AC.Sec05.IsCountable X`, that is, `Finite X ∨ Nonempty (X ≃ ℕ)`. The $X=\varnothing$ of Theorem 0.5.5 is written `IsEmpty X`. The $X\subseteq Y$ in item 3 of Theorem 0.5.1 and the sets $A_n$ in Theorem 0.5.6 are all subsets of a single type `α`, and `⋃ n, A n` is their union. The family of injections is a function `f`, and `f n` is an injection from $A_n$ to `ℕ`:

```lean
theorem isCountable_iUnion {α : Type u} (A : ℕ → Set α) (f : ∀ n, A n → ℕ)
    (hf : ∀ n, Function.Injective (f n)) : IsCountable (⋃ n, A n)
```

Definition 0.5.4 is `AC.Sec05.ContinuumHypothesis`, in which `X` ranges over the lowest level `Type`. Every set with $|X|\le|\mathbb{R}|$ is equinumerous with a subset of $\mathbb{R}$, so nothing is lost by writing it this way.

**Which proofs follow the text.** Theorems 0.5.1, 0.5.2, 0.5.3, 0.5.5, and 0.5.6 follow the arguments of the text. The pigeonhole principle is proved by induction on $n$. At the $j$ that $f$ sends to $n$, the induction step changes the value to $f(S(n))$, and elsewhere it agrees with $f$. This is the $f\circ\tau$ of the text. The $f\cup\{(n,x)\}$ in the induction step of Theorem 0.5.3 is Mathlib's `Fin.Embedding.snoc`. Theorem 0.5.6 uses the $J$ of Example 0.5.2: `AC.Sec05.J_injective` proves that it is an injection by the comparison in the example, and $k(x)$ takes the least index by `Nat.find`. Theorem 0.5.4 cites Mathlib's `Nat.Subtype.orderIsoOfNat`, whose construction is the same as the text's. Term $0$ is the least element, and the next term is the least of the elements larger than the previous term. Theorem 0.5.9 cites Mathlib's `Cardinal.mk_real`. From it and `Cardinal.two_power_aleph0` it follows that the cardinal of $\mathbb{R}$ (Chapter 5) equals $2^{\aleph_0}$, and `Cardinal.mk_set` turns this into $\mathbb{R}\approx\mathcal{P}(\mathbb{N})$. The set $\{0,1\}^{\mathbb{N}}$ is written `ℕ → Fin 2`. That $\mathbb{R}$ is uncountable is derived from this as in the text. Otherwise, by Theorem 0.5.5, there would be a surjection from $\mathbb{N}$ to $\mathcal{P}(\mathbb{N})$, contradicting Cantor's theorem in Mathlib, `Function.cantor_surjective`. Mathlib's real numbers are equivalence classes of Cauchy sequences of rational numbers (Section 0.6), not the cuts of Definition 0.4.3, so the half $|\mathbb{R}|\le|\mathcal{P}(\mathbb{N})|$ goes through sequences of rational numbers. Here Mathlib takes, for each real number, a representative sequence from its equivalence class (`Cardinal.mk_quotient_le`). This is a selection from infinitely many equivalence classes, and the proof in the text has no such step. The injection in the other direction sends a binary sequence $u$ to $\sum_n u(n)3^{-n}$, the same ternary idea as $s_A$.

**The two strictly checked theorems.** In `ACStrict`, `X` and `Y` are still types, and their subsets are written as predicates. The power set $\mathcal{P}(X)$ is written as the type of predicates `X → Prop`, and $\{x\}$ is `fun y => y = x`. Functions are written as graphs, as in Chapter 1: `F x S` reads $f(x)=S$, and `IsGraph F` says that for each `x` there is exactly one `S` with `F x S`. `ACStrict.IsInjection F` says that the graph `F` is an injection, and `ACStrict.IsBijection F` that it is a bijection. The types on the two sides may lie in different levels. The statement of item 1 of Theorem 0.5.7 and its report are as follows. The diagonal set is `fun x => ∀ S, F x S → ¬ S x`, and the proof does not use the law of excluded middle (Chapter 30).

```lean
theorem cantor (X : Type u) :
    ¬ ∃ F : X → (X → Prop) → Prop, IsGraph F ∧ ∀ S, ∃ x, F x S

/-- info: 'ACStrict.cantor' does not depend on any axioms -/
#guard_msgs in #print axioms cantor
```

The Cantor–Bernstein theorem is proved as in the text. $C_n$ is written, by recursion on $n$, as the predicate `ACStrict.cbStage`, and the graph of $h$ is "$x\in C$ and $f(x)=y$, or $x\notin C$ and $g(y)=x$". The law of excluded middle is the hypothesis `em`, and it is used for two things. One is deciding for $x$ whether $x\in C$ holds, which happens once in showing that $h$ is the graph of a function and once in showing that $h$ is a surjection. The other is obtaining $x\in g[Y]$ from $x\notin C_0$.

```lean
theorem cantor_bernstein (em : ∀ p : Prop, p ∨ ¬p) {X : Type u} {Y : Type v}
    (hXY : ∃ F : X → Y → Prop, IsInjection F) (hYX : ∃ G : Y → X → Prop, IsInjection G) :
    ∃ H : X → Y → Prop, IsBijection H
```

**Axiom reports.** The axiom report lists the axioms of Lean that a proof uses directly or indirectly; how to read it is explained in the section "Lean formalization" of Chapter 1. The three strictly checked declarations depend on no axioms, so their proofs do not use Lean's built-in axiom of choice, `Classical.choice`. In `AC`, the reports of Theorems 0.5.1 and 0.5.2 do not contain it either; they contain at most `propext` and `Quot.sound`, which concern extensionality. The reports of the other rows contain `Classical.choice`, because most of the Mathlib theorems that the proofs cite, and most of the automated reasoning they use, pass through it. A few steps also use it directly. For example, in Theorem 0.5.5, where a surjection is built from an injection, `Function.invFun` uses it to take a preimage, whereas in the text the preimage is unique. These reports do not check that a theorem is provable in ZF. For example, the Lean proof of Theorem 0.5.3 follows the text with an induction on $n$ and does not pass through an injection from $\mathbb{N}$ to $X$. This can be seen only by reading the proof itself; the report cannot show it. The label [ZF] rests on the proof in the text.

| Text | Lean declaration | File | Axiom report |
| --- | --- | --- | --- |
| Theorem 0.5.1(1) | `AC.Sec05.equinumerous_refl_symm_trans` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | `Quot.sound` |
| Theorem 0.5.1(2) | `AC.Sec05.embedding_refl_trans` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | no axioms |
| Theorem 0.5.1(3) | `AC.Sec05.embedding_of_subset_of_equiv` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | `Quot.sound` |
| Theorem 0.5.2(1) | `AC.Sec05.pigeonhole` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | `propext` |
| Theorem 0.5.2(2) | `AC.Sec05.eq_of_equiv_fin` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | `propext`, `Quot.sound` |
| Theorem 0.5.2(3) | `AC.Sec05.nat_infinite` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | `propext`, `Quot.sound` |
| Theorem 0.5.3 | `AC.Sec05.embedding_fin_of_infinite` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | has `Classical.choice` |
| Theorem 0.5.4 | `AC.Sec05.finite_or_equiv_nat` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | has `Classical.choice` |
| Theorem 0.5.5(1) | `AC.Sec05.isCountable_iff_embedding`, `AC.Sec05.embedding_iff_surjective` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | has `Classical.choice` |
| Theorem 0.5.5(2) | `AC.Sec05.isCountable_of_embedding`, `AC.Sec05.finite_of_embedding`, `AC.Sec05.isCountable_subset`, `AC.Sec05.finite_subset` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | has `Classical.choice` |
| Theorem 0.5.6 | `AC.Sec05.isCountable_iUnion` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | has `Classical.choice` |
| Theorem 0.5.7(1) | `ACStrict.cantor` | [ACStrict/Cantor.lean](../lean/ACStrict/Cantor.lean) | no axioms |
| Theorem 0.5.7(2) | `ACStrict.cantor_lt` | [ACStrict/Cantor.lean](../lean/ACStrict/Cantor.lean) | no axioms |
| Theorem 0.5.8 | `ACStrict.cantor_bernstein` | [ACStrict/CantorBernstein.lean](../lean/ACStrict/CantorBernstein.lean) | no axioms |
| Theorem 0.5.9 | `AC.Sec05.real_equiv_set_nat`, `AC.Sec05.real_equiv_binary_seq`, `AC.Sec05.real_not_isCountable` | [AC/Sec05.lean](../lean/AC/Sec05.lean) | has `Classical.choice` |

## Bibliographic notes

Where the full proofs are found:

- Equinumerosity, $|X|\le|Y|$, and $|X|<|Y|$: T. Button, *Set Theory: An Open Introduction* (Open Logic Project, Fall 2021 edition), Definition 5.11 and Proposition 5.12 in Section 5.7, and Definition 5.14 and Definition 5.15 in Section 5.8 (the notation there is $A\preceq B$ and $A\prec B$). M. Bays, *B1.2 Set Theory* (lecture notes, University of Oxford, Hilary term 2026), Definition 6.6.
- Definitions of finite and countable sets: Definition 3.57 of F. Nagel, *Set theory and topology, Part I* (arXiv:1306.2934), is the same as in this section. A. Karagila, *Axiomatic Set Theory* (lecture notes, version of November 18, 2025): the finite sets of Definition 4.12 are the same as in this section, and a countable set is defined as one equinumerous with a subset of $\omega$; Definition 6.14 of Bays's lecture notes defines countable as having an injection into $\mathbb{N}$. By Theorem 0.5.5, these definitions are equivalent.
- Theorem 0.5.2: Proposition 9.8 of Button's book proves that a natural number cannot be injected into a proper subset of itself, and the proof in this section is a variant of it; see also Proposition 14.5 of the same book. T. Banakh, *Classical Set Theory: Theory of Sets and Classes* (arXiv:2006.01613, 6th edition, 2026), Lemma 43.1, Theorem 43.5, and Theorem 43.6. Theorem 4.11 of Karagila's lecture notes. Dedekind's definition of 1888: Definition 7.1 of Button's book.
- Theorem 0.5.3: Theorem 43.7 of Banakh's book proves a more general result: for every natural number $n$ and every set $x$, $|n|\le|x|$ or $|x|\le|n|$. That every infinite set has a countably infinite subset requires countable choice and, assuming ZF is consistent, cannot be proved in ZF: Example 16.8 and Theorem 16.9 in Section 16.5 of Button's book, which cite p. 138 of Cohen's book of 1966; Exercise 6.22 of Karagila's lecture notes.
- Theorem 0.5.4 and Theorem 0.5.5: Lemma 3.67 of Nagel's book lists the infinite subsets of $\mathbb{N}$ by the same recursion; Theorem 6.15 and Corollary 6.16 of Bays's lecture notes; Corollary 43.9 of Banakh's book, and item 2 of Proposition 42.7 there, which obtains an injection from a surjection by taking the least preimage. R. Hammack, *Book of Proof* (3rd edition, 2018, Edition 3.4), Theorem 14.8.
- Example 0.5.1 and Example 0.5.2: for the bijection from $\mathbb{N}$ to $\mathbb{Z}$, see Example 5.5 of Button's book; for the countability of $\mathbb{N}\times\mathbb{N}$, see Lemma 6.23 of Bays's lecture notes and Proposition 3.68 of Nagel's book, the latter proving injectivity for another pairing function by the same comparison; for the countability of the rational numbers, see Theorem 14.4 of Hammack's book.
- Theorem 0.5.6 and countable unions: Example 16.10 and Theorem 16.11 of Button's book, which points out that Theorem 16.11 uses countable choice to fix a sequence of surjections, and cites the result of Feferman and Lévy of 1963 to show that this cannot be avoided in ZF; the Remark after Theorem 9.11 of Bays's lecture notes; the Remark after Theorem 7.18 of Karagila's lecture notes, which says that it is consistent with ZF that $\mathbb{R}$ is the union of countably many countable sets. Proposition 43.20 of Banakh's book proves that the union of finitely many countable sets is countable, and Remark 43.21 points out that his axiom system without the axiom of choice does not prove the case of countably many.
- Theorem 0.5.7 and the diagonal argument: Theorem 5.9, Theorem 5.10, and Theorem 5.16 of Button's book; Theorem 14.7 of Hammack's book; Theorem 42.10 and Corollary 42.11 of Banakh's book; Theorem 6.21 of Bays's lecture notes. The bijection given by characteristic functions: Lemma 15.5 of Button's book, Proposition 6.20 of Bays's lecture notes. History: J. Ferreirós, "The Early Development of Set Theory" (*Stanford Encyclopedia of Philosophy*, revised December 2025), sections 1 and 2; Cantor's paper of 1892 is "Über eine elementare Frage der Mannigfaltigkeitslehre", *Jahresbericht der Deutschen Mathematiker-Vereinigung*, vol. 1, pp. 75 to 78.
- Theorem 0.5.8: Theorem 14.10 in Section 14.4 of Hammack's book constructs the bijection with the same set $C$ (written $G$ there). Section 7.5 of Button's book gives Dedekind's proof by closures; Section 14.2 of the same book gives a proof by way of cardinals and points out that it depends on the well-ordering theorem (Well-Ordering in his book), while the proof of Section 7.5 does not. Theorem 42.6 of Banakh's book and Theorem 6.9 of Bays's lecture notes give two other constructions, the latter using Tarski's fixed-point theorem; for the transitivity of $<$, see Corollary 6.10 of Bays's lecture notes. History: the biography of Felix Bernstein by J. J. O'Connor and E. F. Robertson in the MacTutor History of Mathematics Archive; for Dedekind's proof, see also section 2 of Ferreirós's entry.
- Theorem 0.5.9: Theorem 15.7 of Button's book gives the same idea, namely injections in both directions together with the Schröder–Bernstein theorem, and leaves the two injections as Problem 15.3. Theorem 14.11 of Hammack's book writes the two injections with decimal expansions: the injection from $\mathcal{P}(\mathbb{N})$ to $[0,1)$ writes the digit $1$ at the positions that belong to $X$, the same idea as the $s_A$ of this section; this section uses ternary expansions and cuts instead, so as not to use the uniqueness of decimal representations. Exercise 6.24 of Bays's lecture notes.
- The continuum hypothesis: for Cantor's conjecture of 1878, see section 2 of Ferreirós's entry; Section 47 of Banakh's book states it as $|\omega|<|x|<|\mathcal{P}(\omega)|$. The results of Gödel and Cohen: P. Koellner, "The Continuum Hypothesis" (*Stanford Encyclopedia of Philosophy*, 2013), Theorem 1.1 and Theorem 1.2 in Section 1.1; Fact 9.13 of Bays's lecture notes; Section 15.4 of Button's book.
