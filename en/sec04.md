# Section 0.4: The Construction of the Number Systems

When things are counted, the count starts from "none at all", and each thing counted adds one. Figure 0.2.1 of Section 0.2 draws just such a row of sets: the empty set at the far left has no elements, each set further right consists of exactly the sets to its left, and the numbers of elements are zero, one, two, and three in turn. Read them as 0, 1, 2, 3; then the number 3 is a set with exactly three elements. Other numbers can also be built from sets. A profit or loss in an account can be recorded as a pair of numbers, "how much came in, how much went out"; a fraction can be recorded as a pair of numbers, "numerator, denominator"; a number such as the square root of $2$, which cannot be written as a fraction, can be determined by all the fractions smaller than it; a point of the plane is determined by its two coordinates.

Following this idea, this section constructs in turn the natural numbers, the integers, the rational numbers, the real numbers, and the complex numbers, and says which set each number is and how their operations and their order are defined. It uses only the axioms of Section 0.2 and the ordered pairs, functions, equivalence relations, and orders of Section 0.3. At the end it explains that none of these constructions uses the axiom of choice stated in Chapter 1.

## The set of natural numbers and the principle of induction

Section 0.2 calls the set $x\cup\{x\}$ the successor of $x$; this section writes it $S(x)=x\cup\{x\}$. A set that contains $\varnothing$ and contains $S(x)$ whenever it contains $x$ is an inductive set, and the axiom of infinity says that there is at least one inductive set. Define
$$
0=\varnothing,\qquad 1=S(0)=\{0\},\qquad 2=S(1)=\{0,1\},\qquad 3=S(2)=\{0,1,2\}.
$$
These are the four sets of Figure 0.2.1 and Example 0.2.8. Continuing in the same way, $4=S(3)$, $5=S(4)$, ..., each number is the successor of the one before it, and these sets are written in decimal digits as usual. Every inductive set contains all the sets obtained from $\varnothing$ by taking successors step by step, but the axiom of infinity does not say that an inductive set contains only these sets. The set that consists of these sets and has no other elements is the smallest inductive set, and the following theorem provides it.

::: {.theorem label="Theorem 0.4.1" title="The smallest inductive set [ZF]"}
There is exactly one set $N$ that is an inductive set and is a subset of every inductive set.
:::

::: {.proof}
By the axiom of infinity, take an inductive set $I$. "$J$ is an inductive set" can be written as the formula $\varnothing\in J\wedge\forall y\in J\,(y\cup\{y\}\in J)$, where the notation is translated back, as Section 0.2 explains, into a form that contains only $\in$. Applying the separation schema to $I$ gives the set
$$
N=\{x\in I:\text{for every inductive set }J\text{, }x\in J\}.
$$
By definition, the elements of $N$ belong to every inductive set, so $N$ is a subset of every inductive set. $\varnothing$ belongs to every inductive set, so $\varnothing\in N$. Let $x\in N$ and let $J$ be an inductive set. Then $x\in J$, hence $S(x)\in J$; in particular $S(x)\in I$, so $S(x)\in N$. Therefore $N$ is an inductive set. If $N'$ also has these two properties, then $N\subseteq N'$ and $N'\subseteq N$, and by the axiom of extensionality, $N=N'$.
:::

This set is denoted $\mathbb{N}$, and its elements are called **natural numbers**. The natural numbers here include $0$, in agreement with Section 0.3. The $I$ in the proof is an arbitrary inductive set; by uniqueness, $\mathbb{N}$ does not depend on which $I$ is taken. Since there is exactly one such set, $\mathbb{N}$ can be added to the language as a constant symbol by Definition 0.1.10, like the notation of Section 0.2.

In a row of dominoes, as long as the first one falls and each one that falls knocks over the next, the whole row falls. The following theorem is the version of this for the natural numbers.

::: {.theorem label="Theorem 0.4.2" title="Principle of induction [ZF]"}
1. Suppose that $A\subseteq\mathbb{N}$, $0\in A$, and $S(n)\in A$ for every $n\in A$. Then $A=\mathbb{N}$.
2. Let $\varphi(x,p_1,\dots,p_k)$ be a formula and let $p_1,\dots,p_k$ be sets. If $\varphi(0,p_1,\dots,p_k)$ holds, and for every natural number $n$, $\varphi(n,p_1,\dots,p_k)$ implies $\varphi(S(n),p_1,\dots,p_k)$, then $\varphi(n,p_1,\dots,p_k)$ holds for every natural number $n$.
:::

::: {.proof}
(1) By hypothesis, $A$ is an inductive set. By Theorem 0.4.1, $\mathbb{N}\subseteq A$; also $A\subseteq\mathbb{N}$, so $A=\mathbb{N}$.

(2) By the separation schema, $A=\{n\in\mathbb{N}:\varphi(n,p_1,\dots,p_k)\}$ is a set. It satisfies the conditions of (1), so $A=\mathbb{N}$.
:::

This theorem is called the **principle of induction**. Using it to prove that a statement holds for every natural number $n$ is called induction on $n$.

::: {.example label="Example 0.4.1" title="Every number other than 0 is a successor"}
Let $A$ consist of $0$ and the natural numbers of the form $S(m)$ with $m\in\mathbb{N}$; by the separation schema it is a subset of $\mathbb{N}$. $0\in A$; if $n\in A$, then $S(n)$ is the successor of the natural number $n$, so $S(n)\in A$. By Theorem 0.4.2, $A=\mathbb{N}$: every natural number other than $0$ is the successor of some natural number. On the other hand, $S(x)$ contains $x$ and is not empty, so $0$ is not the successor of any set.
:::

## The order of the natural numbers

In Figure 0.2.1, an arrow from one point to another means that the first belongs to the second, and the elements of each point are exactly the points to its left. When the four points are read as $0$, $1$, $2$, $3$, "$m$ is to the left of $n$" and "$m$ belongs to $n$" say the same thing, namely that $m$ is smaller than $n$. Example 0.1.5 also interprets the less-than relation of the natural numbers as membership. The following theorem shows that on the set of all natural numbers, membership is exactly such an ordering.

::: {.theorem label="Theorem 0.4.3" title="The order of the natural numbers [ZF]"}
Let $m,n,k\in\mathbb{N}$.

1. Every element of $n$ is a natural number and is a subset of $n$.
2. If $m\in n$ and $n\in k$, then $m\in k$.
3. Exactly one of $m\in n$, $m=n$, $n\in m$ holds.
4. There is no natural number $j$ with $n\in j$ and $j\in S(n)$.
:::

**Proof idea.** Item 1 is proved by induction on $n$: $0$ has no elements; the elements of $S(n)$ are the elements of $n$ and $n$ itself. By the induction hypothesis, the elements of $n$ are natural numbers and subsets of $n$, hence subsets of $S(n)$; $n$ itself is a natural number because the induction runs over $\mathbb{N}$, and $n\subseteq S(n)$ follows directly from $S(n)=n\cup\{n\}$. Item 2 follows from item 1, because $n\in k$ implies $n\subseteq k$. The "at most one" of item 3 uses the axiom of regularity: if $m=n$ holds together with $m\in n$ or with $n\in m$, either case gives $n\in n$, which contradicts Theorem 0.2.3; $m\in n$ and $n\in m$ holding together would be two sets belonging to each other, which Section 0.2 rules out. The "at least one" is proved by induction on $m$. The base case $m=0$ needs the fact that $0\in n$ when $n\neq 0$, which is proved by induction on $n$. The difficulty lies in the induction step: suppose the conclusion holds for $m$ and every $n$; when $n\in m$ or $n=m$, $n\in S(m)$; when $m\in n$, another result proved by induction on $n$ is needed, namely that $m\in n$ implies $S(m)\in S(n)$, that is, $S(m)=n$ or $S(m)\in n$. Item 4: $j\in S(n)$ means $j\in n$ or $j=n$, and together with $n\in j$ these give, respectively, two sets belonging to each other and $n\in n$. For the source of the full proof, see the bibliographic notes.

For natural numbers $m$, $n$, define $m<n$ if and only if $m\in n$, and $m\le n$ if and only if $m<n$ or $m=n$. By Theorem 0.2.3, there is no natural number $n$ with $n<n$; by items 2 and 3 of Theorem 0.4.3, $<$ is a strict linear order on $\mathbb{N}$, so $\le$ is a linear order (Section 0.3). By item 1, each natural number is exactly the set of the natural numbers smaller than it, $n=\{m\in\mathbb{N}:m<n\}$; for example, $3=\{0,1,2\}$. By the definition of the successor, $n\in S(n)$, that is, $n<S(n)$; by item 4, no natural number lies between the two, so $S(n)$ is the number immediately after $n$. $m\le n$ can also be stated as $m\subseteq n$: by item 1, $m\in n$ implies $m\subseteq n$; conversely, suppose $m\subseteq n$; if $n\in m$, then $n\in n$, which contradicts Theorem 0.2.3, so by item 3 only $m\in n$ or $m=n$ remains. The real numbers below are also ordered by inclusion.

::: {.theorem label="Theorem 0.4.4" title="The set of natural numbers is well-ordered [ZF]"}
$(\mathbb{N},\le)$ is a well-ordered set: every nonempty subset of $\mathbb{N}$ has a least element.
:::

::: {.proof}
It was shown above, from Theorem 0.4.3, that $\le$ is a linear order. Let $A\subseteq\mathbb{N}$ be nonempty. By the axiom of regularity, $A$ has an element $m$ that has no element in common with $A$. Let $n\in A$. By item 3 of Theorem 0.4.3, one of $n\in m$, $n=m$, $m\in n$ holds. $n\in m$ is impossible, since otherwise $n$ would be a common element of $m$ and $A$. So $n=m$ or $m\in n$, that is, $m\le n$. Therefore $m$ is the least element of $A$.
:::

::: {.example label="Example 0.4.2" title="The least element is the element the axiom of regularity gives"}
Take the three sets of Example 1.3 of Chapter 1: $A_1=\{3,5,8\}$, the set $A_2$ of all even numbers, and $A_3=\{n\in\mathbb{N}:n\ge 6\}$. An even number is the product of $2$ and some natural number; multiplication is defined below under the heading "The recursion theorem and arithmetic", and here only the fact that $0=2\cdot 0$ is even is used. $3=\{0,1,2\}$ has no element in common with $A_1$, while $3<5$ and $3<8$, that is, $5$ and $8$ both contain $3$; so the element given by the axiom of regularity can only be $3$, and it is the least element of $A_1$. $0=\varnothing$ has no element in common with any set, so the least element of $A_2$ is $0$, the fact mentioned in Example 0.3.6. $6=\{0,1,\dots,5\}$ has no element in common with $A_3$, and the least element of $A_3$ is $6$.
:::

By Theorem 0.4.4, "take the least element" gives a definite element of every nonempty subset of $\mathbb{N}$. Theorem 1.2 of Chapter 1 uses this rule to take elements from arbitrarily many such subsets at once, without the axiom of choice.

## The recursion theorem and arithmetic

Starting from $1$ and multiplying by $2$ at each step gives $1,2,4,8,\dots$. The starting point and the rule for each step determine the whole sequence. The following theorem says that a sequence determined in this way is a function with domain $\mathbb{N}$.

::: {.theorem label="Theorem 0.4.5" title="Recursion theorem [ZF]"}
Let $A$ be a set, $a\in A$, and $g\colon A\to A$. Then there is exactly one function $f\colon\mathbb{N}\to A$ such that $f(0)=a$ and $f(S(n))=g(f(n))$ for every natural number $n$.
:::

This theorem is called the **recursion theorem**.

**Proof idea.** Uniqueness follows from the principle of induction: if $f$ and $f'$ both satisfy the conditions, then the set of natural numbers $n$ with $f(n)=f'(n)$ contains $0$ and contains $S(n)$ whenever it contains $n$, so it is $\mathbb{N}$. The proof of existence has three steps. First, a function $h$ from $S(p)=\{0,1,\dots,p\}$ to $A$ is called an approximation of length $S(p)$ if $h(0)=a$ and $h(S(k))=g(h(k))$ for every $k<p$. By induction on $p$, there is an approximation of every length: $\{(0,a)\}$ is an approximation of length $S(0)$; adding the ordered pair $(S(p),g(h(p)))$ to an approximation $h$ of length $S(p)$ gives an approximation of length $S(S(p))$; $S(p)$ does not belong to itself (Theorem 0.2.3), so it is not in the domain $S(p)$ of $h$, and the enlarged set is still a function. Second, by induction on the argument, two approximations take the same values on their common domain. Third, let $f$ consist of the ordered pairs $(n,y)\in\mathbb{N}\times A$ that satisfy the following condition: there is an approximation $h$ such that $n$ belongs to the domain of $h$ and $h(n)=y$. The approximations are all subsets of $\mathbb{N}\times A$, the condition above can be written as a formula, and $f$ is separated from $\mathbb{N}\times A$ by the separation schema. By the first two steps, $f$ is a function with domain $\mathbb{N}$ and satisfies the two equations. The difficulty lies in the third step: $f$ is not pieced together one value at a time, but is a set separated out all at once by a single formula. The first step says only that an approximation of each length exists, the third step does not fix any particular one of them, and the second step guarantees that they give the same values. For the source of the full proof, see the bibliographic notes.

The recursion theorem requires that the value at each step be determined by the given function $g$. If at each step it is known only that a suitable next element exists, and no such $g$ specifies which one to take, the recursion theorem does not apply. The principle asserting that the required function still exists in this situation is called the axiom of dependent choice, and Chapter 7 treats it. This is exactly the situation met in Chapter 1, Section 1.2, in the attempt to extend finite choice to the infinite.

Addition and multiplication are defined by the recursion theorem. Fix a natural number $m$. Taking $A=\mathbb{N}$, $a=m$, $g=S$ gives the function $n\mapsto m+n$; taking next $a=0$ and $g$ to be $x\mapsto x+m$ gives the function $n\mapsto m\cdot n$. They satisfy
$$
m+0=m,\qquad m+S(n)=S(m+n),\qquad m\cdot 0=0,\qquad m\cdot S(n)=m\cdot n+m.
$$
$m+n$ is called the sum of $m$ and $n$, and $m\cdot n$ is called their product, also written $mn$. As a set, addition is a subset of $(\mathbb{N}\times\mathbb{N})\times\mathbb{N}$: it consists of the elements $((m,n),k)$ that satisfy the following condition: there is a function $h\colon\mathbb{N}\to\mathbb{N}$ with $h(0)=m$, with $h(S(j))=S(h(j))$ for every natural number $j$, and with $h(n)=k$. By the separation schema it is a set, and likewise for multiplication.

By induction on the natural numbers, the familiar laws of arithmetic can be proved one by one: addition and multiplication are commutative and associative, and multiplication distributes over addition; when $m<n$, $m+p<n+p$, and when moreover $p\neq 0$, $mp<np$; when $m<n$, there is a natural number $p$ with $m+p=n$. From the two facts "$m+p<n+p$ when $m<n$" and "$mp<np$ when $p\neq 0$", together with item 3 of Theorem 0.4.3, $m+p=n+p$ implies $m=n$, and when $p\neq 0$, $mp=np$ implies $m=n$; these are the cancellation laws of addition and multiplication.

::: {.example label="Example 0.4.3" title="Computing from the definitions"}
By definition, $m+1=m+S(0)=S(m+0)=S(m)$, so the successor $S(m)$ is just $m+1$. Hence
$$
2+2=2+S(1)=S(2+1)=S(3)=4.
$$
Also $0+1=S(0+0)=S(0)=1$ and $0+2=S(0+1)=S(1)=2$, so $2\cdot 1=2\cdot 0+2=0+2=2$ and $2\cdot 2=2\cdot 1+2=2+2=4$.

The sequence $1,2,4,8,\dots$ before Theorem 0.4.5 is the function $f$ that the recursion theorem gives for $A=\mathbb{N}$, $a=1$, $g\colon x\mapsto 2\cdot x$: $f(1)=2\cdot 1=2$, $f(2)=2\cdot 2=4$.
:::

## Integers

In bookkeeping, an income of 5 yuan and an expense of 3 yuan give a surplus of 2 yuan; an income of 1 yuan and an expense of 4 yuan give a loss of 3 yuan, that is, $-3$. A pair of natural numbers "income $a$, expense $b$" represents $a-b$. An income of 6 yuan with an expense of 4 yuan gives the same result as an income of 5 yuan with an expense of 3 yuan. In the natural numbers, $a-b=c-d$ need not be expressible, but it can be written as $a+d=c+b$. Figure 0.4.1 draws the ordered pairs of natural numbers as lattice points and joins the ordered pairs with the same result by a diagonal line.

![Figure 0.4.1 The ordered pairs of natural numbers are drawn as lattice points, with the first component on the horizontal axis and the second component on the vertical axis; the figure shows the part where both components are at most 6. Where the first component minus the second lies between -3 and 3, the points with the same difference are joined by a teal diagonal line; all the points on one line form an equivalence class, that is, an integer, and one end of the line is labeled with the integer it represents; the remaining points are drawn as small black dots. The line through the origin is 0; the lines below it to the right are 1, 2, 3 in turn, and those above it to the left are -1, -2, -3. The marked points (5,3) and (2,0) lie on line 2, and (1,4) and (0,3) lie on line -3.](../figures/en/svg/sec04-integers.svg)

::: {.definition label="Definition 0.4.1" title="Integers"}
On $\mathbb{N}\times\mathbb{N}$, define $(a,b)\sim(c,d)$ if and only if $a+d=c+b$. The elements of the quotient set
$$
\mathbb{Z}=(\mathbb{N}\times\mathbb{N})/{\sim}
$$
are called **integers**.
:::

$\sim$ is an equivalence relation: reflexivity and symmetry follow directly from the definition; if $a+d=c+b$ and $c+f=e+d$, adding the two equations gives $(a+f)+(c+d)=(e+b)+(c+d)$, and by the cancellation law of addition, $a+f=e+b$. The integer $[(a,b)]$ stands for $a-b$. The operations and the order are defined by
$$
[(a,b)]+[(c,d)]=[(a+c,b+d)],\qquad [(a,b)]\cdot[(c,d)]=[(ac+bd,ad+bc)],
$$
$$
-[(a,b)]=[(b,a)],\qquad [(a,b)]\le[(c,d)]\text{ if and only if }a+d\le c+b.
$$

These equations are written in terms of representatives. They define operations because the result does not depend on which representatives are taken. Take addition as an example: suppose $(a,b)\sim(a',b')$ and $(c,d)\sim(c',d')$, that is, $a+b'=a'+b$ and $c+d'=c'+d$. Adding the two equations gives $(a+c)+(b'+d')=(a'+c')+(b+d)$, that is, $(a+c,b+d)\sim(a'+c',b'+d')$. So addition, as a set, is
$$
\{((X,Y),Z)\in(\mathbb{Z}\times\mathbb{Z})\times\mathbb{Z}:\text{there are }(a,b)\in X\text{ and }(c,d)\in Y\text{ with }(a+c,b+d)\in Z\},
$$
obtained by the separation schema, and the independence from representatives guarantees that each $(X,Y)$ corresponds to exactly one $Z$. The condition says only that there "are" such representatives; it does not fix one for each equivalence class. Each equivalence class that is an integer does in fact have a representative determined by a rule, namely the $(p,0)$ or $(0,p)$ described below, but defining the operations does not need even such a rule. As Section 0.3 said, many uses of the axiom of choice consist in taking a representative from each equivalence class; defining the operations does not require this. Multiplication, negatives, and the order are all defined in this way.

The natural number $n$ is identified with the integer $[(n,0)]$. For $(a,b)\in\mathbb{N}\times\mathbb{N}$: when $b\le a$, there is a natural number $p$ with $b+p=a$, and then $(a,b)\sim(p,0)$; when $a<b$, there is a $p$ with $a+p=b$, and then $(a,b)\sim(0,p)$. So every integer is some natural number $p$ or its negative $-p$. As sets, the integer $0$ is $\{(n,n):n\in\mathbb{N}\}$ and the integer $-1$ is $\{(n,n+1):n\in\mathbb{N}\}$, that is, the line through the origin in Figure 0.4.1 and the adjacent line above it to the left.

The operations and the order of the integers have the familiar properties: addition and multiplication satisfy the commutative, associative, and distributive laws, and $x+(-x)=0$; when $d\neq 0$, $xd=yd$ implies $x=y$; $\le$ is a linear order on $\mathbb{Z}$, $x\le y$ implies $x+z\le y+z$, and $x\le y$ together with $0\le z$ implies $xz\le yz$. All these properties can be verified one by one from the definitions and the laws of arithmetic of the natural numbers; the verification is routine and is omitted here.

::: {.example label="Example 0.4.4" title="Representatives do not affect the result"}
$[(5,3)]$ and $[(2,0)]$ are the same integer, because $5+0=2+3$; $[(1,4)]$ and $[(0,3)]$ are also the same. With the first representative of each, the sum is $[(6,7)]$; with the second, it is $[(2,3)]$. $6+3=2+7$, so the two are the same, both equal to $[(0,1)]$, that is, $-1$. $-1\le 2$, because the condition $0+0\le 2+1$ for $[(0,1)]\le[(2,0)]$ holds. The product is $[(2,0)]\cdot[(0,3)]=[(2\cdot 0+0\cdot 3,\,2\cdot 3+0\cdot 0)]=[(0,6)]$, that is, $2\cdot(-3)=-6$.
:::

An integer $x$ **divides** an integer $y$ if there is an integer $k$ with $y=kx$; this is written $x\mid y$, and one also says that $y$ is divisible by $x$. Examples 0.3.4 and 0.3.6 of Section 0.3 use exactly this relation.

::: {.example label="Example 0.4.5" title="Divisibility"}
$3\mid -6$, because $-6=(-2)\cdot 3$. $6$ does not divide $9$: every integer $k$ satisfies $k\le 1$ or $k\ge 2$, because when $k>1$, $k$ is a natural number, and by item 4 of Theorem 0.4.3 there is no natural number between $1$ and $S(1)=2$; when $k\le 1$, $6k\le 6$, and when $k\ge 2$, $6k\ge 12$. $0=0\cdot x$, so every integer divides $0$; $y=k\cdot 0$ implies $y=0$, so $0$ divides only $0$.
:::

## Rational numbers

Cutting a cake into two equal pieces and taking one gives as much as cutting it into four equal pieces and taking two. A fraction can be recorded as a pair of integers (numerator, denominator) whose denominator is not $0$. $(1,2)$ and $(2,4)$ represent the same number, because $1\cdot 4=2\cdot 2$.

::: {.definition label="Definition 0.4.2" title="Rational numbers"}
On $\mathbb{Z}\times(\mathbb{Z}\setminus\{0\})$, define $(a,b)\sim(c,d)$ if and only if $ad=cb$. The elements of the quotient set
$$
\mathbb{Q}=\bigl(\mathbb{Z}\times(\mathbb{Z}\setminus\{0\})\bigr)/{\sim}
$$
are called **rational numbers**. The equivalence class $[(a,b)]$ is written $a/b$.
:::

One can verify that this is an equivalence relation; transitivity uses the cancellation law of integer multiplication: when $d\neq 0$, $xd=yd$ implies $x=y$. The operations are defined by
$$
a/b+c/d=(ad+cb)/(bd),\qquad (a/b)\cdot(c/d)=(ac)/(bd).
$$
Since $(a,b)\sim(-a,-b)$, every rational number has a representative with a positive denominator; for positive $b$, $d$, define $a/b\le c/d$ if and only if $ad\le cb$. As for the integers, the result does not depend on which representatives are taken, and the operations and the order are defined by "there are representatives such that ...". The integer $k$ is identified with the rational number $k/1$. When $a\neq 0$, $(a/b)\cdot(b/a)=(ab)/(ba)=1$, so nonzero rational numbers have reciprocals. As for the integers, addition and multiplication on $\mathbb{Q}$ satisfy the commutative, associative, and distributive laws, and every rational number has a negative; $\le$ is a linear order on $\mathbb{Q}$, and again $x\le y$ implies $x+z\le y+z$, and $x\le y$ together with $0\le z$ implies $xz\le yz$. These properties are likewise verified one by one from the definitions and are omitted here. As a set, the rational number $1/2$ is $\{(k,2k):k\in\mathbb{Z},\ k\neq 0\}$, because $(a,b)\sim(1,2)$ if and only if $b=2a$.

::: {.example label="Example 0.4.6" title="Arithmetic with fractions"}
$1/2=2/4$, because $1\cdot 4=2\cdot 2$. $1/2+1/3=(1\cdot 3+1\cdot 2)/(2\cdot 3)=5/6$. With the representative $2/4$ instead, one gets $2/4+1/3=(2\cdot 3+1\cdot 4)/(4\cdot 3)=10/12$, and $10\cdot 6=5\cdot 12$, so $10/12=5/6$ and the result is unchanged. $1/3\le 1/2$, because $1\cdot 2\le 1\cdot 3$.
:::

## Real numbers

Between any two rational numbers there is another rational number, yet no rational number has square equal to $2$. Split the rational numbers into a left part and a right part: the negative numbers and the numbers with square less than $2$ go on the left, and the rest on the right. The left part has no largest number, the right part has no smallest number, and there is no rational number at the cut. The position on the number line of the number whose square is $2$ is determined by this left part. One construction of the real numbers uses such left parts to represent real numbers. Figure 0.4.2 draws two such left parts.

![Figure 0.4.2 Two left parts on the rational number line, each drawn as a solid teal line coming in from the left end. The upper one consists of the rational numbers less than 1 and stops at 1; 1 itself is not in it, and a short vertical stroke is drawn where it stops. The lower one consists of the negative rational numbers and the rational numbers with square less than 2; there is no rational number where it stops, and only a gap is drawn there. The three rows below it magnify in turn the stretches near the stopping point from 1.4 to 1.5, from 1.41 to 1.42, and from 1.414 to 1.415: the left ends 1.4, 1.41, 1.414 of the stretches are in it, and the right ends 1.5, 1.42, 1.415 are not. The teal parts of the two lines and of the three magnified rows have no rightmost point.](../figures/en/svg/sec04-cuts.svg)

::: {.definition label="Definition 0.4.3" title="Real numbers"}
A subset $x$ of $\mathbb{Q}$ is called a **Dedekind cut**, or a cut for short, if it satisfies the following three conditions:

1. $x\neq\varnothing$ and $x\neq\mathbb{Q}$;
2. if $q\in x$, $p\in\mathbb{Q}$, and $p<q$, then $p\in x$;
3. $x$ has no greatest element.

The set of all Dedekind cuts is denoted $\mathbb{R}$, and its elements are called **real numbers**. For real numbers $x$, $y$, define $x\le y$ if and only if $x\subseteq y$.
:::

$\mathbb{R}$ is separated from $\mathcal{P}(\mathbb{Q})$ by the separation schema. The rational number $r$ corresponds to the real number $\{q\in\mathbb{Q}:q<r\}$, which has no greatest element, because when $q<r$, the average of $q$ and $r$ is also less than $r$. For example, the real number $0$ is the set of all negative rational numbers. Condition 3 makes each rational number correspond to only one cut: without it, $\{q\in\mathbb{Q}:q<r\}$ and $\{q\in\mathbb{Q}:q\le r\}$ would be two different sets representing the same position on the number line. Inclusion is a partial order, so $\le$ is a partial order. It is also a linear order: suppose that $x$ is not a subset of $y$, and take $p\in x$ with $p\notin y$. Let $q\in y$. If $p=q$, then $p\in y$; if $p<q$, then by condition 2 also $p\in y$; both cases contradict $p\notin y$. So $q<p$, and by condition 2 again, $q\in x$. Therefore $y\subseteq x$.

The addition of real numbers is $x+y=\{p+q:p\in x,\ q\in y\}$, which is again a cut. The negative of a real number $x$ is $-x=\{p-q:p,q\in\mathbb{Q},\ p<0,\ q\notin x\}$; for example, when $x$ corresponds to the rational number $r$, $-x$ corresponds to $-r$. Multiplication is defined by cases according to sign: when $0\le x$ and $0\le y$, $xy$ consists of all negative rational numbers and the products $pq$ with $0\le p\in x$ and $0\le q\in y$; the other cases are obtained from this one and negatives. $\mathbb{R}$ with these operations satisfies the laws familiar from the rational numbers: addition and multiplication are commutative and associative, multiplication distributes over addition, every real number has a negative, nonzero real numbers have reciprocals, $x\le y$ implies $x+z\le y+z$, and $0\le x$ and $0\le y$ imply $0\le xy$. The operations on rational numbers agree with the operations on the real numbers that correspond to them. The absolute value of a real number $x$ is the larger of $x$ and $-x$, written $|x|$; $|x-y|$ is the distance between $x$ and $y$ on the number line. Vertical bars are also used in Section 0.5 and Chapter 5 to write the size of a set; this book uses $|x|$ for the absolute value only when $x$ is stated to be a real or complex number. These properties can be verified one by one from the definitions; the verification is long but routine throughout, and is omitted here.

::: {.example label="Example 0.4.7" title="The rational numbers with square less than 2"}
Let $c=\{p\in\mathbb{Q}:p<0\text{ or }p^2<2\}$. $0\in c$ and $2\notin c$, so $c$ is nonempty and not equal to $\mathbb{Q}$. Let $q\in c$ and $p<q$: if $p<0$, then $p\in c$; if $0\le p$, then $q>0$, hence $p^2<q^2<2$ and $p\in c$. $c$ has no greatest element: if $p<0$, then $0\in c$ is larger than $p$; if $0\le p$, take $q=(2p+2)/(p+2)$; then
$$
q-p=\frac{2-p^2}{p+2}>0,\qquad 2-q^2=\frac{2(2-p^2)}{(p+2)^2}>0,
$$
so $q\in c$ and $q>p$. Therefore $c$ is a real number, usually written $\sqrt{2}$; with the definition of square roots later in this section, one can verify that it is the square root of $2$.

No rational number has square equal to $2$. Suppose there were such a rational number. It is not $0$; replacing it by its negative if necessary, one can assume that it is positive and write it as $m/n$ with positive integers $m$, $n$; then $m^2=2n^2$. Among all positive integers $n$ for which $m^2=2n^2$ holds for some positive integer $m$, take the smallest (Theorem 0.4.4). For positive integers, a larger square means a larger number, so $n^2<2n^2=m^2<4n^2$ gives $n<m<2n$. Let $m'=2n-m$ and $n'=m-n$; both are positive integers, and $n'<n$. Computing with $m^2=2n^2$: $m'^2=4n^2-4mn+m^2=6n^2-4mn$ and $2n'^2=2m^2-4mn+2n^2=6n^2-4mn$. So $m'^2=2n'^2$ with $n'<n$, which contradicts the minimality of $n$.

$c$ does not correspond to any rational number. Suppose that $c=\{q\in\mathbb{Q}:q<r\}$ with $r\in\mathbb{Q}$. $r$ is not less than $r$, so $r\notin\{q\in\mathbb{Q}:q<r\}=c$, that is, $r\ge 0$ and $r^2\ge 2$. No rational number has square equal to $2$, so $r^2>2$. Take $s=(2r+2)/(r+2)$; the same computation gives $r-s=(r^2-2)/(r+2)>0$ and $s^2-2=2(r^2-2)/(r+2)^2>0$. Then $0<s<r$, so $s\in\{q\in\mathbb{Q}:q<r\}=c$; but $s>0$ and $s^2>2$, so $s\notin c$, a contradiction.

The same computation also shows that in $\mathbb{Q}$, $c$ has the upper bound $2$ but no least upper bound. A rational upper bound $r$ of $c$ is not less than $1$; it does not belong to $c$, since otherwise $c$ would have an element larger than $r$; so $r^2>2$. Then $0<s<r$; a rational number greater than $s$ has square greater than $s^2$, hence greater than $2$, and does not belong to $c$; so $s$ is a smaller upper bound.
:::

Let $A\subseteq\mathbb{R}$. As in Section 0.3, a real number $u$ is called an upper bound of $A$ if $x\le u$ for every $x\in A$. If the set of upper bounds of $A$ has a least element, this least element is called the **supremum** of $A$, written $\sup A$. By Theorem 0.3.4, a least element, if it exists, is unique, so a supremum, if it exists, is unique. Replacing $\le$ by $\ge$ gives lower bounds; if the set of lower bounds has a greatest element, this greatest element is called the infimum of $A$, written $\inf A$. Example 0.4.7 shows that in the rational numbers, a nonempty set with an upper bound need not have a least upper bound. The real numbers have no such gap.

::: {.theorem label="Theorem 0.4.6" title="Existence of suprema [ZF]"}
Suppose that $A\subseteq\mathbb{R}$ is nonempty and has an upper bound. Then $\bigcup A$ is a real number and is the supremum of $A$.
:::

::: {.proof}
The elements of $A$ are all subsets of $\mathbb{Q}$; by the axiom of union, $\bigcup A$ is a set, and it is a subset of $\mathbb{Q}$. The first thing to verify is that it is a cut. $A$ has an element $x$, and $x$ is nonempty, so $\bigcup A$ is nonempty. Let $u$ be an upper bound of $A$. Then every $x\in A$ is a subset of $u$, so $\bigcup A\subseteq u$; $u\neq\mathbb{Q}$, so $\bigcup A\neq\mathbb{Q}$. Let $q\in\bigcup A$ and $p<q$: there is $x\in A$ with $q\in x$, and $x$ is a cut, so $p\in x\subseteq\bigcup A$. Let $p\in\bigcup A$: there is $x\in A$ with $p\in x$; $x$ has no greatest element, so $x$ has an element $q$ that does not satisfy $q\le p$; since $\le$ on $\mathbb{Q}$ is a linear order, $p<q$, and $q\in\bigcup A$; so $\bigcup A$ has no greatest element.

Every $x\in A$ is a subset of $\bigcup A$, so $\bigcup A$ is an upper bound of $A$. It was shown above that $\bigcup A\subseteq u$, that is, $\bigcup A\le u$, for every upper bound $u$ of $A$. So $\bigcup A$ is the least element among the upper bounds.
:::

For example, let $A$ consist of the real numbers $\{q\in\mathbb{Q}:q<p\}$ that correspond to the elements $p$ of $c$; it is separated from $\mathbb{R}$ by the separation schema, it is nonempty, and the real number corresponding to $2$ is an upper bound of it. $c$ has no greatest element, so every element of $c$ is less than some element $p$ of $c$ and therefore belongs to $\bigcup A$; conversely, $q<p\in c$ implies $q\in c$. So $\sup A=\bigcup A=c$.

Another common construction of the real numbers starts from Cauchy sequences of rational numbers (Cauchy sequences and convergence are defined in Section 0.6): these are functions from $\mathbb{N}$ to $\mathbb{Q}$ whose terms come closer and closer to one another the further along they are; two such functions are regarded as equivalent when their difference tends to $0$, and the real numbers are taken to be the equivalence classes. For the source, see the bibliographic notes.

## Intervals

::: {.definition label="Definition 0.4.4" title="Intervals"}
Let $a,b\in\mathbb{R}$.
$$
[a,b]=\{x\in\mathbb{R}:a\le x\le b\},\qquad (a,b)=\{x\in\mathbb{R}:a<x<b\},
$$
$$
[a,b)=\{x\in\mathbb{R}:a\le x<b\},\qquad (a,b]=\{x\in\mathbb{R}:a<x\le b\},
$$
$$
(a,\infty)=\{x\in\mathbb{R}:a<x\},\qquad [a,\infty)=\{x\in\mathbb{R}:a\le x\},
$$
$$
(-\infty,b)=\{x\in\mathbb{R}:x<b\},\qquad (-\infty,b]=\{x\in\mathbb{R}:x\le b\}.
$$
All eight of these sets are called **intervals**. $[a,b]$ is called a **closed interval**, $(a,b)$ an **open interval**, and $[a,b)$ and $(a,b]$ **half-open intervals**. The last four intervals have no right end or no left end, and the $\infty$ and $-\infty$ in them are only symbols, not real numbers.
:::

Intervals are separated from $\mathbb{R}$ by the separation schema, and their elements are cuts. For example, the closed interval $[0,1]$ consists of the cuts $x$ with $\{q\in\mathbb{Q}:q<0\}\subseteq x\subseteq\{q\in\mathbb{Q}:q<1\}$. When $a>b$, the first four intervals are all empty; when $a=b$, $[a,a]=\{a\}$, and the other three of the first four are empty. In Section 0.3 the notation $(a,b)$ denotes an ordered pair; this book uses it for an open interval only where the word "interval" is written out, $(a,\infty)$ and $(-\infty,b)$ are also used only in such places, and everywhere else $(a,b)$ is an ordered pair. Angle brackets also have two readings, both introduced later: where the text speaks of Hilbert spaces or inner products, $\langle x,y\rangle$ is the inner product of Section 0.6; elsewhere, $\langle a_0,\dots,a_{n-1}\rangle$ is the finite sequence of Chapter 14. $\langle G\mid R\rangle$, with a vertical bar in the middle, is a different notation: it denotes the frame of Chapter 33 given by generators and relations.

::: {.example label="Example 0.4.8" title="Least elements of intervals"}
The least element of the closed interval $[0,1]$ is $0$. The open interval $(0,1)$ has no least element: half of each of its elements $x$ also belongs to it and is smaller than $x$. The half-open interval $[0,1)$ has the least element $0$ and no greatest element, because the average of any of its elements and $1$ still belongs to it and is larger. Chapter 1, Section 1.3 uses the fact that the open interval $(0,1)$ has no least element.
:::

## Complex numbers

The real numbers lie along a line, the complex numbers lie in a plane, and a point of the plane is determined by two real coordinates.

::: {.definition label="Definition 0.4.5" title="Complex numbers"}
$\mathbb{C}=\mathbb{R}\times\mathbb{R}$, and its elements are called **complex numbers**. Addition and multiplication are
$$
(a,b)+(c,d)=(a+c,b+d),\qquad (a,b)\cdot(c,d)=(ac-bd,ad+bc).
$$
:::

Here $(a,b)$ is an ordered pair. The real number $a$ is identified with the complex number $(a,0)$: $(a,0)+(b,0)=(a+b,0)$ and $(a,0)\cdot(b,0)=(ab,0)$. Write $i=(0,1)$; then $(a,b)=(a,0)+(b,0)\cdot(0,1)$, which is written $a+bi$. $i\cdot i=(0\cdot 0-1\cdot 1,\,0\cdot 1+1\cdot 0)=(-1,0)$, that is, $i^2=-1$. Addition and multiplication of complex numbers are commutative and associative, and multiplication distributes over addition; when $(a,b)\neq(0,0)$, $(a,b)\cdot\bigl(a/(a^2+b^2),\,-b/(a^2+b^2)\bigr)=(1,0)$, so nonzero complex numbers have reciprocals. All of this is verified one by one from the laws of arithmetic of the real numbers, and is omitted here. The square root $\sqrt{r}$ of a nonnegative real number $r$ is the supremum of the set $\{x\in\mathbb{R}:0\le x,\ x^2\le r\}$; it exists by Theorem 0.4.6, and one can verify that its square equals $r$. The absolute value of a complex number $a+bi$ is $|a+bi|=\sqrt{a^2+b^2}$, also called its modulus; when $b=0$ it is the absolute value of the real number $a$. As a set, $i$ is the ordered pair $(0,1)$, whose two components are the real numbers $0$ and $1$, that is, the cuts $\{q\in\mathbb{Q}:q<0\}$ and $\{q\in\mathbb{Q}:q<1\}$.

::: {.example label="Example 0.4.9" title="Multiplying complex numbers"}
$(1+2i)(3-i)$ is $(1,2)\cdot(3,-1)=(1\cdot 3-2\cdot(-1),\,1\cdot(-1)+2\cdot 3)=(5,5)$, that is, $5+5i$. Expanding in the usual way, $3-i+6i-2i^2=3+5i+2$, and the result is the same.
:::

## These constructions do not use the axiom of choice

Under these constructions, "2" is a different set in each number system: the natural number $2$ is $\{0,1\}$, the integer $2$ is the equivalence class of the ordered pairs equivalent to $(2,0)$, the rational number $2$ is $2/1$, the real number $2$ is the set of rational numbers less than $2$, and the complex number $2$ is the ordered pair $(2,0)$. The functions
$$
n\mapsto[(n,0)],\qquad k\mapsto k/1,\qquad r\mapsto\{q\in\mathbb{Q}:q<r\},\qquad a\mapsto(a,0)
$$
are all injections and preserve addition and multiplication, and the first three also preserve the order; the verification is routine and is omitted here. With them, each number system is identified with a subset of the next, and so one writes $\mathbb{N}\subseteq\mathbb{Z}\subseteq\mathbb{Q}\subseteq\mathbb{R}\subseteq\mathbb{C}$ as usual; this is how the examples of Section 0.3 use these numbers.

The table below lists what each object of this section is as a set, and the axioms it uses. For the axioms that Cartesian products and quotient sets use, see the table of Section 0.3.

| Object | As a set | Axioms used |
| --- | --- | --- |
| $\mathbb{N}$ | subset of an inductive set | axiom of infinity, separation schema |
| Addition and multiplication of natural numbers | subset of $(\mathbb{N}\times\mathbb{N})\times\mathbb{N}$ | separation schema |
| $\mathbb{Z}$ | subset of $\mathcal{P}(\mathbb{N}\times\mathbb{N})$ | power set axiom, separation schema |
| $\mathbb{Q}$ | subset of $\mathcal{P}(\mathbb{Z}\times(\mathbb{Z}\setminus\{0\}))$ | power set axiom, separation schema |
| $\mathbb{R}$ | subset of $\mathcal{P}(\mathbb{Q})$ | power set axiom, separation schema |
| $\sup A$ | $\bigcup A$ | axiom of union |
| Intervals | subsets of $\mathbb{R}$ | separation schema |
| $\mathbb{C}$ | $\mathbb{R}\times\mathbb{R}$ | axiom of pairing, axiom of union, power set axiom, separation schema |
| Operations and orders of the number systems | subsets of the corresponding Cartesian products | separation schema |

Every set of this section, together with the operations and orders on it, is obtained from the axioms of Section 0.2 in the way this section has written out. The axioms used are the axiom of extensionality, the empty set axiom, the axiom of pairing, the axiom of union, the power set axiom, the axiom of infinity, and the separation schema; the axiom of choice is not used. The proofs of the six theorems do not use the axiom of choice either; the proofs of Theorem 0.4.3 and Theorem 0.4.4 also use the axiom of regularity, and Theorem 0.2.3, which the proof idea of Theorem 0.4.5 cites, is also obtained from the axiom of regularity. Two places look as if they required infinitely many selections, but in fact they do not. In defining the operations on the integers and the rational numbers, the condition says only "there are representatives such that ...", and does not fix a representative for each equivalence class. In the proof of the recursion theorem, the approximation of each length is only known to exist, yet $f$ is separated out all at once by a single formula. The proof of Theorem 0.4.1 takes one inductive set; this is the existential elimination that Chapter 1 speaks of, used only once, and the result does not depend on which set is taken.

This does not mean that every statement about the real numbers avoids the axiom of choice. Chapter 1, Section 1.3 explains that, assuming that ZF is consistent, ZF cannot prove that the family of sets consisting of all nonempty subsets of $\mathbb{R}$ has a choice function. Other statements need only weaker choice principles; Chapters 7 and 22 discuss these cases. For example, "$\mathbb{R}$ is not a union of countably many countable sets" can be proved from the axiom of countable choice of Chapter 7: with it, a union of countably many countable sets is countable (Theorem 2.1 of Chapter 2), while $\mathbb{R}$ is uncountable (Section 0.5, where countable sets are also defined). Assuming that ZF is consistent, this statement cannot be proved in ZF (Chapter 19, Section 19.4).

## Lean formalization

All six theorems of this section have Lean proofs. As in Section 0.2, the declarations are built on Foundation, the library of mathematical logic; each declaration says that Foundation's theory `𝗭𝗙` proves a sentence of the language of set theory, and this sentence is the statement in the text, with a difference, explained below, only for Theorem 0.4.6. For the differences in formulation between `𝗭𝗙` and Definition 0.2.1, see the section "Lean formalization" of Section 0.2. The two items of Theorem 0.4.2 and the four items of Theorem 0.4.3 each have their own declaration. Like Theorem 0.2.1, item 2 of Theorem 0.4.2 gives one sentence for each formula `φ`: the other free variables of `φ` are the parameters $p_1,\dots,p_k$, and `.univCl` puts universal quantifiers over them at the very front of the formula, which yields a sentence.

The language of the sentences has only $\in$ and $=$. The notation of the text is written out as formulas according to the definitions, and a form such as `!IsInductive.dfn J` substitutes $J$ into a formula written out in advance. "$J$ is an inductive set" is Foundation's formula `IsInductive.dfn`: every set with no elements belongs to $J$, and every successor of every element of $J$ also belongs to $J$. $\mathbb{N}$ is not a constant symbol of Foundation's language; the sentences say "for every $N$ that is an inductive set and is a subset of every inductive set" (`IsLeastInductive.dfn N`); by Theorem 0.4.1 there is exactly one such $N$, namely $\mathbb{N}$. Likewise, $0$ is written as "every $e$ with no elements", $S(n)$ as "every $n'$ whose elements are exactly $n$ and the elements of $n$", and ordered pairs are those of Definition 0.3.1. Functions, linear orders, well-orders, greatest elements, and least elements are written as formulas following the definitions of Section 0.3. For example, `IsFunctionFromTo.dfn f X Y` says that the elements of $f$ are all ordered pairs $(x,y)$ with $x\in X$ and $y\in Y$, and that each $x\in X$ corresponds to exactly one $y$ with $(x,y)\in f$; this is $f\colon X\to Y$. The statement of item 1 of Theorem 0.4.2 reads as follows:

```lean
theorem eq_nat_of_inductive :
    𝗭𝗙 ⊢ (“∀ N, !IsLeastInductive.dfn N → ∀ A, A ⊆ N → (∀ e, !isEmpty e → e ∈ A) →
      (∀ n ∈ A, ∀ n', !succ.dfn n' n → n' ∈ A) → A = N” : SetTheorySentence)
```

Three other points are written in a particular way. The "exactly one holds" of item 3 of Theorem 0.4.3 is written as: at least one of the three holds, and no two of them hold at the same time. The $\le$ in Theorem 0.4.4 is a set: the sentence says that there is a set $R$ whose elements are exactly the ordered pairs $(m,n)$ with $m,n\in\mathbb{N}$ that satisfy $m\in n$ or $m=n$, and that $R$ is a well-order on $\mathbb{N}$. The two equations of Theorem 0.4.5 are written with ordered pairs: $(0,a)\in f$; and for every natural number $n$, whenever $(n,y)\in f$ and $(y,z)\in g$, also $(S(n),z)\in f$. Since $f$ and $g$ are both functions, these two conditions amount to $f(0)=a$ and $f(S(n))=g(f(n))$.

```lean
theorem recursion :
    𝗭𝗙 ⊢ (“∀ N, !IsLeastInductive.dfn N → ∀ A, ∀ a ∈ A, ∀ g, !IsFunctionFromTo.dfn g A A →
      ∃! f, !IsFunctionFromTo.dfn f N A ∧ (∀ e, !isEmpty e → ∃ p, !kpair.dfn p e a ∧ p ∈ f) ∧
        ∀ n ∈ N, ∀ n', !succ.dfn n' n → ∀ y z, (∃ p, !kpair.dfn p n y ∧ p ∈ f) →
          (∃ q, !kpair.dfn q y z ∧ q ∈ g) → ∃ r, !kpair.dfn r n' z ∧ r ∈ f” :
      SetTheorySentence)
```

The statement of Theorem 0.4.6 replaces the rational numbers by an arbitrary linear order. Foundation does not construct the integers and the rational numbers in ZF, so in the sentence $\mathbb{Q}$ and its $\le$ are replaced by two arbitrary sets $Q$ and $R$, where $R$ is a linear order on $Q$ and $p<q$ means $(p,q)\in R$ and $p\neq q$. Cuts are written, following the three conditions of Definition 0.4.3, as the formula `IsCut.dfn`. The sentence says: if the elements of $A$ are all cuts, $A$ is nonempty, and some cut includes every element of $A$, then $\bigcup A$ is a cut, includes every element of $A$, and is included in every such cut, that is, it is the supremum of $A$. Theorem 0.4.6 of the text is the case $Q=\mathbb{Q}$ with $R$ the $\le$ on $\mathbb{Q}$, and the proof in the text uses only that this $\le$ is a linear order. This case itself is not formalized: neither the construction of $\mathbb{Q}$ nor "$\le$ is a linear order on $\mathbb{Q}$" has a Lean proof. The proof in Example 0.4.7 that no rational number has square equal to $2$ has no Lean declaration either, for the same reason.

```lean
theorem cut_sUnion_isSup :
    𝗭𝗙 ⊢ (“∀ Q R, !IsLinearOrderOn.dfn R Q → ∀ A, (∀ x ∈ A, !IsCut.dfn x Q R) →
      (∃ x, x ∈ A) → (∃ u, !IsCut.dfn u Q R ∧ ∀ x ∈ A, x ⊆ u) →
      ∃ s, !sUnion.dfn s A ∧ !IsCut.dfn s Q R ∧ (∀ x ∈ A, x ⊆ s) ∧
        ∀ u, !IsCut.dfn u Q R → (∀ x ∈ A, x ⊆ u) → s ⊆ u” : SetTheorySentence)
```

Each proof first verifies that the sentence holds in an arbitrary model of `𝗭𝗙`, and then obtains provability by the completeness theorem (Theorem 0.1.2); this step cites Foundation's `SetTheory.complete`. In the model, Theorem 0.4.1 cites Foundation's `ω`: it takes an inductive set by the axiom of infinity and separates out, by the separation schema, the elements that belong to every inductive set, which is exactly the $N$ of the proof in the text; uniqueness uses the axiom of extensionality. Theorem 0.4.2, Theorem 0.4.4, and Theorem 0.4.6 are written following the proofs in the text. Items 2 and 4 of Theorem 0.4.3 follow the proof idea in the text. Item 1 cites Foundation's `IsTransitive.ω` (the elements of a natural number are natural numbers) and `IsTransitive.nat` (the elements of a natural number are subsets of it), both proved, as in the text, by induction on $n$. The "at most one" of item 3 uses `mem_irrefl` (no set belongs to itself) and `mem_asymm` (no two sets belong to each other), which Foundation obtains from the axiom of regularity; the "at least one" cites `IsOrdinal.nat` and `IsOrdinal.mem_trichotomy`. Foundation calls a set an ordinal if each of its elements is a subset of it and any two of its elements $y$, $z$ satisfy one of $y\in z$, $y=z$, $z\in y$ (a set that satisfies the first condition is called a transitive set in Chapter 5). `IsOrdinal.nat` says that every natural number is such an ordinal, and `IsOrdinal.mem_trichotomy` says that any two such ordinals satisfy one of the three; the ordinals of Chapter 5 are defined with well-orders, and under the axiom of regularity the two definitions agree. Foundation proves `IsOrdinal.mem_trichotomy` not by induction on the natural numbers but by taking a minimal counterexample with the axiom of regularity and deriving a contradiction, which differs from the proof idea in the text.

The proof of Theorem 0.4.5 follows the three steps of the text. The first two steps cite Foundation's recursion on the natural numbers, `NaturalNumberRec`. Its approximation `CSeq` is a function $h$ with domain $S(p)$ such that $h(0)=a$ and, for every $k<p$, $h(S(k))$ is the value of $g$ at $h(k)$; unlike the text, it does not require the values of $h$ to belong to $A$, and the Lean proof proves this separately by induction on the argument. Foundation proves by induction on $p$ that there is an approximation of every length, and in adding the ordered pair $(S(p),g(h(p)))$ it uses, as the text does, that no set belongs to itself (Theorem 0.2.3); it then proves by induction on the argument that two approximations take the same values on their common domain. The third step and uniqueness follow the text: $f$ is separated from $\mathbb{N}\times A$ by the separation schema, and uniqueness is proved by induction on $n$.

For each declaration Lean gives an axiom report, which lists the axioms of Lean that its proof uses directly or indirectly; how to read it is explained in the section "Lean formalization" of Chapter 1. The report of every declaration of this section includes `Classical.choice`. It comes from arguments at the level of Lean, for example Foundation's proof of the completeness theorem, so the reports cannot show whether a theorem needs the axiom of choice. The statements themselves have the form "`𝗭𝗙` proves some sentence". The axioms of `𝗭𝗙` do not include the axiom of choice, and by the comparison in Section 0.2 they and the axioms of Definition 0.2.1 can be derived from each other. So what Lean confirms is exactly that these sentences are provable in ZF, which is what the label [ZF] says; for Theorem 0.4.6, what it confirms is the case of a general linear order described above.

| Text | Lean declaration | File | Axiom report |
| --- | --- | --- | --- |
| Theorem 0.4.1 | `AC.Sec04.exists_unique_least_inductive` | [AC/Sec04.lean](../lean/AC/Sec04.lean) | has `Classical.choice` |
| Theorem 0.4.2(1) | `AC.Sec04.eq_nat_of_inductive` | [AC/Sec04.lean](../lean/AC/Sec04.lean) | has `Classical.choice` |
| Theorem 0.4.2(2) | `AC.Sec04.nat_induction` | [AC/Sec04.lean](../lean/AC/Sec04.lean) | has `Classical.choice` |
| Theorem 0.4.3(1) | `AC.Sec04.nat_mem_nat_subset` | [AC/Sec04.lean](../lean/AC/Sec04.lean) | has `Classical.choice` |
| Theorem 0.4.3(2) | `AC.Sec04.nat_mem_trans` | [AC/Sec04.lean](../lean/AC/Sec04.lean) | has `Classical.choice` |
| Theorem 0.4.3(3) | `AC.Sec04.nat_mem_trichotomy` | [AC/Sec04.lean](../lean/AC/Sec04.lean) | has `Classical.choice` |
| Theorem 0.4.3(4) | `AC.Sec04.nat_no_mem_between` | [AC/Sec04.lean](../lean/AC/Sec04.lean) | has `Classical.choice` |
| Theorem 0.4.4 | `AC.Sec04.nat_wellOrder` | [AC/Sec04.lean](../lean/AC/Sec04.lean) | has `Classical.choice` |
| Theorem 0.4.5 | `AC.Sec04.recursion` | [AC/Sec04.lean](../lean/AC/Sec04.lean) | has `Classical.choice` |
| Theorem 0.4.6 | `AC.Sec04.cut_sUnion_isSup` | [AC/Sec04.lean](../lean/AC/Sec04.lean) | has `Classical.choice` |

## Bibliographic notes

Where the full proofs are found:

- Theorem 0.4.1 and Theorem 0.4.2: F. Nagel, *Set theory and topology. An introduction to the foundations of analysis. Part I: Sets, relations, numbers* (arXiv:1306.2934, 2013), Definition 1.43, Remark 1.44, and Theorem 3.2. T. Button, *Set Theory: An Open Introduction* (Open Logic Project, Fall 2021 edition): Lemma 7.3 in Section 7.2 proves the same properties for general closures, Theorem 7.6 and Corollary 7.7 in Section 7.3 are two forms of the principle of induction, and Definition 9.7 in Section 9.6 defines the natural numbers with such a closure.
- Theorem 0.4.3: Theorem 3.3 and Lemma and Definition 3.4 of Nagel's book. W. A. R. Weiss, *An Introduction to Set Theory* (lecture notes, 2008), chapter 4, uses natural numbers with another definition: $n$ is the empty set or the successor of some element of $n$, and every element of $n$ is also the empty set or the successor of some element of $n$. His Theorem 6 and Theorem 7 prove the properties of items 1 to 3 for natural numbers defined in this way, using the axiom of regularity.
- Theorem 0.4.4: Lemma 3.30, Lemma 3.35, and Remark 3.37 of Nagel's book, which first prove that every natural number is an ordinal and then prove the same conclusion for sets of ordinals. A. Karagila, *Axiomatic Set Theory* (lecture notes, version of November 18, 2025), chapter 2, Proposition 2.8, likewise obtains the well-ordering of the membership relation from the axiom of regularity.
- Theorem 0.4.5: Theorem 3.13 of Nagel's book; the preface of the book points out that this proof does not use the replacement schema. For the definitions of addition and multiplication and their laws, see Corollary 3.15, Lemma and Definition 3.16, Lemma 3.17, and Lemma and Definition 3.20 of the same book. Theorem 9 in chapter 4 of Weiss's lecture notes uses the same approximations to prove, for his natural numbers, a more general recursion theorem, in which each value is determined by all the values before it.
- Integers and rational numbers: Sections 6.1 and 6.2 of Button's book; Section 6.6 writes out the verification of the associativity of integer addition, of additive inverses, and of the distributive law, and leaves the other laws and the order properties of the integers and the rational numbers to the reader. "4. The integers, the rationals and the reals" (lecture notes on the course website of the Mathematical Institute of the University of Oxford, no author given), Sections 4.1 and 4.2, states the properties to be proved and omits the proofs. T. Banakh, *Classical Set Theory: Theory of Sets and Classes* (arXiv:2006.01613, 6th edition, 2026): the hint to Exercise 53.4 in Section 53 gives an isomorphic copy of the integers using the same equivalence classes, and the same section also defines divisibility. For the definition of divisibility and examples, see also R. Hammack, *Book of Proof* (3rd edition, 2018), Definition 4.4.
- Real numbers and Theorem 0.4.6: Definition 6.5 and Theorem 6.6 in Section 6.4 of Button's book; the same section gives the definitions of negatives and of multiplication. Section 6.6 verifies that $x+y$ and the set of Example 0.4.7 are cuts, and leaves as Problem 6.7 the proof that $\mathbb{R}$ satisfies the laws of arithmetic and the order properties. Section 4.3 of the Oxford notes states these properties and omits the proofs. No rational number has square equal to $2$: Theorem 6.4 of Button's book. The construction of the real numbers from Cauchy sequences: Section 6.7 of Button's book.
- Intervals: Section 1.1 of Hammack's book, which also points out that $(a,b)$ denotes both an open interval and a point of the plane.
- Complex numbers: "1. Notes on the construction of C" (lecture notes in the 2017 directory of the course MAT240 on the website of the Department of Mathematics of the University of Toronto, no author given), section 1, where the formula for addition has a misprint; Section 56 of Banakh's book gives the same operations and represents $a+bi$ by another set.
- The axioms used: Section 4.4 of the Oxford notes lists one by one the axioms used to construct the integers, the rational numbers, and the real numbers, and points out that the axiom of choice is not used. The theory Z⁻ of Definition 9.9 of Button's book has only the axioms of extensionality, union, pairing, power set, and infinity and the separation schema; Section 9.7 says that all the material of the second part can be carried out in it, and the second part includes chapter 6, which constructs the various numbers, and chapter 7, which realizes arithmetic in set theory.
- A statement of the axiom of dependent choice: Proposition 35.15 in Section 35 of Banakh's book. That a union of countably many countable sets is countable, with a proof that uses the axiom of countable choice: Example 16.10 and Theorem 16.11 in Section 16.5 of Button's book.
