# Section 0.2: The Axioms of ZF

A village has a barber who has set himself a rule: he shaves everyone in the village who does not shave himself, and he never shaves anyone who shaves himself. Does he shave himself? If he does, he is someone who shaves himself, and by the rule he should not. If he does not, he is someone who does not shave himself, and by the rule he should. Both answers break the rule, so such a barber cannot exist.

Gathering together all the things that satisfy some condition seems always to give a set. The reasoning above shows that this leads to trouble. The elements of a set can be sets, so one can ask whether a set is one of its own elements, that is, whether it belongs to itself. Suppose that all the sets that do not belong to themselves formed a set. Asking whether this set belongs to itself would then be like asking whether the barber shaves himself: both answers lead to a contradiction. So set theory cannot allow arbitrary gathering; it has to state explicitly which sets exist.

Section 0.1 said that ZF, the axiom system of set theory, is a theory in the language of set theory. Its axioms are stipulations of this kind. One says when two sets are equal, and one rules out certain sets. The rest assert that certain sets exist, most of them by obtaining new sets from given ones. This section gives these axioms one by one, together with the sets they provide. At the end it explains why the contradiction above no longer arises in ZF.

All formulas are written in the language of set theory (Example 0.1.1), using only $\in$ and the equality sign, with the abbreviations of Section 0.1, for example $x\notin y$ and $\forall x\in y\,\varphi$. Each axiom is a sentence.

## Extensionality and the empty set

A set is determined by its elements. The **axiom of extensionality** says that two sets with the same elements are equal:
$$
\forall x\,\forall y\,\bigl(\forall z\,(z\in x\leftrightarrow z\in y)\to x=y\bigr).
$$

If every element of $x$ is an element of $y$, then $x$ is called a **subset** of $y$, written $x\subseteq y$. This notation abbreviates the formula $\forall z\,(z\in x\to z\in y)$; Example 0.1.9 added the notation to the language as a new relation symbol. In this notation the axiom of extensionality says: if $x\subseteq y$ and $y\subseteq x$, then $x=y$. To prove that two sets are equal, one usually proves these two inclusions separately. The subsets of $y$ that are not equal to $y$ are called the **proper subsets** of $y$, written $x\subsetneq y$.

The **empty set axiom** says that there is a set with no elements:
$$
\exists x\,\forall y\,(y\notin x).
$$

Many sets are described in this way: "its elements are exactly the sets that satisfy a certain condition". The condition is written as a formula $\varphi(z)$. Besides $z$, $\varphi$ can have other free variables; these variables are called **parameters**. The theorem below says that at most one set fits such a description. It holds for all values of the parameters; that is, the formula in the theorem is to be read with universal quantifiers over the parameters placed in front of it.

::: {.theorem label="Theorem 0.2.1" title="At most one set is described by its elements [ZF]"}
Let $\varphi(z)$ be a formula in which the variables $y$ and $y'$ do not occur. Then
$$
\forall y\,\forall y'\,\Bigl(\bigl(\forall z\,(z\in y\leftrightarrow\varphi(z))\wedge\forall z\,(z\in y'\leftrightarrow\varphi(z))\bigr)\to y=y'\Bigr).
$$
:::

::: {.proof}
Suppose that $y$ and $y'$ both satisfy the condition. For every $z$, $z\in y$ if and only if $\varphi(z)$, if and only if $z\in y'$. So $y$ and $y'$ have the same elements, and by the axiom of extensionality, $y=y'$.
:::

Take $\varphi(z)$ to be $z\neq z$; then the condition $\forall z\,(z\in y\leftrightarrow z\neq z)$ says that $y$ has no elements. By the empty set axiom and Theorem 0.2.1, exactly one set has no elements. It is called the **empty set** and is written $\varnothing$. This is the fact that Example 0.1.9 needed when it added the constant symbol $\varnothing$.

::: {.example label="Example 0.2.1" title="Subsets of the empty set"}
For every set $X$, $\varnothing\subseteq X$: what has to be checked is that for every $z$, $z\in\varnothing\to z\in X$, and $z\in\varnothing$ never holds, so this implication always holds. Conversely, if $X\subseteq\varnothing$, then the elements of $X$ are all elements of $\varnothing$, so $X$ has no elements, and by Theorem 0.2.1, $X=\varnothing$. So the empty set has only one subset, namely itself.
:::

## Pairing, union, and power set

Each of these three axioms gives a new set from given sets. By Theorem 0.2.1 the new set is uniquely determined by the given sets, so a notation can be introduced for it by Definition 0.1.10. By Theorem 0.1.7, the sentences written with these notations can all be translated back into sentences containing only $\in$. The sentences containing only $\in$ that ZF can prove do not become more numerous as a result.

The **axiom of pairing**:
$$
\forall a\,\forall b\,\exists p\,\forall z\,(z\in p\leftrightarrow z=a\vee z=b).
$$
The elements of this $p$ are exactly $a$ and $b$; the set is called the **unordered pair** of $a$ and $b$ and is written $\{a,b\}$. A set with $a$ as its only element is called the **singleton** of $a$ and is written $\{a\}$; its existence follows from the axiom of pairing with $b=a$ (Theorem 0.2.2). The ordered pair, which distinguishes a first and a second component, is defined in Section 0.3.

::: {.example label="Example 0.2.2" title="Unordered pairs"}
Let $a$, $b$ be sets. The elements of $\{a,b\}$ and of $\{b,a\}$ are in both cases exactly $a$ and $b$, so by the axiom of extensionality, $\{a,b\}=\{b,a\}$. Likewise, $\{a,a\}=\{a\}$. So when elements are listed, neither their order nor repetitions affect the set obtained.

Starting from the empty set, the axiom of pairing gives $\{\varnothing\}$. It differs from $\varnothing$: $\varnothing$ has no elements, while $\{\varnothing\}$ has one element, $\varnothing$.
:::

The **axiom of union**:
$$
\forall x\,\exists u\,\forall z\,\bigl(z\in u\leftrightarrow\exists y\,(y\in x\wedge z\in y)\bigr).
$$
The elements of this $u$ are exactly the elements of the elements of $x$; the set is called the **union** of $x$. When the elements of a set are themselves to be used as sets, the set is often denoted by a script letter, for example $\mathcal{A}$. Its union is written $\bigcup\mathcal{A}$, and $z\in\bigcup\mathcal{A}$ if and only if $z$ belongs to some element of $\mathcal{A}$. The union of two sets is defined as $a\cup b=\bigcup\{a,b\}$; its elements are exactly the elements of $a$ and the elements of $b$. The set consisting of three sets is defined as $\{a,b,c\}=\{a,b\}\cup\{c\}$; in general, $\{a_1,\dots,a_n\}$ is defined as $\{a_1,\dots,a_{n-1}\}\cup\{a_n\}$, and its elements are exactly $a_1,\dots,a_n$.

::: {.example label="Example 0.2.3" title="Unions"}
Let $a$, $b$, $c$ be sets and $\mathcal{A}=\{\{a,b\},\{b,c\}\}$. Then $z\in\bigcup\mathcal{A}$ if and only if $z\in\{a,b\}$ or $z\in\{b,c\}$, that is, $z$ is one of $a$, $b$, $c$; so $\bigcup\mathcal{A}=\{a,b,c\}$. Two further extreme cases: $\bigcup\{a\}=a$, because the only element of $\{a\}$ is $a$; and $\bigcup\varnothing=\varnothing$, because $\varnothing$ has no elements for $z$ to belong to.
:::

The **power set axiom**:
$$
\forall x\,\exists p\,\forall y\,(y\in p\leftrightarrow y\subseteq x).
$$
The elements of this $p$ are exactly all the subsets of $x$; the set is called the **power set** of $x$. The power set of a set $X$ is written $\mathcal{P}(X)$. The power set axiom says only that all the subsets together form a set; it does not say which subsets there are. The axiom schema of separation below guarantees that every part separated out of a set $X$ by a formula is a set, and hence an element of $\mathcal{P}(X)$. The formula can have parameters.

::: {.example label="Example 0.2.4" title="Power sets"}
By Example 0.2.1 the empty set has only one subset, so $\mathcal{P}(\varnothing)=\{\varnothing\}$. Let $a\neq b$. The elements of a subset of $\{a,b\}$ can only be taken from $a$ and $b$, so there are exactly four subsets, $\varnothing$, $\{a\}$, $\{b\}$, $\{a,b\}$. They are pairwise distinct, so
$$
\mathcal{P}(\{a,b\})=\{\varnothing,\{a\},\{b\},\{a,b\}\}.
$$
:::

## The axiom schemas of separation and replacement

Each of the axioms so far is a single sentence. Each of the next two is a family of sentences, one for each formula. Such a family of axioms is called an **axiom schema**.

The **axiom schema of separation** is also called the axiom of separation. For each formula $\varphi(x,p_1,\dots,p_n)$ in which the variable $Y$ does not occur, the following sentence is an axiom:
$$
\forall p_1\cdots\forall p_n\,\forall X\,\exists Y\,\forall x\,\bigl(x\in Y\leftrightarrow x\in X\wedge\varphi(x,p_1,\dots,p_n)\bigr).
$$
It says that the elements of a given set $X$ that satisfy $\varphi$ can be separated out to form a set. By Theorem 0.2.1 this set is unique. It is written $\{x\in X:\varphi(x)\}$, with the parameters left out. The variable $Y$ is not allowed to occur in $\varphi$. If $\varphi(x)$ were taken to be $x\notin Y$, such an "axiom" would say that there is a $Y$ such that every element $x$ of $X$ satisfies $x\in Y\leftrightarrow x\notin Y$, which is a contradiction when $X$ is nonempty.

::: {.example label="Example 0.2.5" title="Separation"}
Let $a$, $b$, $c$ be three distinct sets and $X=\mathcal{P}(\{a,b,c\})$. The property "$x$ has exactly two elements" can be written as the formula
$$
\varphi(x):\quad \exists u\,\exists v\,\bigl(u\neq v\wedge\forall w\,(w\in x\leftrightarrow w=u\vee w=v)\bigr).
$$
Then $\{x\in X:\varphi(x)\}=\{\{a,b\},\{a,c\},\{b,c\}\}$. The formula $c\in x$ has $c$ as a parameter, and $\{x\in X:c\in x\}=\{\{c\},\{a,c\},\{b,c\},\{a,b,c\}\}$.
:::

With the axiom schema of separation one can define the **intersection** $a\cap b=\{x\in a:x\in b\}$ and the **difference** $a\setminus b=\{x\in a:x\notin b\}$ of sets $a$ and $b$. For a nonempty set $\mathcal{A}$, the set of those sets that belong to every element of $\mathcal{A}$ is called the intersection of $\mathcal{A}$ and is written $\bigcap\mathcal{A}$. The next theorem says that the result of each of these operations exists and is unique.

::: {.theorem label="Theorem 0.2.2" title="Basic operations on sets [ZF]"}
Let $a$, $b$ be sets and $\mathcal{A}$ a nonempty set. Each of the following descriptions is satisfied by exactly one set:

1. its only element is $a$;
2. its elements are exactly the elements of $a$ and the elements of $b$;
3. its elements are exactly the elements common to $a$ and $b$; its elements are exactly the elements of $a$ that do not belong to $b$;
4. its elements are exactly those sets that belong to every element of $\mathcal{A}$.

These sets are, in order, $\{a\}$, $a\cup b$, $a\cap b$, $a\setminus b$, and $\bigcap\mathcal{A}$.
:::

::: {.proof}
Each description has the form "$z\in s$ if and only if $\varphi(z)$", so by Theorem 0.2.1 at most one set satisfies it. Existence is proved below.

(1) By the axiom of pairing with $b$ taken to be $a$, there is a set $p$ such that $z\in p$ if and only if $z=a$ or $z=a$, that is, if and only if $z=a$.

(2) By the axiom of pairing, $\{a,b\}$ is a set; by the axiom of union, $\bigcup\{a,b\}$ is a set. Moreover, $z\in\bigcup\{a,b\}$ if and only if $z$ belongs to some element of $\{a,b\}$, that is, $z\in a$ or $z\in b$.

(3) Apply the axiom schema of separation to the set $a$, first with the formula $x\in b$ and then with the formula $x\notin b$. In both, $b$ is a parameter.

(4) Since $\mathcal{A}$ is nonempty, take an element $c$ of it. Apply the axiom schema of separation to the set $c$ with the formula $\forall y\,(y\in\mathcal{A}\to x\in y)$, where $\mathcal{A}$ is a parameter, to obtain a set $s$. If $z$ belongs to every element of $\mathcal{A}$, then in particular $z\in c$, so $z\in s$; conversely, the elements of $s$ all belong to every element of $\mathcal{A}$. So $s$ satisfies description 4. By uniqueness, $s$ does not depend on which $c$ is taken.
:::

When $\mathcal{A}$ is empty, "belongs to every element of $\mathcal{A}$" holds vacuously for every set, and a set satisfying description 4 would have to have all sets as its elements. Theorem 0.2.4 at the end of this section shows that no such set exists, so the theorem requires $\mathcal{A}$ to be nonempty.

::: {.example label="Example 0.2.6" title="Intersections and differences"}
Let $a$, $b$, $c$ be three distinct sets. Then $\{a,b\}\cap\{b,c\}=\{b\}$ and $\{a,b\}\setminus\{b,c\}=\{a\}$, whereas $\{b,c\}\setminus\{a,b\}=\{c\}$, so the difference depends on the order of the two sets. Take $\mathcal{A}=\{\{a,b\},\{b,c\}\}$. Only $b$ belongs to both $\{a,b\}$ and $\{b,c\}$, so $\bigcap\mathcal{A}=\{b\}$; in general, $\bigcap\{x,y\}=x\cap y$. Now add $\{c,a\}$: the three sets $\{a,b\}$, $\{b,c\}$, $\{c,a\}$ have no common element, so $\bigcap\{\{a,b\},\{b,c\},\{c,a\}\}=\varnothing$.
:::

The **axiom schema of replacement** is also called the axiom of replacement. For each formula $\psi(x,y,p_1,\dots,p_n)$ in which the variable $Y$ does not occur, the following sentence is an axiom:
$$
\forall p_1\cdots\forall p_n\,\forall X\,\Bigl(\forall x\in X\,\exists!y\,\psi(x,y,p_1,\dots,p_n)\to\exists Y\,\forall y\,\bigl(y\in Y\leftrightarrow\exists x\in X\,\psi(x,y,p_1,\dots,p_n)\bigr)\Bigr).
$$
The premise says that to each element $x$ of $X$ there corresponds exactly one $y$ for which $\psi(x,y)$ holds; write this $y$ as $F(x)$. The conclusion says that all the $F(x)$ together form a set, written $\{F(x):x\in X\}$. Here $F$ is neither a set nor a symbol of the language; $F(x)$ is only shorthand for "the $y$ for which $\psi(x,y)$ holds". Functions as sets are defined in Section 0.3.

::: {.example label="Example 0.2.7" title="Replacement"}
Let $a$, $b$, $c$ be sets, $X=\{a,b,c\}$, and let $\psi(x,y)$ be $\forall w\,(w\in y\leftrightarrow w=x)$, that is, "the only element of $y$ is $x$". To each element $x$ of $X$ there corresponds exactly one such $y$, namely $\{x\}$. The axiom schema of replacement gives the set $\{\{a\},\{b\},\{c\}\}$.
:::

This set can also be obtained without the axiom schema of replacement. Its elements are all subsets of $X$, so the axiom schema of separation can separate it out of $\mathcal{P}(X)$. The difference between the two schemas is that the axiom schema of separation can only separate a part out of a given set. The $F(x)$ given by the axiom schema of replacement, however, need not belong to any set known in advance. The theory of ordinals and cardinals is developed by transfinite recursion, which cannot do without the axiom schema of replacement (Chapter 5).

## The axiom of infinity

For a set $x$, the set $x\cup\{x\}$ is called the **successor** of $x$; its elements are the elements of $x$ together with $x$ itself. A set is called an **inductive set** if it contains $\varnothing$ and, whenever it contains $x$, also contains the successor of $x$.

The **axiom of infinity** says that an inductive set exists. Every inductive set contains the empty set, and hence also the successor of the empty set, the successor of this successor, and so on. Figure 0.2.1 draws the first four of these sets.

![Figure 0.2.1 The first four sets obtained by starting from the empty set and taking the successor at each step. From left to right, the four points are the empty set, the successor of the empty set, the next successor, and the successor after that. Each point is labeled with its set. An arrow stands for membership: the set where it starts is an element of the set where it ends. The elements of each point are exactly all the points to its left: the leftmost point has no elements, and the rightmost point has three elements. The first three points with the arrows between them are the structure on the left of Figure 0.1.2.](../figures/en/svg/sec02-successors.svg)

Written as a formula, the axiom of infinity is
$$
\exists I\,\bigl(\varnothing\in I\wedge\forall x\in I\,(x\cup\{x\}\in I)\bigr).
$$
This sentence uses the notations $\varnothing$ and $\cup$ and the notation for singletons. The axioms of ZF are sentences containing only $\in$, so the axiom of infinity takes the form below. It writes out directly "$o$ has no elements" and "the elements of $s$ are exactly the elements of $x$ and $x$ itself":
$$
\exists I\,\Bigl(\exists o\in I\,\forall z\,(z\notin o)\wedge\forall x\in I\,\exists s\in I\,\forall z\,(z\in s\leftrightarrow z\in x\vee z=x)\Bigr).
$$
By the axiom of extensionality, such an $o$ is $\varnothing$, and such an $s$ is $x\cup\{x\}$. So, given the empty set axiom, the axiom of pairing, and the axiom of union, the two forms can be derived from each other. The sets $\varnothing$ and $x\cup\{x\}$ in the first form can be taken as $o$ and $s$ in the second. Conversely, the $o$ and $s$ given by the second form are equal to $\varnothing$ and $x\cup\{x\}$.

::: {.example label="Example 0.2.8" title="The first few elements of an inductive set"}
Let $I$ be an inductive set. Since $\varnothing\in I$, its successor $\varnothing\cup\{\varnothing\}=\{\varnothing\}$ belongs to $I$; hence $\{\varnothing\}\cup\{\{\varnothing\}\}=\{\varnothing,\{\varnothing\}\}$ belongs to $I$; one step further,
$$
\{\varnothing,\{\varnothing\}\}\cup\bigl\{\{\varnothing,\{\varnothing\}\}\bigr\}=\bigl\{\varnothing,\{\varnothing\},\{\varnothing,\{\varnothing\}\}\bigr\}
$$
also belongs to $I$. Figure 0.2.1 draws these four sets. They are pairwise distinct. By Example 0.2.2, $\varnothing\neq\{\varnothing\}$, so the third set has two elements and differs from the first two. Hence the three elements of the fourth set are pairwise distinct, so it has three elements and differs from the first three. The four sets have zero, one, two, and three elements, in that order.

The first three sets, together with the membership relation among them, are the structure $\mathcal{M}_1$ of Example 0.1.5, except that $0$, $1$, $2$ are replaced by $\varnothing$, $\{\varnothing\}$, $\{\varnothing,\{\varnothing\}\}$.
:::

If this is continued step by step, each new set differs from those before it, and an inductive set contains all of them. So the axiom of infinity asserts that there is a set with infinitely many elements; the precise definition of an infinite set is in Section 0.5. The axiom says only that there is an inductive set, without specifying which one. The axiom schema of separation can be used to separate the smallest inductive set out of any inductive set, and from it Section 0.4 constructs the set of natural numbers.

## The axiom of regularity

Apart from the axiom of extensionality, the axioms so far all assert that certain sets exist; the last one does the opposite and rules out some sets. The **axiom of regularity**, also called the axiom of foundation, says: every nonempty set has an element that has no element in common with that set. Figure 0.2.2 uses it to test three small sets.

![Figure 0.2.2 Testing three small sets with the axiom of regularity. The arrows mean the same as in Figure 0.2.1: the set where an arrow starts is an element of the set where it ends. The set under test is framed, and the points inside the frame are its elements. The set on the left has two elements, the empty set and the successor of the empty set. No arrow goes from inside the frame to the empty set, and the circle around the empty set marks it as the element that the axiom of regularity requires. In the middle is the set a, whose only element is itself. On the right are a and b, which belong to each other, and the set under test is their unordered pair. Every point inside the frames in the middle and on the right has an arrow coming to it from inside its frame. The axiom of regularity does not hold there, so there are no such sets in ZF.](../figures/en/svg/sec02-regularity.svg)

Written as a formula, the axiom of regularity is
$$
\forall x\,\Bigl(\exists y\,(y\in x)\to\exists y\,\bigl(y\in x\wedge\neg\exists z\,(z\in y\wedge z\in x)\bigr)\Bigr).
$$
Here $y$ is the element that the axiom of regularity requires; it has no element in common with $x$, that is, $y\cap x=\varnothing$.

::: {.example label="Example 0.2.9" title="Testing the axiom of regularity"}
Take $x=\{\varnothing,\{\varnothing\}\}$, the set on the left of Figure 0.2.2. Its element $\varnothing$ has no elements, so it has no element in common with $x$, and the $y$ that the axiom of regularity requires can be taken to be $\varnothing$. The element $\{\varnothing\}$ will not do: its element $\varnothing$ also belongs to $x$.

The domain of the structure $\mathcal{M}_2$ of Example 0.1.5 has only one element, $a$, and $a$ belongs to $a$. The axiom of regularity does not hold in this structure. Take $x$ to be $a$: its only element $a$ has the element $a$ in common with it. This is the case in the middle of Figure 0.2.2. So $\mathcal{M}_2$ is not a model of ZF. The structure $\mathcal{M}_1$ of the same example satisfies the axiom of regularity. Its two points that have elements are $1$ and $2$, and both have as an element the point $0$, which has no elements.
:::

::: {.theorem label="Theorem 0.2.3" title="No set belongs to itself [ZF]"}
For every set $x$, $x\notin x$.
:::

::: {.proof}
Let $x$ be a set. By the axiom of pairing, $\{x\}$ is a set; it is nonempty, and its only element is $x$. By the axiom of regularity, $\{x\}$ has an element that has no element in common with $\{x\}$. This element can only be $x$, so $x$ and $\{x\}$ have no common element. If $x\in x$, then $x$ would be a common element of $x$ and $\{x\}$, a contradiction. So $x\notin x$.
:::

The same method rules out two sets that belong to each other. If $a\in b$ and $b\in a$, apply the axiom of regularity to $\{a,b\}$: each of its two elements $a$ and $b$ has an element in common with it, a contradiction. Longer membership cycles $x_1\in x_2\in\cdots\in x_n\in x_1$ are ruled out in the same way. The middle of Figure 0.2.2 shows the simplest of the sets that belong to themselves, and the right shows two sets that belong to each other.

## The sets each axiom constructs

The table below lists what each axiom starts from and what it yields.

| Axiom | Starting from | Set obtained |
| --- | --- | --- |
| Axiom of extensionality | | constructs no set; states when two sets are equal |
| Empty set axiom | none | $\varnothing$ |
| Axiom of pairing | sets $a$, $b$ | $\{a,b\}$ |
| Axiom of union | a set $\mathcal{A}$ | $\bigcup\mathcal{A}$ |
| Power set axiom | a set $X$ | $\mathcal{P}(X)$ |
| Axiom schema of separation | a set $X$, a formula $\varphi$ | $\{x\in X:\varphi(x)\}$ |
| Axiom schema of replacement | a set $X$, a formula $\psi$ under which each element of $X$ corresponds to exactly one $y$ | $\{F(x):x\in X\}$ |
| Axiom of infinity | none | some inductive set |
| Axiom of regularity | | constructs no set; rules out sets that belong to themselves and membership cycles |

From the empty set axiom to the axiom schema of replacement, the sets whose existence the axioms assert are all described as "its elements are exactly ...". By Theorem 0.2.1 they are unique, so each has a notation. The axiom of infinity says only that there is an inductive set, without specifying which one. Using these axioms in combination gives the sets of Theorem 0.2.2. It also gives the ordered pairs and functions of Section 0.3 and the various numbers of Section 0.4: they are all sets built step by step from these axioms.

::: {.definition label="Definition 0.2.1" title="ZF"}
$\mathrm{ZF}$ is the theory in the language of set theory whose axioms are the axiom of extensionality, the empty set axiom, the axiom of pairing, the axiom of union, the power set axiom, the axiom of infinity, the axiom of regularity, and the axioms that the axiom schema of separation and the axiom schema of replacement give for each formula.
:::

The name ZF comes from Zermelo and Fraenkel; for how this axiom system took shape, see Chapter 4. The axiom of choice of Chapter 1 is not among these axioms; adding it gives ZFC.

These nine axioms overlap in places. The empty set axiom can be derived from the axiom of infinity. In the form containing only $\in$, the set $I$ of that axiom has an element $o$ with no elements. The axiom of pairing can also be derived from the other axioms. The axiom schema of separation can be derived from the empty set axiom and the axiom schema of replacement (Theorem 4.3 of Chapter 4). So some books list fewer axioms than this section does, but the theorems they can prove are the same.

## Sets and proper classes

The barber at the beginning corresponds to a principle that looks quite natural: for every formula $\varphi(x)$ there is a set whose elements are exactly the sets that satisfy $\varphi$,
$$
\exists y\,\forall x\,\bigl(x\in y\leftrightarrow\varphi(x)\bigr),
$$
where $y$ does not occur in $\varphi$. This principle is called **unrestricted comprehension**, and it is not an axiom of ZF. Taking $\varphi(x)$ to be $x\notin x$ gives the instance that says there is a $y$ such that $\forall x\,(x\in y\leftrightarrow x\notin x)$; taking $x$ to be $y$ then gives $y\in y\leftrightarrow y\notin y$, which is impossible. So any theory that contains this one instance is inconsistent (Definition 0.1.5). This argument is called **Russell's paradox**. Russell discovered it in 1901; its place in the history of set theory is described in Chapter 4. If "$y$ shaves $x$" is read as $x\in y$, the barber's rule is $\forall x\,(x\in y\leftrightarrow x\notin x)$, and the reasoning at the beginning is the reasoning here.

ZF has no unrestricted comprehension, only the axiom schema of separation, which allows nothing more than separating the elements that satisfy a condition out of a given set. In ZF the same argument does not lead to a contradiction. It proves the following theorem: all the sets together do not form a set, and neither do all the sets that do not belong to themselves.

::: {.theorem label="Theorem 0.2.4" title="No set has all sets as elements [ZF]"}
1. No set has as its elements exactly the sets that do not belong to themselves: $\neg\exists y\,\forall x\,(x\in y\leftrightarrow x\notin x)$.
2. For every set $A$, the set $R_A=\{x\in A:x\notin x\}$ is not an element of $A$.
3. No set has all sets as elements: $\neg\exists y\,\forall x\,(x\in y)$.
:::

::: {.proof}
(1) If $y$ satisfies $\forall x\,(x\in y\leftrightarrow x\notin x)$, then taking $x$ to be $y$ gives $y\in y\leftrightarrow y\notin y$, a contradiction.

(2) By the axiom schema of separation, $R_A$ is a set. Suppose that $R_A\in A$. By the definition of $R_A$, $R_A\in R_A$ if and only if $R_A\in A$ and $R_A\notin R_A$. Since $R_A\in A$ has been assumed, $R_A\in R_A$ if and only if $R_A\notin R_A$, a contradiction. So $R_A\notin A$.

(3) Suppose that a set $y$ has all sets as elements. By the axiom schema of separation, $R_y$ is a set, so $R_y\in y$; by (2), $R_y\notin y$, a contradiction.
:::

Item 2 says that every set $A$ lacks at least one set, namely $R_A$. The proof uses only the axiom schema of separation, not the axiom of regularity. In ZF, by Theorem 0.2.3, no set belongs to itself, so $R_A$ is $A$, and item 2 says that $A\notin A$. But what avoids Russell's paradox is the axiom schema of separation, not the axiom of regularity: if the axiom of regularity is removed, Theorem 0.2.4 still holds.

::: {.example label="Example 0.2.10" title="The missing set"}
Take $A=\{\varnothing,\{\varnothing\}\}$. Then $\varnothing\notin\varnothing$, and $\{\varnothing\}\notin\{\varnothing\}$, because the only element of $\{\varnothing\}$ is $\varnothing$, and $\varnothing\neq\{\varnothing\}$. So $R_A=A$. The set $A$ is not an element of $A$: $A$ has two elements, so it equals neither $\varnothing$, which has no elements, nor $\{\varnothing\}$, which has one element. This agrees with item 2 of Theorem 0.2.4.
:::

All the sets together do not form a set, yet phrases such as "all sets" and "all sets that do not belong to themselves" are still convenient. ZF regards them as abbreviations of formulas.

::: {.definition label="Definition 0.2.2" title="Classes and proper classes"}
Let $\varphi(x)$ be a formula; it can have parameters. The notation $\{x:\varphi(x)\}$ is called a **class**, and "$a$ belongs to the class $\{x:\varphi(x)\}$" is another way of saying $\varphi(a)$. If there is a set $y$ such that $\forall x\,(x\in y\leftrightarrow\varphi(x))$, the class is said to be a set and is regarded as the same object as $y$. By Theorem 0.2.1 there is at most one such $y$. Otherwise the class is called a **proper class**.
:::

Every set $A$ is the class $\{x:x\in A\}$. Classes are not objects of ZF: quantifiers range only over sets, and whatever is said about classes can be translated back into statements containing only $\in$. In these terms, six of the axioms each say that a certain kind of class is a set. They are the empty set axiom, the axiom of pairing, the axiom of union, the power set axiom, the axiom schema of separation, and the axiom schema of replacement. For example, the power set axiom says that the class $\{y:y\subseteq X\}$ is a set.

::: {.example label="Example 0.2.11" title="Some classes"}
The class $\{y:y\subseteq X\}$ is the set $\mathcal{P}(X)$, and the class $\{x:x\neq x\}$ is the set $\varnothing$. By item 3 of Theorem 0.2.4, the class $\{x:x=x\}$ is a proper class, and by item 1 so is the class $\{x:x\notin x\}$. In ZF these two classes have the same elements, because by Theorem 0.2.3 no set belongs to itself.

The class of all singletons, $\{x:\exists a\,\forall z\,(z\in x\leftrightarrow z=a)\}$, is also a proper class. Suppose that it were a set $S$. By the axiom of union, $\bigcup S$ would be a set. For every set $a$, $\{a\}\in S$ and $a\in\{a\}$, so $a\in\bigcup S$. Then $\bigcup S$ would have all sets as elements, which contradicts item 3 of Theorem 0.2.4.
:::

Now the question of why Russell's paradox no longer arises can be answered. Unrestricted comprehension asserts, for any formula, that "everything that satisfies it" is a set. ZF splits this step into two matters. Classes can be written down freely, but a class is only a formula. Sets can be obtained only from the axioms, and the axiom schema of separation only separates a part out of a given set. The set that Russell's argument needs is the class $\{x:x\notin x\}$, which in ZF is a proper class. So the argument yields Theorem 0.2.4 and does not lead to a contradiction. This does not prove that ZF is consistent. As Section 0.1 said, if ZF is consistent, it cannot prove the usual rendering of the sentence "ZF is consistent" in the language of set theory. The argument here shows that this known contradiction becomes a nonexistence theorem in ZF.

## Lean formalization

All four theorems of this section have been written as declarations in Lean 4, and all of them have proofs. Lean 4 is a programming language that can check mathematical proofs; it checks every step of a proof. These theorems are about what ZF can prove, so the declarations are built on Foundation, Lean's library of mathematical logic. In it `ℒₛₑₜ` is the language of set theory and `𝗭𝗙` is the theory ZF, and `T ⊢ σ` says that the theory `T` proves the sentence `σ`. Each declaration in the table below says that `𝗭𝗙` proves a sentence, and this sentence is the statement in the text. It is written between the curly quotation marks `“…”`, in a form close to the formulas of the text. Here `∃! s, …` says that there is exactly one `s` for which the formula after it holds, and `∀ y ∈ A, …` abbreviates $\forall y\,(y\in A\to\cdots)$.

Theorem 0.2.1 gives one sentence for each formula $\varphi(z)$, and the declaration puts a universal quantifier over `φ`:

```lean
theorem eq_of_same_members (φ : SetTheorySemiproposition 1) :
    𝗭𝗙 ⊢ (“∀ y y', (∀ z, z ∈ y ↔ !φ z) ∧ (∀ z, z ∈ y' ↔ !φ z) → y = y'” :
      SetTheoryProposition).univCl
```

`φ` is a formula with one open slot, and `!φ z` puts `z` into this slot. The other free variables of `φ` are parameters, and `.univCl` puts a universal quantifier for each parameter at the very front of this formula. This gives a sentence, in agreement with the convention of the text. Foundation represents variables bound by quantifiers by numbers, so the variables of `φ` cannot be confused with `y` and `y'`. So "$y$ and $y'$ do not occur in $\varphi$" need not be written as a condition. The statements of the other three theorems are sentences without parameters. The sets $a$, $b$, $\mathcal{A}$, $A$ are given by universal quantifiers at the front of the sentence, and "$\mathcal{A}$ is nonempty" is written $\exists c\,(c\in\mathcal{A})$:

```lean
theorem exists_unique_sInter :
    𝗭𝗙 ⊢ (“∀ A, (∃ c, c ∈ A) → ∃! s, ∀ z, z ∈ s ↔ ∀ y ∈ A, z ∈ y” : SetTheorySentence)
```

The two descriptions of item 3 of Theorem 0.2.2 have one declaration each. Item 2 of Theorem 0.2.4 is written as: for every $A$ there is a set $r$ whose elements are exactly the elements of $A$ that do not belong to themselves, and $r\notin A$. This $r$ is $R_A$. It is unique by Theorem 0.2.1, so the declaration says that $R_A\notin A$.

Foundation's `𝗭𝗙` differs from Definition 0.2.1 in four points of formulation. First, the logic of the text counts the equality sign as a logical symbol, and Foundation's formal system does not. The equality axioms (for example $\forall x\,(x=x)$, and that equal sets can replace each other on either side of $\in$ and of $=$) are axioms of this theory. Second, the axiom of extensionality is written $\forall x\,\forall y\,\bigl(x=y\leftrightarrow\forall z\,(z\in x\leftrightarrow z\in y)\bigr)$; the extra direction follows from the equality axioms. Third, the axiom of infinity says that there is a set $I$ with two properties: every set with no elements belongs to $I$, and every successor of every element of $I$ also belongs to $I$. The form in the text says "there is one". By the axiom of extensionality there is only one set with no elements and only one successor of $x$, so the form in the text implies this form. For the converse, $\varnothing$ and $x\cup\{x\}$ have to be constructed with the empty set axiom, the axiom of pairing, and the axiom of union. Fourth, the premise of the axiom schema of replacement requires that every set, not only every element of $X$, correspond to exactly one $y$. Such an axiom follows from the text's axiom for the same formula. Conversely, for a formula $\psi$ and a set $X$, applying Foundation's axiom to the formula $(x\in X\wedge\psi(x,y))\vee(x\notin X\wedge y=x)$, with $X$ as a parameter, gives the text's axiom. The remaining axioms differ from those of the text only in the names of variables and in equivalent rewritings. So the axioms of each theory can be derived from those of the other, and the two theories prove the same sentences. This follows from the argument above and has no Lean proof.

The Lean proofs do not write out derivations line by line in the formal system. Instead, they first prove that a sentence holds in every model of the theory and then obtain provability from the completeness theorem (Theorem 0.1.2); this step cites Foundation's `SetTheory.complete`. Theorems 0.2.1 to 0.2.3 use the theory `𝗭𝗙`, and the argument in its models is the proof in the text, with the axioms it uses supplied by Foundation's lemmas. Theorem 0.2.1 uses the axiom of extensionality (`mem_ext`). Theorem 0.2.2 takes the sets and formulas of the text. Existence comes from the axiom of pairing, the axiom of union, and the axiom schema of separation (`pairing_exists`, `union_exists`, `separation_exists`), and uniqueness from the argument of Theorem 0.2.1. Theorem 0.2.3 obtains $\{x\}$ from the axiom of pairing and then applies the axiom of regularity (`foundation`) to it.

The text says that the proof of Theorem 0.2.4 does not use the axiom of regularity, and the Lean proof settles this point as well. Item 1 is proved in the theory `𝗘𝗤 ℒₛₑₜ`, which contains only the equality axioms, that is, by logic alone. Items 2 and 3 are proved in the theory `𝗘𝗤 ℒₛₑₜ ∪ 𝗦𝗘𝗣`, which contains only the equality axioms and the axiom schema of separation. The set $R_A$ is obtained from the axiom schema of separation, and the rest uses only logic, as in the proof in the text. These axioms are all axioms of `𝗭𝗙`, and from this the results carry over to `𝗭𝗙`. The two declarations for item 3 are:

```lean
theorem no_universal_set_in_sep :
    (𝗘𝗤 ℒₛₑₜ ∪ 𝗦𝗘𝗣 : SetTheory) ⊢ (“¬∃ y, ∀ x, x ∈ y” : SetTheorySentence)

theorem no_universal_set : 𝗭𝗙 ⊢ (“¬∃ y, ∀ x, x ∈ y” : SetTheorySentence)
```

The corresponding declarations for items 1 and 2 are `AC.Sec02.no_set_of_non_self_members_in_logic` and `AC.Sec02.russell_set_not_mem_in_sep`. These two theories do not contain the axiom of regularity, so if the axiom of regularity is removed, Theorem 0.2.4 is still provable.

For each declaration, Lean gives an axiom report, which lists the axioms of Lean that its proof uses directly or indirectly. How to read it is explained in the section "Lean formalization" of Chapter 1. Lean's logic comes with an axiom of choice of its own, `Classical.choice`, and the report of every declaration in this section includes it. It comes from the arguments at the level of Lean. Foundation is built on the mathematical library Mathlib, and the proofs of both use it throughout. Foundation's proof of the completeness theorem also uses it. So the reports cannot show whether a theorem needs the axiom of choice. The declarations in the table do not rely on the reports for this. The statement itself is "`𝗭𝗙` proves a certain sentence", and the axioms of `𝗭𝗙` do not include the axiom of choice. So, by the comparison of the two formulations above, what Lean confirms is what the label [ZF] says: these sentences are provable in ZF.

| Text | Lean declaration | File | Axiom report |
| --- | --- | --- | --- |
| Theorem 0.2.1 | `AC.Sec02.eq_of_same_members` | [AC/Sec02.lean](../lean/AC/Sec02.lean) | has `Classical.choice` |
| Theorem 0.2.2(1) | `AC.Sec02.exists_unique_singleton` | [AC/Sec02.lean](../lean/AC/Sec02.lean) | has `Classical.choice` |
| Theorem 0.2.2(2) | `AC.Sec02.exists_unique_union` | [AC/Sec02.lean](../lean/AC/Sec02.lean) | has `Classical.choice` |
| Theorem 0.2.2(3) | `AC.Sec02.exists_unique_inter`, `AC.Sec02.exists_unique_sdiff` | [AC/Sec02.lean](../lean/AC/Sec02.lean) | has `Classical.choice` |
| Theorem 0.2.2(4) | `AC.Sec02.exists_unique_sInter` | [AC/Sec02.lean](../lean/AC/Sec02.lean) | has `Classical.choice` |
| Theorem 0.2.3 | `AC.Sec02.not_mem_self` | [AC/Sec02.lean](../lean/AC/Sec02.lean) | has `Classical.choice` |
| Theorem 0.2.4(1) | `AC.Sec02.no_set_of_non_self_members` | [AC/Sec02.lean](../lean/AC/Sec02.lean) | has `Classical.choice` |
| Theorem 0.2.4(2) | `AC.Sec02.russell_set_not_mem` | [AC/Sec02.lean](../lean/AC/Sec02.lean) | has `Classical.choice` |
| Theorem 0.2.4(3) | `AC.Sec02.no_universal_set` | [AC/Sec02.lean](../lean/AC/Sec02.lean) | has `Classical.choice` |

## Bibliographic notes

Where the full proofs are found:

- The first-order formulation of the nine axioms: the supplement "Zermelo-Fraenkel Set Theory (ZF)" to the entry "Set Theory" (J. Bagaria, first published 2014, revised 2023) of the *Stanford Encyclopedia of Philosophy* (hereafter SEP). The formulation in the text differs from it only in the names of variables and in equivalent rewritings. The empty set axiom and the axiom schema of replacement follow the formulation of Section 1.3 of A. Karagila, *Axiomatic Set Theory* (lecture notes, version of November 18, 2025). The axiom schema of replacement also agrees with the formulation of Section 10.7 of T. Button, *Set Theory: An Open Introduction* (Open Logic Project, Fall 2021 edition): the premise requires only that each element of $X$ correspond to exactly one $y$. Button's book explains these axioms one by one in chapters 8 to 11, and the form of the axiom of infinity containing only $\in$ is taken from its Section 9.6.
- Theorem 0.2.1: Section 8.2 of Button's book points out that, by the axiom of extensionality, a set fitting such a description is unique if it exists. The SEP supplement "Zermelo-Fraenkel Set Theory (ZF)" points out in turn that the empty set, the unordered pair, the power set, and the union are each unique. The proof in the text is this argument.
- Theorem 0.2.2: Proposition 9.3 and Proposition 9.4 in Section 9.2 and Proposition 9.5 in Section 9.4 of Button's book. For the formulation of the intersection, see section 3 of the supplement "Basic Set Theory" to the SEP entry "Set Theory".
- Theorem 0.2.3: Theorem 1.3 of Karagila's lecture notes; the first part of the proof of Theorem 20.10 of T. Banakh, *Classical Set Theory: Theory of Sets and Classes* (arXiv:2006.01613, version 6, 2026). Both proofs are briefer than the one in the text. For the axiom of regularity ruling out membership cycles and infinite descending membership chains, see the explanation of the axiom of regularity in the SEP supplement "Zermelo-Fraenkel Set Theory (ZF)".
- Theorem 0.2.4: Theorem 8.1 in Section 8.2 and Theorem 9.1 in Section 9.2 of Button's book. The SEP entry "Russell's Paradox" (H. Deutsch, O. Marshall, A. D. Irvine, first published 1995, revised 2026) proves item 2 for every set in section 4, and explains in section 1 that item 1 is a theorem of first-order logic, unrelated to the axioms of set theory.
- Classes and proper classes: Section 1.2 of Karagila's lecture notes. The SEP entry "Set Theory", in section 1, gives the collection of all sets as an example of a proper class.
- The names "successor" and "inductive set": Section 5 of Banakh's book. The overlaps among the axioms: section 2.1 of the SEP entry "Set Theory". The axiom schema of replacement and transfinite recursion: section 1 of the same entry.
- The date of Russell's discovery of the paradox: section 2.1 of the SEP entry "Russell's Paradox", which points out that the exact month of the discovery is unclear.
