# Section 0.1: First-Order Logic

People in a queue tacitly follow three rules. No one is ahead of themselves. If A is ahead of B and B is ahead of C, then A is ahead of C. Of two different people, one is always ahead of the other. From these three rules alone, can one conclude that someone in the queue is at the very front? An ordinary queue of course has such a person. But imagine a queue that stretches forward without end, in which everyone has someone ahead of them. It obeys the same three rules, yet no one is at the very front. So the three rules imply neither "someone is at the front" nor "no one is at the front".

Set theory has the same situation. The axiom of choice of Chapter 1 says that, however many nonempty sets there are, one element can be taken from each of them, all at the same time. The other axioms of set theory (Section 0.2) imply neither this statement nor its negation, provided that those axioms are not themselves contradictory. Part 4 proves this. To say precisely what "can be derived" and "cannot be derived" mean, three questions must be answered. In what symbols are statements written? What does it mean to derive a statement from axioms? What is a "queue" that obeys the axioms in mathematical terms? The standard treatment of these three questions in mathematical logic is called **first-order logic**.

## Languages, formulas, and sentences

The symbols for writing statements are of two kinds. One kind is the logical symbols, shared by all branches of mathematics. The other is the symbols special to one branch, for example $\in$ in set theory and $<$ in the theory of orders.

::: {.definition label="Definition 0.1.1" title="Language"}
A **language** $L$ is a set of nonlogical symbols. Each nonlogical symbol is either a **relation symbol** or a **function symbol**, and comes with a natural number called its **arity**. A function symbol of arity $0$ is called a **constant symbol**. The natural numbers $0,1,2,\dots$ are used here as usual; their construction as sets is in Section 0.4.

All languages share the following logical symbols: the variables $v_0,v_1,v_2,\dots$ (below also written $x,y,z,u$ and so on), the connectives $\neg$ (not), $\wedge$ (and), $\vee$ (or), $\to$ (implies), $\leftrightarrow$ (if and only if), the quantifiers $\forall$ (for every) and $\exists$ (there exists), the equality sign $=$, and parentheses.
:::

The relation symbols and function symbols here are only symbols and do not yet mean anything. Relations and functions themselves are defined in Section 0.3.

::: {.example label="Example 0.1.1" title="Three languages"}
The language of set theory has a single nonlogical symbol, $\in$, a binary relation symbol. The language of orders also has a single binary relation symbol, $<$. The language of arithmetic has the constant symbol $0$, the unary function symbol $S$ (successor), and the binary function symbols $+$ and $\cdot$.
:::

::: {.definition label="Definition 0.1.2" title="Terms and formulas"}
Let $L$ be a language. The **terms** of $L$ are obtained as follows: variables and constant symbols are terms; if $F$ is an $n$-ary function symbol and $t_1,\dots,t_n$ are terms, then $F(t_1,\dots,t_n)$ is a term.

Strings of symbols of the form $t_1=t_2$ and $R(t_1,\dots,t_n)$, where the $t_i$ are terms and $R$ is an $n$-ary relation symbol, are called **atomic formulas**. A binary relation symbol is customarily written between its arguments, as in $x\in y$.

The **formulas** of $L$ are obtained as follows: atomic formulas are formulas; if $\varphi$ and $\psi$ are formulas and $x$ is a variable, then
$$
\neg\varphi,\quad (\varphi\wedge\psi),\quad (\varphi\vee\psi),\quad (\varphi\to\psi),\quad (\varphi\leftrightarrow\psi),\quad \forall x\,\varphi,\quad \exists x\,\varphi
$$
are formulas.
:::

Every formula is a finite string of symbols, obtained from atomic formulas in finitely many steps. The language of set theory has no function symbols and no constant symbols; its only terms are variables, and its atomic formulas are of just two kinds, $x=y$ and $x\in y$.

::: {.example label="Example 0.1.2" title="x is a subset of y"}
The formula
$$
\forall z\,(z\in x\to z\in y)
$$
says that every element of $x$ is an element of $y$, that is, $x$ is a subset of $y$ (subsets and their notation are defined in Section 0.2). It is obtained in three steps: the atomic formulas $z\in x$ and $z\in y$; joining them with $\to$ into $(z\in x\to z\in y)$; putting $\forall z$ in front.
:::

A few conventions apply when formulas are written. A quantifier governs only the one formula immediately after it; for readability this formula is often put in parentheses, for example $\exists z\,z\in y$ is written $\exists z\,(z\in y)$. The outermost parentheses are omitted. Common abbreviations are: $x\neq y$ for $\neg\,x=y$, $x\notin y$ for $\neg\,x\in y$, $\forall x\in y\,\varphi$ for $\forall x\,(x\in y\to\varphi)$, and $\exists x\in y\,\varphi$ for $\exists x\,(x\in y\wedge\varphi)$. How $x\subseteq y$ is treated as a new symbol is explained at the end of this section.

"First-order" refers to the range of the quantifiers. The $x$ in $\forall x$ and $\exists x$ ranges over the objects under discussion, not over subsets of the objects and not over properties of the objects. In set theory the objects under discussion are sets, and a subset of a set is again a set. So "for every subset of $X$" can still be written as a first-order formula $\forall y\,(y\subseteq X\to\cdots)$, where $y\subseteq X$ abbreviates the formula of Example 0.1.2.

Whether what a formula says holds may depend on what some of its variables stand for.

::: {.definition label="Definition 0.1.3" title="Free variables, bound variables, and sentences"}
An occurrence of a variable $x$ in a formula $\varphi$ is called a **bound occurrence** if it lies within some part of $\varphi$ of the form $\forall x\,\psi$ or $\exists x\,\psi$, and a **free occurrence** otherwise. A variable that has a free occurrence in $\varphi$ is called a **free variable** of $\varphi$, and one that has a bound occurrence is called a **bound variable**. A formula without free variables is called a **sentence**.

The notation $\varphi(x_1,\dots,x_n)$ means that the free variables of $\varphi$ are among $x_1,\dots,x_n$. Then $\varphi(t_1,\dots,t_n)$ denotes the formula obtained by replacing the free occurrences of each $x_i$ by the term $t_i$. If some variable of a $t_i$ would then be bound by a quantifier, the variable of that quantifier is first renamed, together with all the occurrences it binds.
:::

![Figure 0.1.1 The construction tree of the formula of Example 0.1.3. The root is the universal quantifier added last, and the two leaves are atomic formulas. The two occurrences of y in the two leaves and the one occurrence of z in a leaf are each joined by a teal curve to the quantifier that binds them. The occurrence of x has no quantifier to connect to and is marked by an underline; x is the only free variable of this formula.](../figures/en/svg/sec01-parse-tree.svg)

::: {.example label="Example 0.1.3" title="Free and bound occurrences"}
The formula
$$
\varphi(x):\quad \forall y\,(y\in x\to\exists z\,(z\in y))
$$
says that every element of $x$ has an element. Figure 0.1.1 draws its construction. Look at the occurrences in the atomic formulas. The variable $y$ occurs twice, both times within the range of $\forall y$, and $z$ occurs once, within the range of $\exists z$. These are all bound occurrences. The variable $x$ occurs once, inside no $\forall x$ or $\exists x$, and this is a free occurrence. So the only free variable of $\varphi$ is $x$, and whether $\varphi$ holds depends on which set $x$ is.

The sentence $\exists x\,\forall y\,\neg\,y\in x$ says "there is a set with no elements". It has no free variables, and there is no need to ask first what some variable stands for.

The same variable can have both bound and free occurrences in one formula. In $\bigl(\exists y\,(y\in x)\bigr)\wedge y\in x$, the quantifier $\exists y$ governs only $(y\in x)$, and $y$ occurs twice in atomic formulas. The first occurrence is within the range of $\exists y$ and is bound. The second is within the range of no quantifier and is free. So the free variables of this formula are $x$ and $y$. Renaming the bound $y$, as in $\bigl(\exists z\,(z\in x)\bigr)\wedge y\in x$, leaves the meaning unchanged and makes the formula harder to misread.
:::

## Proofs, theories, and consistency

::: {.definition label="Definition 0.1.4" title="Theories and formal proofs"}
A **theory** in a language $L$ is a set of sentences of $L$; its sentences are called the axioms of the theory.

Fix a set of logical axioms and rules of inference, for example "from $\varphi$ and $\varphi\to\psi$, obtain $\psi$". A **formal proof** in a theory $T$ is a finite sequence of formulas. Each formula in it is a logical axiom, or an axiom of $T$, or is obtained by a rule of inference from formulas that come before it in the sequence. If some formal proof has $\varphi$ as its last formula, one says that $T$ proves $\varphi$, or that $\varphi$ is **provable** in $T$, written $T\vdash\varphi$; otherwise one writes $T\nvdash\varphi$.
:::

There are several common ways to fix the logical axioms and rules of inference. The definition above is written for a **Hilbert-style system**: many logical axioms, few rules of inference, and a proof is a list of formulas. **Natural deduction** and the **sequent calculus** have almost no logical axioms and many rules; in a proof one may first make an assumption and, after deriving a conclusion, discharge it. The different systems prove the same sentences; the reason is given after Theorem 0.1.2. Whichever system is used, formal proofs have three properties that are used again and again later:

1. A formal proof is a finite string of symbols.
2. Given a sequence of formulas, whether it is a formal proof in $T$ can be checked mechanically, line by line, provided one can recognize which sentences are axioms of $T$.
3. A formal proof uses only finitely many axioms of $T$. So $T\vdash\varphi$ if and only if some finite subset $T_0$ of $T$ has $T_0\vdash\varphi$; finite and infinite sets are defined in Section 0.5.

The theory obtained by adding a sentence $\sigma$ to a theory $T$ is written $T+\sigma$. ZF, the axiom system of set theory, is a theory in the language of set theory; its axioms are listed in Section 0.2. Its separation schema and replacement schema have one axiom for each formula, so ZF has infinitely many axioms. $\mathrm{ZFC}$ is $\mathrm{ZF}+\mathrm{AC}$, where AC is the sentence that expresses the axiom of choice of Chapter 1.

The title of every theorem in this book ends with a label, which names the weakest choice principle known to suffice for proving it. There are five labels: [ZF], [countable choice], [dependent choice], [ultrafilter lemma], [axiom of choice]. The label [ZF] says $\mathrm{ZF}\vdash\sigma$, where $\sigma$ is the sentence obtained by writing the theorem in the language of set theory; no choice principle is needed. The label [ultrafilter lemma] says that ZF together with the ultrafilter lemma proves $\sigma$, and likewise for [countable choice] and [dependent choice]. These three principles are all stated in Chapter 7, and the meaning of "countable" is given in Section 0.5. The label [axiom of choice] says $\mathrm{ZFC}\vdash\sigma$. A label does not itself say that weaker principles do not suffice. When it is not known whether a weaker one suffices, the label names the principle used by the cited proof, and the chapter says so. A statement equivalent to the axiom of choice is labeled [axiom of choice · equivalent]; Chapter 1 explains what this means.

::: {.example label="Example 0.1.4" title="The three axioms of order"}
The three rules of the queue at the beginning, written in the language of orders, are three sentences:
$$
\begin{aligned}
&(\mathrm{O1})\quad \forall x\,\neg\,x<x,\\
&(\mathrm{O2})\quad \forall x\,\forall y\,\forall z\,\bigl((x<y\wedge y<z)\to x<z\bigr),\\
&(\mathrm{O3})\quad \forall x\,\forall y\,(x<y\vee x=y\vee y<x).
\end{aligned}
$$
Write $T_<$ for the theory consisting of them. Section 0.3 calls a relation that satisfies these three a strict linear order.

$T_<$ proves $\forall x\,\forall y\,(x<y\to\neg\,y<x)$. The argument: suppose $x<y$ and $y<x$; by (O2), $x<x$, which contradicts (O1). This argument is written in natural language, and each of its steps can be expanded into several lines of a formal proof. The proofs written in mathematics are all arguments of this kind.
:::

The existential elimination that Chapter 1 speaks of is a rule of inference of natural deduction. Suppose that $\exists x\,\varphi(x)$ has been proved, and that $\psi$ has been derived under the assumption $\varphi(c)$. Here $c$ is a new name that occurs neither in $\varphi(x)$, nor in $\psi$, nor in the other assumptions. Then $\psi$ has been proved, and the assumption $\varphi(c)$ is discharged. In a Hilbert-style system it is not one of the original rules, but it can be derived from the axioms and rules.

::: {.definition label="Definition 0.1.5" title="Consistency"}
A theory $T$ is called **consistent** if there is no sentence $\sigma$ with $T\vdash\sigma$ and $T\vdash\neg\sigma$; otherwise $T$ is called inconsistent.
:::

Any sentence can be derived from $\sigma$ and $\neg\sigma$, so an inconsistent theory proves every sentence. Hence $T$ is consistent if and only if some sentence cannot be proved from $T$. For example, $T_<+\exists x\,(x<x)$ is inconsistent: from (O1) one can prove $\neg\exists x\,(x<x)$, the negation of the added sentence.

A conversion between consistency and provability is used often: $T\nvdash\sigma$ if and only if $T+\neg\sigma$ is consistent. If $T\vdash\sigma$, then $T+\neg\sigma$ proves both $\sigma$ and $\neg\sigma$ and is inconsistent. Conversely, if $T+\neg\sigma$ is inconsistent, that is, a contradiction has been derived from the assumption $\neg\sigma$, then by proof by contradiction $T\vdash\sigma$. Proof by contradiction is a rule of inference in natural deduction and can be derived in a Hilbert-style system.

## Structures and models

A queue at the beginning is a group of people together with the relation "who stands ahead of whom". In general, a structure for a language is a set together with an interpretation of each nonlogical symbol. A structure in which all the axioms of a theory hold is a model of that theory.

::: {.definition label="Definition 0.1.6" title="Structure"}
A **structure** $\mathcal{M}$ for a language $L$ consists of a nonempty set $M$ and the following interpretations: each $n$-ary relation symbol $R$ is interpreted as an $n$-ary relation $R^{\mathcal{M}}\subseteq M^n$ on $M$; each $n$-ary function symbol $F$ as a function $F^{\mathcal{M}}\colon M^n\to M$; each constant symbol $c$ as an element $c^{\mathcal{M}}\in M$. The set $M$ is called the **domain** of $\mathcal{M}$. The equality sign is always interpreted as equality on $M$.
:::

Here $M^n$ is the set of all $n$-tuples of elements of $M$; relations and functions are defined in Section 0.3. When a language has only finitely many symbols, a structure is written as its domain followed by the interpretations. Examples for the language of orders are the structures $(\{1,2,3\},<)$ and $(\mathbb{Z},<)$, where $\mathbb{Z}$ is the set of all integers and $<$ is the usual less-than relation. The construction of the integers is in Section 0.4; here only their order is used. A structure need not satisfy any axioms: $(\{1,2,3\},\le)$ is also a structure for the language of orders.

![Figure 0.1.2 Two structures for the language of set theory, drawn as directed graphs: an arrow from p to q means that p belongs to q in the structure. The structure on the left has three points; no arrow points into point 0, which has no elements in this structure. The structure on the right has a single point, with an arrow from it back to itself. The sentence "there is an element with no elements" holds on the left and does not hold on the right.](../figures/en/svg/sec01-membership-graphs.svg)

::: {.example label="Example 0.1.5" title="Structures for the language of set theory"}
A structure for the language of set theory consists of a nonempty set $M$ and a binary relation $E$ on $M$, and the symbol $\in$ is interpreted as $E$. The relation $E$ need not be the true membership relation. Figure 0.1.2 draws such structures as directed graphs, with an arrow from $p$ to $q$ when $(p,q)\in E$. The structure $\mathcal{M}_1$ on the left has domain $\{0,1,2\}$ and $E=\{(0,1),(0,2),(1,2)\}$. The structure $\mathcal{M}_2$ on the right has domain $\{a\}$ and $E=\{(a,a)\}$; in it, $a$ belongs to itself.

The set of natural numbers with its less-than relation, $(\mathbb{N},<)$, is also a structure for the language of set theory. In this structure $x\in y$ means $x<y$, so the "elements" of $n$ are exactly the natural numbers smaller than $n$.
:::

::: {.definition label="Definition 0.1.7" title="Satisfaction"}
Let $\mathcal{M}$ be a structure for $L$, $\varphi(x_1,\dots,x_n)$ a formula, and $a_1,\dots,a_n\in M$. First the values of terms are defined. The value of $x_i$ is $a_i$, the value of a constant symbol $c$ is $c^{\mathcal{M}}$, and the value of $F(t_1,\dots,t_k)$ is the value of $F^{\mathcal{M}}$ at the values of the $t_j$. Then $\mathcal{M}\models\varphi[a_1,\dots,a_n]$ is defined by recursion on the construction of formulas; it is read "$\mathcal{M}$ **satisfies** $\varphi$ at $a_1,\dots,a_n$", or "$\varphi$ holds in $\mathcal{M}$ for $a_1,\dots,a_n$":

1. $t_1=t_2$ holds if and only if the values of the two terms are equal; $R(t_1,\dots,t_k)$ holds if and only if the $k$-tuple of the values of the terms belongs to $R^{\mathcal{M}}$.
2. $\neg\varphi$ holds if and only if $\varphi$ does not hold; $\varphi\wedge\psi$ holds if and only if both hold; $\varphi\vee\psi$ holds if and only if at least one holds; $\varphi\to\psi$ holds if and only if $\varphi$ does not hold or $\psi$ holds; $\varphi\leftrightarrow\psi$ holds if and only if both hold or neither holds.
3. $\forall y\,\varphi$ holds if and only if, for every $b\in M$, $\varphi$ holds when $y$ takes the value $b$; $\exists y\,\varphi$ holds if and only if there is some $b\in M$ such that $\varphi$ holds when $y$ takes the value $b$.

A sentence has no free variables, and no values need to be given to variables. That a sentence $\sigma$ holds in $\mathcal{M}$ is written $\mathcal{M}\models\sigma$.
:::

Item 3 is where "first-order" gets its meaning: the quantifiers range only over the elements of the domain $M$.

In $\mathcal{M}_1$ of Figure 0.1.2 the sentence $\exists x\,\forall y\,\neg\,y\in x$ holds: take $x$ to be $0$; none of the three points has an arrow to $0$. In $\mathcal{M}_2$ it does not hold: the only point, $a$, has an arrow to itself. In $(\mathbb{N},<)$ it holds: take $x$ to be $0$. The formula $\varphi(x)$ of Example 0.1.3 holds in $\mathcal{M}_1$ for $0$, because $0$ has no elements: there is nothing to check, and the condition is satisfied vacuously. It does not hold for $1$ and $2$, because both have the element $0$, and $0$ has no elements.

::: {.definition label="Definition 0.1.8" title="Models and logical consequence"}
If every axiom of a theory $T$ holds in a structure $\mathcal{M}$, then $\mathcal{M}$ is called a **model** of $T$. If a sentence $\sigma$ holds in every model of $T$, then $\sigma$ is called a **logical consequence** of $T$, written $T\models\sigma$.
:::

The one symbol $\models$ has two uses. With a structure on its left, it says that a sentence holds in that structure. With a theory on its left, it says that a sentence holds in every model of that theory.

Figure 0.1.3 draws two models of the three axioms of order: the three numbers $1$, $2$, $3$, and all the integers.

![Figure 0.1.3 Two models of the three axioms of order. On the left are three points 1, 2, 3 in a row, from smallest to largest, left to right; the teal point 1 has no point before it. On the right are all the integers, extending without end in both directions; every point has a point before it. Both structures satisfy the three axioms. The sentence "some element has no element smaller than it" holds on the left and does not hold on the right.](../figures/en/svg/sec01-two-models.svg)

::: {.example label="Example 0.1.6" title="Models of the axioms of order"}
$(\{1,2,3\},<)$ and $(\mathbb{Z},<)$ are both models of the theory $T_<$ of Example 0.1.4. $(\{1,2,3\},\le)$ is not, because $1\le 1$, so (O1) does not hold.

The sentence $\sigma_{\min}:\ \exists x\,\forall y\,\neg\,y<x$ says "some element has no element smaller than it". It holds in $(\{1,2,3\},<)$: take $x$ to be $1$. It does not hold in $(\mathbb{Z},<)$, because every integer $x$ has $x-1<x$. These two models are the two queues of the beginning, drawn in Figure 0.1.3.
:::

A model of ZF is a nonempty set $M$ together with a binary relation $E$ on $M$ such that every axiom of ZF holds in $(M,E)$. The arguments of Part 4 use such models, and structures that satisfy only finitely many of the axioms (Chapter 15).

## The completeness theorem and the compactness theorem

The notation $T\vdash\sigma$ says that a certain finite string of symbols exists, a formal proof of $\sigma$. The notation $T\models\sigma$ says that $\sigma$ holds in every model of $T$. There may be infinitely many models, and the domain of a model may have infinitely many elements. The two definitions are entirely different. The theorems below say that for first-order logic they amount to the same thing.

The titles of the next few theorems carry [ZF] and [ultrafilter lemma]. These theorems speak of formulas, formal proofs, and structures, and they too can be written as sentences of the language of set theory. Languages, theories, and structures are sets to begin with. Formulas and formal proofs are finite strings of symbols. If each symbol is represented by a set, a string of symbols is a finite sequence of these sets, which is again a set. So one can ask whether ZF proves these theorems.

First, one direction: a sentence that can be proved holds in every model.

::: {.theorem label="Theorem 0.1.1" title="Soundness theorem [ZF]"}
Let $T$ be a theory and $\sigma$ a sentence. If $T\vdash\sigma$, then $T\models\sigma$. In particular, a theory that has a model is consistent.
:::

This theorem is called the **soundness theorem**.

**Proof idea.** Induction along the formal proof, line by line. The formulas in a formal proof can have free variables; such a formula is said to hold when it holds for all values of its variables. Every logical axiom holds in every structure, and every axiom of $T$ holds in every model of $T$. Every rule of inference passes "holds in every model of $T$" from its premises to its conclusion. The second sentence follows from the first. If $\mathcal{M}$ is a model of $T$ and $T$ proves both $\sigma$ and $\neg\sigma$, then $\sigma$ and $\neg\sigma$ both hold in $\mathcal{M}$, which is impossible. The proof makes no selection at all.

The converse says that $T$ proves every sentence that holds in every model of $T$. Whether its proof needs a choice principle depends on the size of the language. A language with only finitely many or countably infinitely many nonlogical symbols is called a **countable language**; countability is defined in Section 0.5. The language of set theory and the languages of Example 0.1.1 are all countable.

::: {.theorem label="Theorem 0.1.2" title="Completeness theorem, countable language [ZF]"}
Let $L$ be a countable language. Every consistent theory in $L$ has a model. Equivalently: for every theory $T$ in $L$ and every sentence $\sigma$, if $T\models\sigma$, then $T\vdash\sigma$.
:::

::: {.theorem label="Theorem 0.1.3" title="Completeness theorem, any language [ultrafilter lemma]"}
Let $L$ be any language. Every consistent theory in $L$ has a model. Equivalently: for every theory $T$ in $L$ and every sentence $\sigma$, if $T\models\sigma$, then $T\vdash\sigma$.
:::

These two theorems are called the **completeness theorem**. The two formulations are equivalent, because $T\models\sigma$ says that $T+\neg\sigma$ has no model, and by the conversion above, $T\vdash\sigma$ says that $T+\neg\sigma$ is inconsistent. So the first formulation, applied to $T+\neg\sigma$, gives the second. Conversely, if $T$ has no model, then every sentence is a logical consequence of $T$. By the second formulation $T$ then proves every sentence, so $T$ is inconsistent.

**Proof idea.** There are three steps. First, add new constant symbols to the language. Each sentence of the form $\exists x\,\varphi(x)$ gets a new constant symbol $c$ of its own, a witness to the existence, together with the axiom $\exists x\,\varphi(x)\to\varphi(c)$. The new language has new existential sentences, so this is repeated, countably infinitely many rounds in all. Each new constant symbol is determined by the sentence it witnesses; this step makes no arbitrary selection, and it preserves consistency. Second, extend the resulting theory to a consistent **complete theory**, that is, one that contains, for each sentence, the sentence or its negation. Third, build the model. The elements of the domain are the terms without variables, two terms being regarded as the same element when the theory proves them equal. An atomic sentence holds if and only if it belongs to the theory. Then prove by induction on the construction of formulas that a sentence holds in this structure if and only if it belongs to the theory.

When the language is countable, all its sentences can be listed as $\sigma_0,\sigma_1,\sigma_2,\dots$, and the second step goes through them one at a time in this order. If the theory stays consistent when $\sigma_n$ is added, $\sigma_n$ is added; otherwise $\neg\sigma_n$ is added. Every step is determined by a rule, so Theorem 0.1.2 is provable in ZF. When the language is uncountable, the sentences cannot be listed in this way, and in general the second step uses the ultrafilter lemma. In ZF, Theorem 0.1.3 is equivalent to the ultrafilter lemma, which is treated in Chapter 7.

By Theorem 0.1.1 and Theorem 0.1.2, for theories in a countable language, $T\vdash\sigma$ and $T\models\sigma$ are the same thing, and so are "$T$ is consistent" and "$T$ has a model". The common formal systems all satisfy these two theorems, so for countable languages they prove the same sentences, exactly the logical consequences of $T$. The conclusion is the same when the language is uncountable, because a formal proof contains only finitely many symbols and can be compared within the finite language of those symbols.

A formal proof uses only finitely many axioms. From this and the completeness theorem it follows that whether a theory has a model depends only on its finite subsets. This conclusion is what the next two theorems say.

::: {.theorem label="Theorem 0.1.4" title="Compactness theorem, countable language [ZF]"}
Let $L$ be a countable language and $T$ a theory in $L$. If every finite subset of $T$ has a model, then $T$ has a model.
:::

::: {.theorem label="Theorem 0.1.5" title="Compactness theorem, any language [ultrafilter lemma]"}
Let $L$ be any language and $T$ a theory in $L$. If every finite subset of $T$ has a model, then $T$ has a model.
:::

These two theorems are called the **compactness theorem**.

**Proof idea.** They follow from the completeness theorem. If $T$ has no model, then $T$ is inconsistent by the completeness theorem. A formal proof of a contradiction uses only finitely many axioms, which form an inconsistent finite subset. By the soundness theorem this subset has no model. In ZF, Theorem 0.1.5 is also equivalent to the ultrafilter lemma (Chapter 7).

::: {.example label="Example 0.1.7" title="Finiteness cannot be expressed by sentences"}
Take the language with no nonlogical symbols, in which only the equality sign is available. For $n\ge 2$, the sentence
$$
\sigma_n:\quad \exists x_1\cdots\exists x_n\bigwedge_{1\le i<j\le n}x_i\neq x_j
$$
says that the domain has at least $n$ elements, where $\bigwedge$ joins the finitely many listed formulas with $\wedge$. The models of the theory $\{\sigma_2,\sigma_3,\dots\}$ are exactly the structures whose domain has infinitely many elements.

But there is no set of sentences $\Lambda$ that holds in exactly the structures with a finite domain. Suppose there were such a $\Lambda$. Every finite subset of the theory $\Lambda\cup\{\sigma_2,\sigma_3,\dots\}$ contains only finitely many $\sigma_n$; let $N$ be the largest index among them ($N=2$ if it contains no $\sigma_n$). A structure whose domain has exactly $N$ elements satisfies $\Lambda$ and these $\sigma_n$, so it is a model of this subset. By Theorem 0.1.4 the whole theory has a model. The domain of this model has infinitely many elements, yet it satisfies $\Lambda$, a contradiction. The language is countable, so this argument is carried out in ZF.
:::

The completeness theorem was proved by Gödel in his doctoral dissertation of 1929. The paper he published in 1930 gives the same theorem and also states the compactness theorem for the countable case. Mal'cev extended the compactness theorem in 1936 to the case of arbitrarily many symbols. The proof idea above comes from Henkin's paper of 1949, which builds a model out of the language's own symbols.

## Independence

::: {.definition label="Definition 0.1.9" title="Independence"}
Let $T$ be a theory and $\sigma$ a sentence. If $T\nvdash\sigma$ and $T\nvdash\neg\sigma$, then $\sigma$ is said to be **independent of** $T$.
:::

By the conversion above, the first condition, $T\nvdash\sigma$, says that $T+\neg\sigma$ is consistent, and the second, $T\nvdash\neg\sigma$, says that $T+\neg\neg\sigma$ is consistent. Since $\neg\neg\sigma$ and $\sigma$ are provably equivalent, the second condition just says that $T+\sigma$ is consistent. Thus $\sigma$ is independent of $T$ if and only if $T+\neg\sigma$ and $T+\sigma$ are both consistent. An inconsistent theory proves every sentence, so if some sentence is independent of $T$, then $T$ itself must be consistent.

The most direct way to show that a sentence is independent of a theory is to give two models of the theory, one in which the sentence holds and one in which it does not.

::: {.theorem label="Theorem 0.1.6" title="Proving independence with two models [ZF]"}
Let $T$ be a theory and $\sigma$ a sentence.

1. If $T$ has a model in which $\sigma$ holds and a model in which $\neg\sigma$ holds, then $\sigma$ is independent of $T$.
2. If the language of $T$ is countable and $\sigma$ is independent of $T$, then two such models exist.
:::

::: {.proof}
(1) Let $\mathcal{M}\models\sigma$ and $\mathcal{N}\models\neg\sigma$, both models of $T$. If $T\vdash\sigma$, then by Theorem 0.1.1 $\sigma$ holds in $\mathcal{N}$, which contradicts that $\neg\sigma$ holds in $\mathcal{N}$. So $T\nvdash\sigma$. Likewise, if $T\vdash\neg\sigma$, then $\neg\sigma$ holds in $\mathcal{M}$, a contradiction. So $T\nvdash\neg\sigma$.

(2) By the remark after Definition 0.1.9, $T+\neg\sigma$ and $T+\sigma$ are both consistent. By Theorem 0.1.2 each has a model; both are models of $T$, the first one a model in which $\neg\sigma$ holds, the second one a model in which $\sigma$ holds.
:::

::: {.example label="Example 0.1.8" title="The person at the front"}
Example 0.1.6 gave two models of $T_<$: $\sigma_{\min}$ holds in $(\{1,2,3\},<)$, and $\neg\sigma_{\min}$ holds in $(\mathbb{Z},<)$; see Figure 0.1.3. By Theorem 0.1.6, $\sigma_{\min}$ is independent of $T_<$. This answers the question of the beginning: the three rules of the queue cannot decide whether someone stands at the very front.
:::

By Definition 0.1.9, "the axiom of choice is independent of ZF" says that $\mathrm{ZF}+\mathrm{AC}$ and $\mathrm{ZF}+\neg\mathrm{AC}$ are both consistent, from which it follows that ZF itself is consistent. What Part 4 proves is a conclusion with a premise: if ZF is consistent, then the axiom of choice is independent of ZF. In a proof in ZF this premise cannot be removed; the reason is Gödel's second incompleteness theorem. Let $T$ be a theory in the language of set theory that contains all the axioms of ZF, and suppose that the axioms of $T$ can be recognized mechanically. The theorem says that if $T$ is consistent, then $T$ does not prove the usual rendering of "$T$ is consistent" in the language of set theory. ZF and ZFC, and the theories obtained from them by adding finitely many sentences, all satisfy these two conditions. Take $T$ to be ZF: if ZF is consistent, it cannot prove "ZF is consistent". Hence it cannot prove without the premise that the axiom of choice is independent of ZF. This book does not prove the theorem; the source is given in the bibliographic notes.

The language of set theory is countable, so by Theorem 0.1.1 and Theorem 0.1.2 "consistent" can be replaced by "has a model". The conclusion of Part 4 can therefore also be stated as: if ZF has a model, then $\mathrm{ZF}+\mathrm{AC}$ and $\mathrm{ZF}+\neg\mathrm{AC}$ both have models. The proof, however, does not build these two models directly from a given model of ZF. It turns a formal proof of a contradiction from the new theory, by a definite procedure, into a formal proof of a contradiction from ZF. For this, Chapter 16 uses a class given by a formula (Section 0.2), and Chapter 18 uses models that satisfy only finitely many axioms. Chapter 15 discusses in detail what such a proof of relative consistency actually proves.

## Definitional extensions

The language of set theory has only one symbol, $\in$, yet the book writes $\subseteq$, $\varnothing$, $\{a,b\}$, $\bigcup\mathcal{A}$, $\mathcal{P}(X)$ all the time; their meanings are given in Section 0.2. Each of these notations can be added to the language as a new symbol. After they are added, the theory proves the same sentences of the old language as before.

::: {.example label="Example 0.1.9" title="Subset and empty set"}
Subsets and the empty set are defined in Section 0.2; here their notations are added to the language. First add the binary relation symbol $\subseteq$, with the axiom
$$
\forall x\,\forall y\,\bigl(x\subseteq y\leftrightarrow\forall z\,(z\in x\to z\in y)\bigr).
$$

Then add the constant symbol $\varnothing$. This requires knowing first that ZF proves that exactly one set has no elements. Existence comes from the empty set axiom. Uniqueness comes from the axiom of extensionality: two sets that both have no elements have the same elements, and so are equal (both axioms are in Section 0.2). The axiom for $\varnothing$ is $\forall y\,\neg\,y\in\varnothing$.

The sentence $\forall x\,(\varnothing\subseteq x)$ of the new language can be translated back into a sentence containing only $\in$, for example
$$
\forall x\,\exists u\,\bigl(\forall y\,\neg\,y\in u\wedge\forall z\,(z\in u\to z\in x)\bigr).
$$
:::

"Exactly one" is written $\exists!$: $\exists!y\,\psi(y)$ abbreviates $\exists y\,\bigl(\psi(y)\wedge\forall y'\,(\psi(y')\to y'=y)\bigr)$, where $y'$ is a variable that does not occur in $\psi$.

::: {.definition label="Definition 0.1.10" title="Definitional extension"}
Let $T$ be a theory in a language $L$. There are two ways of adding a new symbol.

First, let $\varphi(x_1,\dots,x_n)$ be a formula of $L$ and $R$ a new $n$-ary relation symbol. The **defining axiom** of $R$ is
$$
\forall x_1\cdots\forall x_n\,\bigl(R(x_1,\dots,x_n)\leftrightarrow\varphi(x_1,\dots,x_n)\bigr).
$$

Second, let $\psi(x_1,\dots,x_n,y)$ be a formula of $L$ with $T\vdash\forall x_1\cdots\forall x_n\,\exists!y\,\psi(x_1,\dots,x_n,y)$, and $F$ a new $n$-ary function symbol (a constant symbol when $n=0$). The defining axiom of $F$ is
$$
\forall x_1\cdots\forall x_n\,\psi\bigl(x_1,\dots,x_n,F(x_1,\dots,x_n)\bigr).
$$

Adding one such new symbol to $L$ and its defining axiom to $T$ gives a theory $T'$ in the language $L'$. A theory obtained from $T$ by finitely many or countably infinitely many such additions, each of which may use the symbols added before it, is called a **definitional extension** of $T$.
:::

The next theorem says that new symbols added in this way are only a convenience in writing. The sentences of the old language that can be proved stay the same, and every formula with the new symbol can be rewritten as one without it.

::: {.theorem label="Theorem 0.1.7" title="Definitional extensions add no strength [ZF]"}
Let $L$ be a countable language, and let $T'$ be obtained from a theory $T$ in $L$ by adding one new symbol as in Definition 0.1.10.

1. For every sentence $\sigma$ of $L$, $T'\vdash\sigma$ if and only if $T\vdash\sigma$. In particular, $T'$ is consistent if and only if $T$ is consistent.
2. For every formula $\theta'$ of $L'$ there is a formula $\theta$ of $L$ with the same free variables as $\theta'$ such that $T'$ proves $\theta'$ and $\theta$ equivalent.
:::

Item 1 says that $T'$ is a **conservative extension** of $T$: every sentence of the old language that the new theory proves, the old theory proves too. Item 2 says that the new symbol can always be eliminated.

**Proof idea.** In item 1, the "if" direction holds because the axioms of $T$ are all axioms of $T'$. For the other direction, expand each model $\mathcal{M}$ of $T$ to a structure $\mathcal{M}'$ for $L'$. The symbol $R$ is interpreted as the relation that $\varphi$ defines in $\mathcal{M}$. The value of $F$ at $(a_1,\dots,a_n)$ is the unique $b$ that makes $\psi$ hold; by Theorem 0.1.1, $\mathcal{M}$ does contain exactly one such $b$. The structure $\mathcal{M}'$ is a model of $T'$. If $T'\vdash\sigma$, then by Theorem 0.1.1 $\sigma$ holds in $\mathcal{M}'$; $\sigma$ contains no new symbol, so $\sigma$ holds in $\mathcal{M}$. Hence $T\models\sigma$, and by Theorem 0.1.2, $T\vdash\sigma$.

For item 2, a relation symbol is handled by replacing $R(t_1,\dots,t_n)$ with $\varphi(t_1,\dots,t_n)$. For a function symbol, each atomic formula $\chi(F(t_1,\dots,t_n))$ that contains $F(t_1,\dots,t_n)$ is replaced, starting from the innermost $F$, by $\exists z\,\bigl(\psi(t_1,\dots,t_n,z)\wedge\chi(z)\bigr)$, where $z$ is an unused variable. In both cases the bound variables are renamed before the substitution so that they differ from the variables in the $t_i$. If the defining formula does not contain some $x_i$, the conjunct $t_i=t_i$ is added so that no free variable is lost.

The theorem assumes a countable language so that the proof of item 1 can cite Theorem 0.1.2 directly. The assumption can be dropped: the theorem has a proof that does not go through models and holds for any language; the source is given in the bibliographic notes. When several symbols are added step by step, the theorem is applied step by step. When there are infinitely many steps, a formal proof uses only finitely many defining axioms, which reduces this to the case of finitely many steps.

Uniqueness is used in item 2. If only $T\vdash\forall x_1\cdots\forall x_n\,\exists y\,\psi$ is known, adding $F$ and the axiom $\forall x_1\cdots\forall x_n\,\psi(x_1,\dots,x_n,F(x_1,\dots,x_n))$ still gives a conservative extension, but in general $F$ cannot be eliminated. Then there may be more than one $y$ that makes $\psi$ hold. The formula $\chi(F(t_1,\dots,t_n))$ says that the one singled out by $F$ satisfies $\chi$. The formula $\exists z\,\bigl(\psi(t_1,\dots,t_n,z)\wedge\chi(z)\bigr)$ says that one of them satisfies $\chi$. The two are no longer equivalent. With uniqueness, the value of $F$ is determined by the formula $\psi$, and every sentence containing $F$ can be rewritten with $\psi$.

The axiom of pairing, the axiom of union, the power set axiom, the separation schema, and the replacement schema of Section 0.2 all give sets that are uniquely determined by formulas. For example, ZF proves $\forall a\,\forall b\,\exists!p\,\forall z\,(z\in p\leftrightarrow z=a\vee z=b)$, so the binary function symbol $\{a,b\}$ can be introduced by the second way of Definition 0.1.10. Some notations carry a premise. The set given by the replacement schema requires that the given formula determine exactly one object for each element, and $\bigcap\mathcal{A}$ of Section 0.2 requires $\mathcal{A}$ to be nonempty. Such a notation is used only where its premise holds. To apply Definition 0.1.10, one can stipulate that it denotes $\varnothing$ when the premise fails. The "exactly one" that Definition 0.1.10 requires then holds for every tuple of parameters. This stipulation affects no theorem that uses the notation.

By Theorem 0.1.7, the theorems written with these notations can all be translated back into sentences containing only $\in$. The sentences containing only $\in$ that ZF can prove do not become more numerous. The axiom of choice of Chapter 1 only asserts that a choice function exists and gives no formula that determines it uniquely. So a choice function does not get a notation that can be eliminated in this way.

## Lean formalization

All seven theorems of this section have Lean proofs. The statements are built on Foundation, Lean's library of mathematical logic; when its names are mentioned below, the leading `FFL.FirstOrder.` or `FFL.` is omitted. A language is `L : Language`, a sentence is `Sentence L`, and a theory `Theory L` is a set of sentences. The notation `T ⊢ σ` is provability in Foundation's sequent calculus. Consistency and independence are `Entailment.Consistent T` and `Entailment.Independent T σ`. Foundation defines consistency as some sentence being unprovable; the remark after Definition 0.1.5 explains that this is equivalent to the definition in the text. In Lean every object belongs to a type, and a type can be thought of as a set. The domain of a structure is a nonempty type `M`, and the interpretation of the symbols is `Tarski.Structure L M`. The notation `M↓[L] ⊧ σ` says that $\sigma$ holds in this structure, and `M↓[L] ⊧* T` says that it is a model of $T$.

The statements differ from the text in three points of formulation. First, Foundation's formal system does not count the equality sign as a logical symbol. The statements give the language an equality symbol (`[L.Eq]`) and consider only structures that interpret it as equality (`[Tarski.Structure.Eq L M]`). A theory of the text corresponds to a theory that proves the equality axioms `𝗘𝗤 L` (`[𝗘𝗤 L ⪯ T]`). The completeness theorem, item 2 of Theorem 0.1.6, and Theorem 0.1.7 carry this hypothesis; the other items hold for every theory. Second, a countable language is written `[L.Encodable]`, which gives, for each arity, an encoding of the symbols of that arity by natural numbers. Together these encodings give an encoding of all the nonlogical symbols, which corresponds to a countable language in the text. Third, Lean's types are arranged in many levels: `Type 0`, `Type 1`, and so on. The models in the conclusions lie in the level `Type u` of the language's symbols. The soundness theorem holds for models of any level, and the models in the hypotheses of the compactness theorem and of item 1 of Theorem 0.1.6 may lie in any level. The second formulation of the completeness theorem requires only that $\sigma$ hold in every model in `Type u`. This hypothesis is weaker than the text's, so the statement is stronger. Below are the statements of Theorem 0.1.2 and of item 1 of Theorem 0.1.6.

```lean
theorem completeness_countable [L.Encodable] (T : Theory L) [𝗘𝗤 L ⪯ T]
    (hT : Entailment.Consistent T) :
    ∃ (M : Type u) (_ : Nonempty M) (_ : Tarski.Structure L M) (_ : Tarski.Structure.Eq L M),
      M↓[L] ⊧* T

theorem independent_of_models (T : Theory L) (σ : Sentence L)
    (hσ : ∃ (M : Type v) (_ : Nonempty M) (_ : Tarski.Structure L M)
      (_ : Tarski.Structure.Eq L M), M↓[L] ⊧* T ∧ M↓[L] ⊧ σ)
    (hnσ : ∃ (N : Type w) (_ : Nonempty N) (_ : Tarski.Structure L N)
      (_ : Tarski.Structure.Eq L N), N↓[L] ⊧* T ∧ N↓[L] ⊧ ∼σ) :
    Entailment.Independent T σ
```

In Theorem 0.1.7 the new symbol is taken from a language `RelSymbol n` or `FuncSymbol n` that has only this one symbol. Item 1 for a function symbol reads as follows.

```lean
theorem conservative_function [L.Encodable] (T : Theory L) [𝗘𝗤 L ⪯ T] (n : ℕ)
    (ψ : Semisentence L (n + 1)) (hψ : T ⊢ ∀¹* (∃¹! ψ)) :
    let ι := Language.Hom.add₁ L (FuncSymbol.{u} n)
    let F : Semiterm (L.add (FuncSymbol.{u} n)) Empty n :=
      Semiterm.func ((Language.Hom.add₂ L (FuncSymbol.{u} n)).func ⟨⟨rfl⟩⟩) (fun i => #i)
    let T' : Theory (L.add (FuncSymbol.{u} n)) :=
      insert (∀¹* (Semiformula.lMap ι ψ).subst (F :> fun i => #i)) (T.lMap ι ∪ 𝗘𝗤 _)
    (∀ σ : Sentence L, T' ⊢ Semiformula.lMap ι σ ↔ T ⊢ σ) ∧
      (Entailment.Consistent T' ↔ Entailment.Consistent T)
```

Foundation writes the variables to be bound by outer quantifiers as numbered `#0`, `#1`, and so on, and `Semisentence L k` is a formula containing only $k$ such variables. The formula $\psi(x_1,\dots,x_n,y)$ is written `Semisentence L (n + 1)`, where $y$ is `#0`, and `∀¹* (∃¹! ψ)` is $\forall x_1\cdots\forall x_n\,\exists!y\,\psi$. The map `ι` regards the sentences of $L$ as sentences of the new language, and `F` is the new symbol applied to $x_1,\dots,x_n$. The expression `(Semiformula.lMap ι ψ).subst (F :> fun i => #i)` replaces $y$ (`#0`) in $\psi$ by $F(x_1,\dots,x_n)$ and renumbers $x_j$ from `#j` to `#(j-1)`. So the sentence inserted into $T'$ is the defining axiom $\forall x_1\cdots\forall x_n\,\psi(x_1,\dots,x_n,F(x_1,\dots,x_n))$. The theory $T'$ consists of $T$, this defining axiom, and the equality axioms of the new language. Item 2, `eliminable_function`, gives for each formula `φ'` of the new language a formula `φ₀` of $L$ with the same free variables. The theory $T'$ proves the sentence obtained by putting universal quantifiers over all the free variables in front of the equivalence of the two. The two declarations for a relation symbol are the same.

Theorems 0.1.1 to 0.1.5 cite Foundation's theorems. The soundness theorem is `Theory.Proof.sound`, the completeness theorem is `Theory.satisfiable_iff_consistent` and `Theory.Proof.complete`, and the compactness theorem is `compact`. Then `satisfiable_iff_eq` and `consequence_iff_eq` pass to models that interpret the equality sign as equality. Models of any level in the hypothesis of the compactness theorem are first moved to `Type u` by the soundness and completeness theorems. Foundation proves the completeness and compactness theorems by a route different from the text's. It first builds a model for a single sentence, then proves the compactness theorem with ultraproducts (Chapter 12), and from it obtains the completeness theorem for arbitrary theories. Countable languages take the same route, and the hypothesis `[L.Encodable]` in the statements plays no part in the proofs. Both items of Theorem 0.1.6 follow the proof in the text. In item 1 of Theorem 0.1.7, the step from $T'\vdash\sigma$ to $T\vdash\sigma$ follows the text and expands a model of $T$ to a model of $T'$. The value of $F$ is the unique $b$; to turn the proof of existence into a function, Lean uses `Classical.epsilon`, which is defined from the built-in axiom of choice. The converse also goes through models and the completeness theorem, rather than following directly as in the text. Item 2 uses Foundation's translation `DirectTranslation`. It first names every subterm with a new bound variable and then replaces the atomic formulas, unlike the text's replacement starting from the innermost $F$. That the translation is equivalent to the original formula is first verified in every model and then brought back to provability by the completeness theorem.

The axiom report is the list of all axioms that a proof uses directly or indirectly, as Lean's command `#print axioms` prints it. How to read it is explained in the section "Lean formalization" of Chapter 1. The report of every declaration in the table includes `Classical.choice`, even for the soundness theorem, whose proof makes no selection at all. It comes from definitions and lemmas of Mathlib and Foundation, and the proof of Theorem 0.1.7 also uses it directly. So whichever route Foundation's proofs take, the reports cannot tell Theorems 0.1.2 and 0.1.4, labeled [ZF], from Theorems 0.1.3 and 0.1.5, labeled [ultrafilter lemma]. Nor can they show which theorem needs the axiom of choice. The Lean statements of Theorem 0.1.3 and Theorem 0.1.5 do not state the ultrafilter lemma as a hypothesis. In Foundation's proofs such a hypothesis could replace only the step that takes an ultrafilter. The same route also takes a model for each finite subset and takes witnesses in each coordinate of the ultraproduct; these two steps use Lean's built-in axiom of choice. Writing the hypothesis would suggest that the proofs use only the ultrafilter lemma. What Lean confirms is that the statements hold; the labels rest on the proof ideas in the text and the sources in the bibliographic notes.

Gödel's second incompleteness theorem in the text has no number and no Lean statement. The second incompleteness theorem that Foundation proves, `Arithmetic.consistent_unprovable`, is about theories in Foundation's language of arithmetic. The nonlogical symbols of this language are $0$, $1$, $+$, $\cdot$, $<$, and the equality sign, unlike those of the language of arithmetic of Example 0.1.1. The theorem requires that the theory be consistent, that it prove a set of arithmetic axioms named $\mathrm{I}\Sigma_1$ in Foundation, and that its axioms be given by an arithmetic formula of a particular form. This formula has two versions, one of which defines in the natural numbers exactly the codes of all the axioms, and $\mathrm{I}\Sigma_1$ proves the two versions equivalent. Hence its axioms can be recognized mechanically. The text speaks of theories in the language of set theory that contain ZF. To state that, one needs to write the sentence "$T$ is consistent" in the language of set theory, that is, to encode formulas and formal proofs by sets. Foundation has no such definition.

| Text | Lean declaration | File | Axiom report |
| --- | --- | --- | --- |
| Theorem 0.1.1 | `AC.Sec01.soundness`, `AC.Sec01.consistent_of_model` | [AC/Sec01.lean](../lean/AC/Sec01.lean) | has `Classical.choice` |
| Theorem 0.1.2 | `AC.Sec01.completeness_countable`, `AC.Sec01.provable_of_consequence_countable` | [AC/Sec01.lean](../lean/AC/Sec01.lean) | has `Classical.choice` |
| Theorem 0.1.3 | `AC.Sec01.completeness`, `AC.Sec01.provable_of_consequence` | [AC/Sec01.lean](../lean/AC/Sec01.lean) | has `Classical.choice` |
| Theorem 0.1.4 | `AC.Sec01.compactness_countable` | [AC/Sec01.lean](../lean/AC/Sec01.lean) | has `Classical.choice` |
| Theorem 0.1.5 | `AC.Sec01.compactness` | [AC/Sec01.lean](../lean/AC/Sec01.lean) | has `Classical.choice` |
| Theorem 0.1.6(1) | `AC.Sec01.independent_of_models` | [AC/Sec01.lean](../lean/AC/Sec01.lean) | has `Classical.choice` |
| Theorem 0.1.6(2) | `AC.Sec01.models_of_independent` | [AC/Sec01.lean](../lean/AC/Sec01.lean) | has `Classical.choice` |
| Theorem 0.1.7(1) | `AC.Sec01.conservative_relation`, `AC.Sec01.conservative_function` | [AC/Sec01.lean](../lean/AC/Sec01.lean) | has `Classical.choice` |
| Theorem 0.1.7(2) | `AC.Sec01.eliminable_relation`, `AC.Sec01.eliminable_function` | [AC/Sec01.lean](../lean/AC/Sec01.lean) | has `Classical.choice` |

## Bibliographic notes

Where the full proofs are found:

- Languages, formulas, structures, and satisfaction: R. Zach, *Sets, Logic, Computation: An Open Introduction to Metalogic*, Open Logic Project, Fall 2025 edition, chapter 6, "Syntax of First-Order Logic", chapter 7, "Semantics of First-Order Logic", and chapter 8, "Theories and Their Models". The languages in the book have only countably many symbols.
- Formal proofs and Theorem 0.1.1: chapter 9 of the same book, "Derivation Systems", introduces several formal systems, and chapter 10, "The Sequent Calculus", and chapter 11, "Natural Deduction", each prove the soundness theorem.
- Theorem 0.1.2 and Theorem 0.1.4: chapter 12 of the same book, "The Completeness Theorem", proves the completeness theorem in the three steps described in this section and then derives the compactness theorem. Example 0.1.7 is taken from the section of that chapter on the compactness theorem.
- Another presentation of Theorem 0.1.1, Theorem 0.1.2, and Theorem 0.1.4: the entry "Classical Logic" (S. Shapiro, T. Kouri Kissel) of the *Stanford Encyclopedia of Philosophy*; its section 3 defines formal proofs by natural deduction, and its section 5, "Meta-theory", proves the soundness theorem and outlines the proofs of the completeness and compactness theorems. Every step used in the proof of Theorem 0.1.6 is in that section.
- The strength of Theorem 0.1.3 and Theorem 0.1.5: the entry "The Axiom of Choice" (J. L. Bell) of the *Stanford Encyclopedia of Philosophy* lists statements equivalent to the Boolean prime ideal theorem, among them the compactness and completeness theorems of first-order logic. The Boolean prime ideal theorem is equivalent to the ultrafilter lemma; for the statement, see Theorem 5.15 in the section "The Prime Ideal Theorem and Related Statements" of chapter 5 of L. J. Halbeisen, *Combinatorial Set Theory: With a Gentle Introduction to Forcing* (Springer, 2012). The version read here is the draft dated November 17, 2011, on the author's web page, and the numbering follows it.
- The compactness theorem for arbitrary languages from the ultrafilter lemma: A. C. Paseau, R. Leek, "The Compactness Theorem", *Internet Encyclopedia of Philosophy*, section 4b. The proof adds constant symbols and builds a model in the way described in this section; the final verification is only outlined.
- The ultrafilter lemma from the compactness theorem for arbitrary languages: M. Bodirsky, *Model Theory* (lecture notes for a course at TU Dresden, draft of June 2026), section 2.6.
- Theorem 0.1.7: M. Hoyois, *The Syntax of First-Order Logic* (lecture notes, EPFL, 2015), chapter II, section 2, "Extensions by definitions", gives full proofs for new relation symbols and for new function symbols. The proofs are syntactic, do not go through models, and hold for any language. Section 4.4 of the same chapter proves that the extension is still conservative when only existence is known. A proof of conservativity by expanding models is in the student notes of S. Buss's course Math 260A at UCSD, the two lectures of March 5 and March 7, Winter 2012. For the meaning of the two criteria, see the entry "Definitions" (A. Gupta, S. Mackereth) of the *Stanford Encyclopedia of Philosophy*, section 2.3, "Conservativeness and eliminability", and section 2.4, "Definitions in normal form".
- The second incompleteness theorem: the entry "Gödel's Incompleteness Theorems" (P. Raatikainen) of the *Stanford Encyclopedia of Philosophy*, section 1.1. Its application to ZF is in chapter V, section 6, of the same lecture notes by Hoyois.

Primary sources:

- A. Malcev (Mal'cev), "Untersuchungen aus dem Gebiete der mathematischen Logik", *Recueil Mathématique* (Mat. Sbornik), N.S. 1(43) (1936), 323–336. Section 1 proves compactness for arbitrarily many propositional formulas, and section 4 reduces systems of first-order formulas to systems of propositional formulas.
