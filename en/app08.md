# Appendix 8: Table of Notation

Halfway through the book, a reader meets a symbol and cannot recall it clearly, for example $\operatorname{cf}(\alpha)$, $M[G]$, or $\boldsymbol{\Sigma}^1_2$. Going back to the place where it first appeared often means turning many pages. The tables below collect the notation that the book uses with a fixed meaning, and give for each symbol its meaning and the place where it is first explained.

## How to read the tables

The symbols are divided by subject into eleven groups, in this order: logic; sets; relations, functions, and orders; numbers; sizes of sets; ordinals and cardinals; choice principles; algebra, topology, and measure; models and forcing; descriptive set theory; other foundations. The three groups with the most symbols (logic; algebra, topology, and measure; other foundations) are further divided by topic into several tables. The grouping goes by subject alone, whatever chapter a symbol comes from. For example, the probability $\Pr$ of Chapter 41 is in the table "Measure and probability", and the formula $\bot$ of Chapter 34, which is always false, is in the group on logic. Within one table, the symbols are listed in the order in which they are introduced.

Each table has three columns. The column "Symbol" writes each symbol as the text writes it. The letters in it stand for suitable objects: the $X$ in $\aleph(X)$ can be any set, $\mathcal{M}$ is a structure, $T$ is a theory, and $\varphi$ is a formula. Where the text uses other letters, the meaning stays the same. The column "Meaning" gives a short explanation. Longer explanations are in the notes below the table, and each note opens with the symbol it is about. The column "Introduced in" names the section or chapter that first explains the symbol, where its definition or explanation is found.

Differences of typeface carry meaning. The boldface $\mathbf{V}$ and $\mathbf{L}$ are classes, and the non-bold $V_\alpha$ and $L_\alpha$ are their levels. A non-bold $L$ also denotes a language, as in $L_{\mathbb{R}}$ and $L_\varepsilon$; a non-bold $V$ also denotes a vector space. The boldface $\boldsymbol{\Sigma}^1_n$ and $\boldsymbol{\Pi}^1_n$ are levels of a hierarchy of sets and allow real parameters. The non-bold $\Sigma^0_n$ and $\Sigma^1_n$ are called lightface. They are levels of hierarchies of formulas, and also stand for the sets defined by such formulas without parameters. The blackboard bold $\mathbb{P}$ denotes only a forcing poset; probability is written $\Pr$. Lebesgue measure is denoted $m$.

In the tables each symbol has only one meaning, with four exceptions. The first three are explained in Section 0.4. First, $(a,b)$ denotes an ordered pair, and denotes an open interval only where the text says "interval". The unbounded intervals $(a,\infty)$ and $(-\infty,b)$ are likewise used only in such places. Second, the vertical bars $|x|$ denote the absolute value for an $x$ stated to be a real or complex number, and the size for a set. Third, angle brackets denote the inner product $\langle x,y\rangle$ where the text speaks of Hilbert spaces or inner products, and the finite sequence $\langle a_0,\dots,a_{n-1}\rangle$ elsewhere. With a vertical bar in the middle, $\langle G\mid R\rangle$ is the frame of Chapter 33 given by generators and relations. The fourth exception is $\wedge$ and $\vee$. Between two formulas they are the connectives "and" and "or" (Section 0.1). Between two elements of a Boolean algebra or a lattice they are the infimum and the supremum (Chapters 7 and 33). This is why the open interval with finite endpoints has no row of its own and is written in the note to the row of the ordered pair. $\lvert x\rvert$ and $\lvert X\rvert$ each have a row, the one in the group "Numbers" and the other in the group "Sizes of sets".

## Logic

### Formulas, proofs, and models

| Symbol | Meaning | Introduced in |
| --- | --- | --- |
| $\in$ | membership: the only nonlogical symbol of the language of set theory | Section 0.1 |
| $\neg$ | the connective "not" | Section 0.1 |
| $\wedge$ | the connective "and"; in a Boolean algebra or a lattice, the infimum | Section 0.1 |
| $\vee$ | the connective "or"; in a Boolean algebra or a lattice, the supremum | Section 0.1 |
| $\to$ | the connective "implies" | Section 0.1 |
| $\leftrightarrow$ | the connective "if and only if" | Section 0.1 |
| $\forall$ | the universal quantifier "for every" | Section 0.1 |
| $\exists$ | the existential quantifier "there exists" | Section 0.1 |
| $=$ | the equality sign, a logical symbol shared by all languages | Section 0.1 |
| $x\neq y$ | abbreviation of $\neg\,x=y$ | Section 0.1 |
| $x\notin y$ | abbreviation of $\neg\,x\in y$ | Section 0.1 |
| $\forall x\in y\,\varphi$ | abbreviation of $\forall x\,(x\in y\to\varphi)$ | Section 0.1 |
| $\exists x\in y\,\varphi$ | abbreviation of $\exists x\,(x\in y\wedge\varphi)$ | Section 0.1 |
| $\varphi(x_1,\dots,x_n)$ | the formula $\varphi$, whose free variables are all among $x_1,\dots,x_n$ | Section 0.1 |
| $T\vdash\varphi$ | the theory $T$ proves the formula $\varphi$ | Section 0.1 |
| $T\nvdash\varphi$ | the theory $T$ does not prove the formula $\varphi$ | Section 0.1 |
| $T+\sigma$ | the theory obtained by adding the sentence $\sigma$ to the theory $T$ | Section 0.1 |
| $R^{\mathcal{M}}$ | the interpretation of the symbol $R$ in the structure $\mathcal{M}$ | Section 0.1 |
| $\mathcal{M}\models\varphi[a_1,\dots,a_n]$ | $\mathcal{M}$ satisfies $\varphi$ at $a_1,\dots,a_n$ | Section 0.1 |
| $\mathcal{M}\models\sigma$ | the sentence $\sigma$ holds in the structure $\mathcal{M}$ | Section 0.1 |
| $T\models\sigma$ | the sentence $\sigma$ is a logical consequence of the theory $T$ | Section 0.1 |
| $\bigwedge$ | the conjunction of finitely many formulas | Section 0.1 |
| $\exists!$ | there is exactly one | Section 0.1 |
| $\Sigma^0_n$ | arithmetical hierarchy: $n$ alternating blocks of quantifiers, beginning with $\exists$ | Section 0.6 |
| $\Pi^0_n$ | arithmetical hierarchy: $n$ alternating blocks of quantifiers, beginning with $\forall$ | Section 0.6 |
| $f\sim_{\mathcal{U}}g$ | $f$ and $g$ are equivalent modulo the ultrafilter $\mathcal{U}$ | Chapter 12 |
| $\iff$ | the "if and only if" of the metalanguage | Chapter 12 |
| $\prod_{i\in I}\mathcal{M}_i/\mathcal{U}$ | the ultraproduct of the family of structures $(\mathcal{M}_i)$ modulo the ultrafilter $\mathcal{U}$ | Chapter 12 |
| $\mathcal{M}^I/\mathcal{U}$ | the ultrapower of the structure $\mathcal{M}$ modulo an ultrafilter $\mathcal{U}$ on $I$ | Chapter 12 |
| $\mathcal{M}\equiv\mathcal{N}$ | $\mathcal{M}$ and $\mathcal{N}$ are elementarily equivalent: they satisfy the same sentences | Chapter 12 |
| $L_{\mathbb{R}}$ | the language with a symbol for each real number, each real function, and each relation on the real numbers | Chapter 12 |
| $\mathrm{Con}$ | $\mathrm{Con}(T)$: the theory $T$ is consistent | Chapter 15 |
| $\Sigma^1_n$ | analytical hierarchy: formulas of second-order arithmetic, beginning with $\exists$ | Chapter 27 |
| $\Pi^1_n$ | analytical hierarchy: formulas of second-order arithmetic, beginning with $\forall$ | Chapter 27 |
| $\bot$ | the formula that is always false | Chapter 34 |
| $\mathrm{PA}$ | Peano arithmetic | Chapter 46 |

- $\wedge$: between two formulas, the connective; between two elements of a Boolean algebra or a lattice, the infimum (Chapters 7 and 33).
- $\vee$: between two formulas, the connective; between two elements of a Boolean algebra or a lattice, the supremum (Chapters 7 and 33).
- $\to$: for the arrow of a function, see $f\colon X\to Y$.
- $\Sigma^0_n$: an arithmetical formula that opens with $n$ alternating blocks of quantifiers, the first block existential, and whose remaining part contains only bounded quantifiers. It is lightface and also stands for the predicates defined by such formulas without parameters.
- $\Pi^0_n$: an arithmetical formula that opens with $n$ alternating blocks of quantifiers, the first block universal, and whose remaining part contains only bounded quantifiers. It is lightface and also stands for the predicates defined by such formulas without parameters.
- $f\sim_{\mathcal{U}}g$: the set of the indices $i$ with $f(i)=g(i)$ belongs to $\mathcal{U}$.
- $\iff$: joins two statements about structures or sets; it is not the connective $\leftrightarrow$ inside formulas.
- $\Sigma^1_n$: a formula of second-order arithmetic made of $n$ alternating blocks of set quantifiers in front, beginning with an existential quantifier, followed by an arithmetical formula $\theta$. The formula $\theta$ may contain free set variables (Definition 27.2). The symbol is lightface and also stands for the sets and relations defined by such formulas without parameters.
- $\Pi^1_n$: a formula of second-order arithmetic made of $n$ alternating blocks of set quantifiers in front, beginning with a universal quantifier, followed by an arithmetical formula $\theta$. The formula $\theta$ may contain free set variables (Definition 27.2). The symbol is lightface and also stands for the sets and relations defined by such formulas without parameters.
- $\mathrm{PA}$: the basic axioms, together with the induction axiom for each formula of the language of arithmetic.

### Computability and the epsilon calculus

| Symbol | Meaning | Introduced in |
| --- | --- | --- |
| $\vec n$ | shorthand for the tuple $(n_1,\dots,n_k)$ | Section 0.6 |
| $\varepsilon x\,\varphi(x)$ | Hilbert's epsilon term: an $x$ that satisfies $\varphi$ | Chapter 32 |
| $\tau_x(R)$ | Bourbaki's τ term, that is, Hilbert's epsilon term | Chapter 32 |
| $\varphi_e$ | the partial computable function computed by the $e$th program | Chapter 43 |
| $\varphi^{\mathrm{S}}$ | the Skolemization of the prenex sentence $\varphi$ | Chapter 43 |
| $W_e$ | the set of the $n$ for which $\varphi_e(n)$ is defined | Chapter 43 |
| $L_\varepsilon$ | the language obtained by adding epsilon terms to the language $L$ | Chapter 45 |
| $\vdash_{\varepsilon}$ | provable in the epsilon calculus | Chapter 45 |
| $\varphi^{\varepsilon}$ | the epsilon translation of the formula $\varphi$ | Chapter 45 |
| $\mathrm{CF}(E)$ | the set of all extensional choice functions on $E$ | Chapter 45 |
| $(\mathcal{M},\Phi)$ | epsilon structure: the structure $\mathcal{M}$ together with the extensional choice function $\Phi$ | Chapter 45 |
| $\mathrm{ZF}_\varepsilon$ | the epsilon calculus together with the axioms of ZF | Chapter 45 |
| $\hat f(A)$ | Winter's notation: the principal ultrafilter generated by $f(A)$ | Chapter 45 |

- $\vec n$: the components can be any objects, for example the $\vec a$ of Chapter 12.
- $\vdash_{\varepsilon}$: the epsilon calculus here includes the axiom of epsilon-extensionality.
- $\varphi^{\varepsilon}$: the quantifiers are replaced by epsilon terms, which gives a formula without quantifiers.
- $\mathrm{CF}(E)$: $E$ is a nonempty set, and an extensional choice function is a function $\Phi$ from $\mathcal{P}(E)$ to $E$.
- $(\mathcal{M},\Phi)$: $\Phi$ is an extensional choice function on the domain of $\mathcal{M}$.
- $\mathrm{ZF}_\varepsilon$: of the separation and replacement schemas of ZF, only the instances for formulas without epsilon terms are taken.
- $\hat f(A)$: when $A$ is the empty set, $\hat f(A)$ is the empty set.

## Sets

| Symbol | Meaning | Introduced in |
| --- | --- | --- |
| $x\subseteq y$ | $x$ is a subset of $y$ | Section 0.2 |
| $x\subsetneq y$ | $x$ is a proper subset of $y$ | Section 0.2 |
| $\varnothing$ | the empty set | Section 0.2 |
| $\{a,b\}$ | the unordered pair of $a$ and $b$ | Section 0.2 |
| $\{a\}$ | the singleton of $a$ | Section 0.2 |
| $\bigcup\mathcal{A}$ | the union of $\mathcal{A}$: the elements of the elements of $\mathcal{A}$ | Section 0.2 |
| $a\cup b$ | the union of $a$ and $b$ | Section 0.2 |
| $\{a_1,\dots,a_n\}$ | the set whose elements are exactly $a_1,\dots,a_n$ | Section 0.2 |
| $\mathcal{P}(X)$ | the power set of $X$, whose elements are all the subsets of $X$ | Section 0.2 |
| $\{x\in X:\varphi(x)\}$ | the set separated from $X$ by the separation schema | Section 0.2 |
| $a\cap b$ | the intersection of $a$ and $b$ | Section 0.2 |
| $a\setminus b$ | difference: the elements of $a$ that do not belong to $b$ | Section 0.2 |
| $\bigcap\mathcal{A}$ | the intersection of a nonempty set $\mathcal{A}$ | Section 0.2 |
| $\{F(x):x\in X\}$ | the set obtained by the replacement schema, whose elements are the $F(x)$ | Section 0.2 |
| $\mathrm{ZF}$ | Zermelo–Fraenkel set theory | Section 0.2 |
| $R_A$ | the set of the elements of $A$ that do not belong to themselves | Section 0.2 |
| $\{x:\varphi(x)\}$ | the class given by the formula $\varphi$ | Section 0.2 |
| $[X]^n$ | all $n$-element subsets of $X$, where $n$ is a positive integer | Chapter 13 |
| $h\triangle c$ | the symmetric difference $(h\setminus c)\cup(c\setminus h)$ | Chapter 44 |
| $[X]^{<\omega}$ | the set of all finite subsets of $X$ | Chapter 44 |

- $\{x\in X:\varphi(x)\}$: its elements are the elements of $X$ that satisfy $\varphi$.

## Relations, functions, and orders

| Symbol | Meaning | Introduced in |
| --- | --- | --- |
| $(a,b)$ | the ordered pair $\{\{a\},\{a,b\}\}$ of $a$ and $b$ | Section 0.3 |
| $(a_1,\dots,a_n)$ | the $n$-tuple with components $a_1,\dots,a_n$ | Section 0.3 |
| $A\times B$ | the Cartesian product of $A$ and $B$ | Section 0.3 |
| $A_1\times\cdots\times A_n$ | the Cartesian product of $A_1,\dots,A_n$ | Section 0.3 |
| $M^n$ | all $n$-tuples of elements of $M$ | Section 0.3 |
| $x\,R\,y$ | $(x,y)$ belongs to the relation $R$ | Section 0.3 |
| $\operatorname{dom}R$ | the domain of the relation $R$ | Section 0.3 |
| $\operatorname{ran}R$ | the range of the relation $R$ | Section 0.3 |
| $<$ | a strict partial order; for numbers, the usual "less than" | Section 0.3 |
| $f(x)$ | the value of the function $f$ at $x$ | Section 0.3 |
| $f\colon X\to Y$ | $f$ is a function with domain $X$ whose values all belong to $Y$ | Section 0.3 |
| $x\mapsto F(x)$ | the function obtained by restricting a correspondence given by a formula to a set | Section 0.3 |
| $Y^X$ | the set of all functions from $X$ to $Y$ | Section 0.3 |
| $f[A]$ | the image of $A$ under the function $f$ | Section 0.3 |
| $f^{-1}[B]$ | the preimage of $B$ under the function $f$ | Section 0.3 |
| $f^{-1}$ | the inverse function of the bijection $f$ | Section 0.3 |
| $g\circ f$ | composition: first apply $f$, then $g$ | Section 0.3 |
| $\mathrm{id}_X$ | the identity function on $X$ | Section 0.3 |
| $f\restriction A$ | the restriction of the function $f$ to $A$ | Section 0.3 |
| $[x]$ | the equivalence class of $x$ | Section 0.3 |
| $x\sim y$ | $x$ and $y$ are equivalent under the equivalence relation $\sim$ | Section 0.3 |
| $A/{\sim}$ | the quotient set of $A$ by the equivalence relation $\sim$ | Section 0.3 |
| $(A_i)_{i\in I}$ | an indexed family of sets with index set $I$ | Section 0.3 |
| $\bigcup_{i\in I}A_i$ | the union of the members of the indexed family $(A_i)_{i\in I}$ | Section 0.3 |
| $\prod_{i\in I}A_i$ | the product of an indexed family of sets, that is, the set of all choice functions | Section 0.3 |
| $\le$ | a partial order; for numbers, the usual "less than or equal to" | Section 0.3 |
| $(P,\le)$ | the partially ordered set formed by a set $P$ and a partial order $\le$ on it | Section 0.3 |
| $\chi_A$ | the characteristic function of $A$: $1$ on $A$, $0$ elsewhere | Section 0.5 |
| $\langle a_0,\dots,a_{n-1}\rangle$ | the finite sequence that takes the values $a_0,\dots,a_{n-1}$ in turn | Chapter 14 |
| $M^{<\mathbb{N}}$ | all finite sequences of elements of $M$, the empty sequence included | Chapter 14 |
| $s^\frown t$ | the sequence obtained by appending $t$ to the finite sequence $s$ | Chapter 24 |
| $\mathrm{LO}(X)$ | all strict linear orders (preferences) on a finite set $X$ | Chapter 42 |
| $I_P(x,y)$ | the voters who prefer $x$ to $y$ in the preference profile $P$ | Chapter 42 |
| $\mathcal{D}_F$ | all decisive coalitions of the social welfare function $F$ | Chapter 42 |
| $F_{\mathcal{U}}$ | the social welfare function given by the ultrafilter $\mathcal{U}$ | Chapter 42 |
| $\hat s$ | the finite sequence $s$ with infinitely many terms $0$ appended | Chapter 43 |
| $\bigsqcup_n d_n$ | the least upper bound of an increasing sequence $d_0\sqsubseteq d_1\sqsubseteq\cdots$ | Chapter 43 |

- $(a,b)$: only where the text says "interval" does $(a,b)$ denote the open interval $\{x\in\mathbb{R}:a<x<b\}$ (Section 0.4).
- $A_1\times\cdots\times A_n$: that is, $(A_1\times\cdots\times A_{n-1})\times A_n$, whose elements are the $n$-tuples whose $k$th component belongs to $A_k$.
- $M^n$: $n$ is a positive integer; here $M^n$ is not read as the set of functions from $n$ to $M$.
- $<$: a strict partial order is an irreflexive, transitive relation.
- $Y^X$: the superscript $X$ is a set; for a superscript that is a positive integer, see $M^n$.
- $\le$: a partial order is a reflexive, antisymmetric, transitive relation.
- $\langle a_0,\dots,a_{n-1}\rangle$: it is a function defined on $\{0,\dots,n-1\}$; the empty sequence is written $\langle\rangle$. Where the text speaks of Hilbert spaces or inner products, angle brackets denote the inner product (Section 0.4).
- $s^\frown t$: $t$ is a finite sequence or a single move.
- $F_{\mathcal{U}}$: $\mathcal{U}$ is an ultrafilter on the set of voters; when $I_P(x,y)$ belongs to $\mathcal{U}$, the collective ranking puts $x$ above $y$.

## Numbers

| Symbol | Meaning | Introduced in |
| --- | --- | --- |
| $S(x)$ | the successor $x\cup\{x\}$ of $x$ | Section 0.4 |
| $\mathbb{N}$ | the set of natural numbers, the least inductive set; it contains $0$ | Section 0.4 |
| $\mathbb{Z}$ | the set of integers | Section 0.4 |
| $x\mid y$ | the integer $x$ divides $y$ | Section 0.4 |
| $\mathbb{Q}$ | the set of rational numbers | Section 0.4 |
| $a/b$ | rational number: the equivalence class of $(a,b)$, where $b\neq 0$ | Section 0.4 |
| $\mathbb{R}$ | the set of real numbers: all Dedekind cuts | Section 0.4 |
| $\lvert x\rvert$ | the absolute value of a real or complex number $x$ | Section 0.4 |
| $\sqrt{2}$ | the real number made of the negative rational numbers and the rational numbers whose square is less than $2$ | Section 0.4 |
| $\sup A$ | the supremum of a set $A$ of real numbers | Section 0.4 |
| $\inf A$ | the infimum of a set $A$ of real numbers: the greatest element among its lower bounds | Section 0.4 |
| $[a,b]$ | closed interval: the real numbers $x$ with $a\le x\le b$ | Section 0.4 |
| $[a,b)$ | half-open interval: the real numbers $x$ with $a\le x<b$ | Section 0.4 |
| $(a,b]$ | half-open interval: the real numbers $x$ with $a<x\le b$ | Section 0.4 |
| $(a,\infty)$ | the interval $\{x\in\mathbb{R}:a<x\}$ | Section 0.4 |
| $\mathbb{C}$ | the set of complex numbers | Section 0.4 |
| $a+bi$ | the complex number $(a,b)$, where $i=(0,1)$ | Section 0.4 |
| $[0,\infty]$ | the nonnegative real numbers, together with an $\infty$ greater than all of them | Section 0.6 |
| $\lfloor w\rfloor$ | the greatest integer not exceeding the real number $w$ | Chapter 8 |
| $\liminf$ | the limit inferior of a bounded sequence of real numbers | Chapter 9 |
| $\limsup$ | the limit superior of a bounded sequence of real numbers | Chapter 9 |
| $\lim_nx_n$ | the limit of a convergent sequence $(x_n)$ | Chapter 9 |
| $e^z$ | another way of writing the complex exponential function $\exp z$ | Chapter 11 |
| ${}^*\mathbb{R}$ | the set of hyperreal numbers | Chapter 12 |
| ${}^*f$ | the extension of a real function $f$ to the hyperreal numbers | Chapter 12 |
| $\operatorname{st}(x)$ | the standard part of a finite hyperreal number $x$ | Chapter 12 |
| $\operatorname{Re}$ | the real part of a complex number | Chapter 22 |
| $\bar t$ | the conjugate of the complex number $t$ | Chapter 22 |
| $\exp z$ | the complex exponential function $\sum_k z^k/k!$ | Chapter 29 |
| $\log x$ | the natural logarithm of a positive real number $x$ | Chapter 29 |
| $x^{-s}$ | $\exp(-s\log x)$, where $x$ is a positive real number and $s$ a complex number | Chapter 29 |
| $\zeta(s)$ | the value of the Riemann zeta function at $s$ | Chapter 29 |
| $\eta(s)$ | the value of the Dirichlet eta function at $s$ | Chapter 29 |
| $\operatorname{Im}s$ | the imaginary part of the complex number $s$ | Chapter 29 |
| $\sigma(n)$ | the sum of all positive divisors of the positive integer $n$ | Chapter 29 |
| $H_n$ | the $n$th harmonic number $1+1/2+\cdots+1/n$ | Chapter 29 |
| $\lceil y\rceil$ | the least integer not less than the real number $y$ | Chapter 41 |
| $s_n(x)$ | the sum of the first $n+1$ terms of the utility stream $x$ | Chapter 42 |

- $|x|$: used only for an $x$ stated to be a real or complex number; for the size of a set, see $\lvert X\rvert$.
- $(a,\infty)$: $[a,\infty)$, $(-\infty,b)$, and $(-\infty,b]$ are defined in the same way, and $\infty$ and $-\infty$ are only symbols; the $[0,\infty]$ of Section 0.6 also adds $\infty$ as an element. As with $(a,b)$, they are read in this way only where the text says "interval".
- $\liminf$: $\liminf_n x_n=\sup_N\inf_{n\ge N}x_n$.
- $\limsup$: $\limsup_n x_n=\inf_N\sup_{n\ge N}x_n$.
- ${}^*\mathbb{R}$: the ultrapower of the structure $\mathbb{R}$ for $L_{\mathbb{R}}$ modulo a nonprincipal ultrafilter on $\mathbb{N}$.
- ${}^*f$: that is, the interpretation of the symbol of $f$ in ${}^*\mathbb{R}$.
- $\operatorname{st}(x)$: the unique real number infinitely close to $x$.
- $\operatorname{Re}$: $\operatorname{Re}z$ is the real part of the complex number $z$.
- $\bar t$: over a longer expression the bar is drawn long, as in $\overline{y_n}$.
- $\zeta(s)$: for $\operatorname{Re}s>1$, $\zeta(s)=\sum_n n^{-s}$.
- $\eta(s)$: for $\operatorname{Re}s>0$, the sum of the alternating series $\sum_n(-1)^{n-1}n^{-s}$.

## Sizes of sets

| Symbol | Meaning | Introduced in |
| --- | --- | --- |
| $X\approx Y$ | $X$ and $Y$ are equinumerous: there is a bijection from $X$ to $Y$ | Section 0.5 |
| $\lvert X\rvert\le\lvert Y\rvert$ | there is an injection from $X$ to $Y$ | Section 0.5 |
| $\lvert X\rvert<\lvert Y\rvert$ | there is an injection from $X$ to $Y$, but the two are not equinumerous | Section 0.5 |
| $J(m,n)$ | the pairing function $(m+n)(m+n)+n$, an injection $\mathbb{N}\times\mathbb{N}\to\mathbb{N}$ | Section 0.5 |
| $\mathrm{CH}$ | the continuum hypothesis | Section 0.5 |
| $\lvert X\rvert$ | the cardinal of the set $X$ | Chapter 5 |
| $\mathrm{GCH}$ | the generalized continuum hypothesis | Chapter 16 |
| $\le^*$ | comparison by surjections | Chapter 20 |

- $\le^*$: $\lvert X\rvert\le^*\lvert Y\rvert$ means that $X$ is the empty set or there is a surjection from $Y$ to $X$.

## Ordinals and cardinals

| Symbol | Meaning | Introduced in |
| --- | --- | --- |
| $W_{\prec w}$ | the initial segment of the well-ordered set $W$ formed by the elements that come before $w$ | Chapter 3 |
| $\omega$ | the least infinite ordinal, that is, the set of natural numbers as an ordinal | Chapter 5 |
| $\cong$ | two well-ordered sets are order isomorphic | Chapter 5 |
| $\mathrm{Ord}$ | the class of all ordinals | Chapter 5 |
| $\alpha+1$ | the successor $S(\alpha)$ of the ordinal $\alpha$ | Chapter 5 |
| $\omega\cdot 2$ | the first limit ordinal after $\omega$, that is, $\omega+\omega$ | Chapter 5 |
| $V_\alpha$ | the $\alpha$th level of the cumulative hierarchy | Chapter 5 |
| $\mathbf{V}$ | the universe of sets: the class of all sets | Chapter 5 |
| $\operatorname{rank}(x)$ | the rank of $x$: the least $\alpha$ with $x\subseteq V_\alpha$ | Chapter 5 |
| $\aleph(X)$ | the Hartogs number of $X$ | Chapter 5 |
| $\omega_1$ | the least uncountable ordinal | Chapter 5 |
| $\omega_\alpha$ | the $\alpha$th infinite initial ordinal | Chapter 5 |
| $\aleph_\alpha$ | the $\alpha$th infinite cardinal, that is, $\omega_\alpha$ | Chapter 5 |
| $\aleph_0$ | the cardinal of a countably infinite set, equal to $\omega$ | Chapter 5 |
| $\aleph_1$ | the least uncountable cardinal, equal to $\omega_1$ | Chapter 5 |
| $2^{\aleph_0}$ | the cardinal of $\mathcal{P}(\mathbb{N})$, which is also the cardinal of $\mathbb{R}$ | Chapter 5 |
| $2^{\aleph_\alpha}$ | the cardinal of $\mathcal{P}(\aleph_\alpha)$, that is, $2^\lambda$ for $\lambda=\aleph_\alpha$ | Chapter 16 |
| $\operatorname{cf}$ | cofinality | Chapter 19 |
| $2^\lambda$ | the cardinal of $\mathcal{P}(\lambda)$ (Definition 5.11) | Chapter 19 |
| $\operatorname{crit}$ | the critical point of an elementary embedding | Chapter 23 |

- $V_\alpha$: $V_0$ is the empty set; a successor step takes the power set, and a limit takes the union.
- $\omega_\alpha$: $\omega_0=\omega$; a successor step takes the Hartogs number, and a limit takes the union.
- $2^{\aleph_\alpha}$: with the axiom of choice, it is an aleph greater than $\aleph_\alpha$.
- $\operatorname{cf}$: $\operatorname{cf}(\alpha)$ is the least of the order types of the cofinal subsets of $\alpha$.
- $2^\lambda$: when $\mathcal{P}(\lambda)$ can be well-ordered, it is an aleph, and with the axiom of choice this is always the case. In the NF of Chapter 34, $2^{\kappa}$ is defined only for cardinals of the form $\kappa=\mathrm{T}(\lvert B\rvert)=\lvert\mathcal{P}_1(B)\rvert$, and then $2^{\kappa}=\lvert\mathcal{P}(B)\rvert$.
- $\operatorname{crit}$: $\operatorname{crit}(j)$ is the least ordinal $\alpha$ with $j(\alpha)\neq\alpha$.

## Choice principles

| Symbol | Meaning | Introduced in |
| --- | --- | --- |
| $\mathrm{ZFC}$ | ZF together with the axiom of choice | Section 0.1 |
| $\mathrm{AC}$ | the axiom of choice written as a sentence of the language of set theory | Section 0.1 |
| $\mathrm{AC}_\omega$ | the axiom of countable choice | Chapter 7 |
| $\mathrm{AC}_\omega(\mathbb{R})$ | every countable family of nonempty subsets of the real numbers has a choice function | Chapter 7 |
| $\mathrm{DC}$ | the axiom of dependent choice | Chapter 7 |

## Algebra, topology, and measure

### Algebra

| Symbol | Meaning | Introduced in |
| --- | --- | --- |
| $x^{-1}$ | the inverse of $x$ in a group; the multiplicative inverse of a nonzero element in a field | Section 0.6 |
| $F_X$ | the free group on the set $X$, whose elements are reduced words | Section 0.6 |
| $(a)$ | the ideal $\{ra:r\in R\}$ generated by $a$ in a commutative ring | Section 0.6 |
| $\mathbb{Z}/n$ | the commutative ring formed by the equivalence classes of the integers modulo $n$ | Section 0.6 |
| $K[x]$ | the ring of polynomials with coefficients in the commutative ring $K$ | Chapter 8 |
| $\operatorname{span}$ | the spanned subspace | Chapter 8 |
| $G/N$ | the quotient group of the abelian group $G$ by the subgroup $N$ | Chapter 8 |
| $n\mathbb{Z}$ | the set $\{nk:k\in\mathbb{Z}\}$ of the integer multiples of $n$ | Chapter 8 |
| $\overline{\mathbb{Q}}$ | the field of all algebraic numbers among the complex numbers | Chapter 8 |
| $K(a_0,\dots,a_n)$ | the smallest subfield containing the field $K$ and $a_0,\dots,a_n$ | Chapter 8 |
| $Gx$ | the orbit of the point $x$ under the action of the group $G$ | Chapter 11 |
| $\mathrm{Isom}(\mathbb{R}^n)$ | the group of all isometries of $\mathbb{R}^n$ | Chapter 11 |
| $\mathrm{SO}(3)$ | the group of rotations of three-dimensional space about axes through the origin | Chapter 11 |
| $S^2$ | the unit sphere in three-dimensional space | Chapter 11 |
| $A\sim_G B$ | $A$ and $B$ are equidecomposable under the action of the group $G$ | Chapter 11 |
| $F_2$ | the free group on two generators | Chapter 11 |

- $\operatorname{span}$: $\operatorname{span}T$ consists of all finite linear combinations of the vectors in a set $T$ of vectors.
- $\overline{\mathbb{Q}}$: it is an algebraic closure of $\mathbb{Q}$.
- $K(a_0,\dots,a_n)$: taken in an extension field.

### Topology and functional analysis

| Symbol | Meaning | Introduced in |
| --- | --- | --- |
| $\operatorname{cl}A$ | the closure of $A$ | Section 0.6 |
| $\operatorname{int}A$ | the interior of $A$ | Section 0.6 |
| $N_s$ | the basic open set of the sequences that begin with the finite sequence $s$ | Section 0.6 |
| $B(x,r)$ | the open ball with center $x$ and radius $r$ | Section 0.6 |
| $\lVert x\rVert$ | the norm of a vector $x$ in a normed space | Section 0.6 |
| $\langle x,y\rangle$ | the inner product of the vectors $x$ and $y$ | Section 0.6 |
| $\ell^2$ | the Hilbert space of the sequences of real numbers whose sum of squares converges | Section 0.6 |
| $V^*$ | the dual space of the normed space $V$ | Section 0.6 |
| $\bar B(x,r)$ | the closed ball with center $x$ and radius $r$ | Chapter 7 |
| $\beta X$ | the Stone–Čech compactification of the topological space $X$ | Chapter 9 |
| $\ell^\infty$ | the Banach space of the bounded sequences of real numbers | Chapter 9 |
| $\mathbf{1}$ | the constant sequence $(1,1,1,\dots)$ | Chapter 9 |
| $c_{00}$ | the sequences of real numbers with only finitely many terms different from $0$ | Chapter 9 |
| $\operatorname{diam}$ | the diameter of a nonempty set, which can be $\infty$ | Chapter 22 |
| $d(x,C)$ | the distance from a point $x$ to a nonempty set $C$ | Chapter 22 |
| $\ell^1$ | the sequences of real numbers whose absolute values have a finite sum | Chapter 22 |
| $c_0$ | the closed subspace of $\ell^\infty$ formed by the sequences of real numbers that converge to $0$ | Chapter 22 |
| $\ell^\infty/c_0$ | the quotient space of $\ell^\infty$ by $c_0$ | Chapter 22 |
| $\mathcal{B}(H)$ | all bounded linear operators on the Hilbert space $H$ | Chapter 27 |
| $T^{*}$ | the adjoint of the bounded linear operator $T$ | Chapter 27 |
| $\mathcal{K}(H)$ | all compact operators on $H$, a two-sided ideal of $\mathcal{B}(H)$ | Chapter 27 |
| $\mathcal{Q}(H)$ | the Calkin algebra $\mathcal{B}(H)/\mathcal{K}(H)$ | Chapter 27 |
| $\ell^2_{\mathbb{C}}$ | the Hilbert space of the sequences of complex numbers whose sum of squares converges | Chapter 40 |
| $D(A)$ | the domain of a linear operator $A$ in a Hilbert space | Chapter 40 |
| $H\otimes K$ | the tensor product of the Hilbert spaces $H$ and $K$ | Chapter 40 |
| $\bigotimes_{n\in\mathbb{N}}Q_n$ | the infinite tensor product of the Hilbert spaces $Q_0,Q_1,\dots$ | Chapter 40 |
| $\sigma^z_n$ | the operator that measures the orientation of the $n$th magnetic needle | Chapter 40 |
| $\sigma^x_n$ | the operator that flips the $n$th magnetic needle | Chapter 40 |
| $\Delta_l$ | the price simplex for $l$ goods | Chapter 42 |

- $N_s$: Section 0.6 defines it for the binary strings in $\{0,1\}^{\mathbb{N}}$, and Chapters 24 and 25 use it for general finite sequences.
- $\langle x,y\rangle$: angle brackets denote the inner product only where the text speaks of Hilbert spaces or inner products, and a finite sequence elsewhere (Section 0.4).
- $\bar B(x,r)$: $\bar B(x,r)=\{y:d(x,y)\le r\}$.
- $\beta X$: when $X$ is $\mathbb{N}$, it is written $\beta\mathbb{N}$.
- $\ell^\infty$: the norm is the supremum norm.
- $c_{00}$: the norm is the supremum norm.
- $\operatorname{diam}$: $\operatorname{diam}C$ is the supremum of the distances between two points of $C$.
- $d(x,C)$: that is, the infimum of $d(x,y)$ ($y\in C$).
- $\ell^1$: this is a Banach space, with the norm $\lVert a\rVert_1=\sum_n\lvert a_n\rvert$.
- $\ell^\infty/c_0$: the elements are the equivalence classes $x+c_0$, and the norm is $\limsup_n\lvert x_n\rvert$.
- $T^{*}$: the adjoints of densely defined operators (Chapter 40) and of elements of the Calkin algebra are written in the same way.
- $\bigotimes_{n\in\mathbb{N}}Q_n$: that is, von Neumann's complete direct product.
- $\sigma^z_n$: it acts on the state space of infinitely many magnetic needles; the same holds for $\sigma^x_n$.
- $\Delta_l$: the set of the price vectors whose components are nonnegative and sum to $1$.

### Measure and probability

| Symbol | Meaning | Introduced in |
| --- | --- | --- |
| $m^*(A)$ | the Lebesgue outer measure of the set $A$ | Section 0.6 |
| $m(A)$ | the Lebesgue measure of the set $A$ | Section 0.6 |
| $A+x$ | the translate of a set $A$ of real numbers by $x$: $\{a+x:a\in A\}$ | Section 0.6 |
| $x\oplus t$ | the fractional part of the sum of $x\in[0,1)$ and a real number $t$ | Chapter 25 |
| $\int_E f\,dm$ | the Lebesgue integral of $f$ over the measurable set $E$ | Chapter 26 |
| $\int_0^1 F\,dm$ | the Aumann integral of the set-valued map $F$ | Chapter 26 |
| $m_2$ | Lebesgue measure on the plane $\mathbb{R}^2$ | Chapter 38 |
| $\Pr$ | the probability in a probability space, that is, a probability measure | Chapter 41 |
| $d_n(A)$ | the proportion of $A\subseteq\mathbb{N}$ among the first $n$ natural numbers | Chapter 41 |
| $\mu^n$ | the $n$-fold product measure of the probability measure $\mu$ | Chapter 44 |
| $\mathcal{H}$ | hypothesis class: a family of measurable subsets of $X$ | Chapter 44 |
| $\operatorname{VC}(\mathcal{H})$ | the VC dimension of the hypothesis class $\mathcal{H}$ | Chapter 44 |
| $\nu_{\bar x}(h)$ | the proportion of the points of the sample $\bar x$ that fall in $h$ | Chapter 44 |

- $x\oplus t$: when $[0,1)$ is viewed as a circle, $x\oplus t$ is the point that $x$ reaches when turned through $t$.
- $\int_0^1 F\,dm$: $F$ maps $[0,1]$ to subsets of $\mathbb{R}^n$, and the integral is the set of the integrals of all integrable choice functions of $F$.
- $\Pr$: the blackboard bold $\mathbb{P}$ does not denote probability.
- $\mu^n$: that is, the joint distribution of $n$ independent draws.
- $\mathcal{H}$: each member labels its own elements $1$ and the other elements $0$.
- $\operatorname{VC}(\mathcal{H})$: the largest number of elements of a finite set shattered by $\mathcal{H}$, or infinity when there is no largest.

## Models and forcing

| Symbol | Meaning | Introduced in |
| --- | --- | --- |
| $a_E$ | the set of the elements of $a$ in the structure $(M,E)$ | Chapter 4 |
| $\varphi^M$ | the relativization of the formula $\varphi$ to the class $M$ | Chapter 15 |
| $\mathrm{ZF}^-$ | ZF without the axiom of regularity | Chapter 15 |
| $\mathrm{WF}$ | the class of well-founded sets: the sets that belong to some $V_\alpha$ | Chapter 15 |
| $\mathrm{Def}(A)$ | the set of all definable sets over the set $A$ | Chapter 16 |
| $L_\alpha$ | the $\alpha$th level of the constructible universe | Chapter 16 |
| $\mathbf{L}$ | the constructible universe | Chapter 16 |
| $\rho_{\mathbf{L}}(x)$ | the level at which the constructible set $x$ first appears | Chapter 16 |
| $\mathbf{V}=\mathbf{L}$ | the axiom of constructibility: every set is constructible | Chapter 16 |
| $<_{\mathbf{L}}$ | the canonical well-order of the constructible sets | Chapter 16 |
| $\mathrm{ZFA}$ | set theory with atoms | Chapter 17 |
| $\mathcal{P}^\alpha(X)$ | in set theory with atoms, the $\alpha$th level starting from $X$ | Chapter 17 |
| $\operatorname{sym}_G(x)$ | the subgroup of the elements of the permutation group $G$ that do not move $x$ | Chapter 17 |
| $\operatorname{fix}_G(E)$ | the subgroup of the permutations in $G$ that fix every element of $E$ | Chapter 17 |
| $\mathbb{P}$ | a forcing poset | Chapter 18 |
| $0_{\mathbb{P}}$ | the least element of $\mathbb{P}$, the weakest condition | Chapter 18 |
| $\operatorname{Fn}(I,2)$ | the forcing poset of the finite partial functions from $I$ to $\{0,1\}$ | Chapter 18 |
| $\tau_G$ | the value of the name $\tau$ under the filter $G$ | Chapter 18 |
| $\check{x}$ | the canonical name of the set $x$ | Chapter 18 |
| $M[G]$ | the generic extension of $M$ by the generic filter $G$ | Chapter 18 |
| $\Vdash$ | forcing relation: $p\Vdash\varphi$ is read "$p$ forces $\varphi$" | Chapter 18 |
| $\pi\tau$ | the name obtained by applying the automorphism $\pi$ to the name $\tau$ | Chapter 18 |
| $\operatorname{sym}(\tau)$ | the subgroup of the automorphisms $\pi$ with $\pi\tau=\tau$ | Chapter 18 |
| $\operatorname{fix}(e)$ | the subgroup of the automorphisms that fix every element of the finite set $e$ | Chapter 18 |
| $\mathrm{HS}$ | the set of the hereditarily symmetric names in the ground model | Chapter 18 |
| $\Vdash_{\mathrm{HS}}$ | the forcing relation that speaks of truth in the symmetric extension | Chapter 18 |
| $\mathbf{L}[a]$ | the least inner model containing the real number $a$ | Chapter 19 |
| $\mathrm{OD}$ | the class of ordinal definable sets | Chapter 23 |
| $\mathrm{HOD}$ | the class of hereditarily ordinal definable sets | Chapter 23 |
| $\mathbf{L}^{\mathcal{M}}$ | for a model $\mathcal{M}$ of ZF, its own constructible universe | Chapter 27 |
| $\mathrm{TA}$ | Todorcevic's axiom, also called the open coloring axiom | Chapter 27 |
| $\mathcal{V}_M$ | the generic multiverse generated by a countable transitive model $M$ of ZFC | Chapter 37 |

- $\varphi^M$: the quantifiers are restricted to $M$.
- $\rho_{\mathbf{L}}(x)$: that is, the least ordinal $\alpha$ with $x\in L_\alpha$.
- $\mathcal{P}^\alpha(X)$: level $0$ is $X$; a successor step adds the power set of the previous level, and a limit takes the union.
- $\operatorname{Fn}(I,2)$: ordered by inclusion.
- $\check{x}$: $\check{x}=\{(\check{y},0_{\mathbb{P}}):y\in x\}$; its value under any filter is $x$.
- $\pi\tau$: $\pi\tau=\{(\pi\sigma,\pi p):(\sigma,p)\in\tau\}$.
- $\operatorname{sym}(\tau)$: that is, the $\operatorname{sym}_G$ of Chapter 17; in Chapter 18 the group is fixed as $\mathcal{G}$, so the subscript is dropped.
- $\operatorname{fix}(e)$: used for the basic Cohen model, where the automorphisms are given by permutations of $\omega$. It is the $\operatorname{fix}_G$ of Chapter 17; the group is fixed as $\mathcal{G}$, so the subscript is dropped.
- $\Vdash_{\mathrm{HS}}$: the names are taken in $\mathrm{HS}$, and the quantifiers range only over $\mathrm{HS}$.
- $\mathbf{L}[a]$: $a$ is treated as a given set, and the model is built level by level in the way the constructible universe is built.

## Descriptive set theory

| Symbol | Meaning | Introduced in |
| --- | --- | --- |
| $G(A)$ | the infinite game in which $A$ is the payoff set of I | Chapter 14 |
| $\sigma*y$ | the play in which I follows the strategy $\sigma$ and II plays the terms of $y$ in turn | Chapter 14 |
| $x*\tau$ | the play in which I plays the terms of $x$ in turn and II follows the strategy $\tau$ | Chapter 14 |
| $E_0$ | the equivalence relation on $\{0,1\}^{\mathbb{N}}$ of differing in only finitely many terms | Chapter 14 |
| $\mathrm{AD}$ | the axiom of determinacy | Chapter 24 |
| $G^{**}(B)$ | the Banach–Mazur game in which $B$ is the payoff set of I | Chapter 24 |
| $\mathbf{L}(\mathbb{R})$ | the least transitive inner model containing all real numbers | Chapter 24 |
| $L_\alpha(\mathbb{R})$ | the $\alpha$th level of $\mathbf{L}(\mathbb{R})$ | Chapter 24 |
| $\boldsymbol{\Sigma}^0_\xi$ | the Σ class at level $\xi$ of the Borel hierarchy | Chapter 25 |
| $\boldsymbol{\Pi}^0_\xi$ | the Π class at level $\xi$ of the Borel hierarchy | Chapter 25 |
| $\boldsymbol{\Sigma}^1_n$ | the Σ class at level $n$ of the projective hierarchy | Chapter 25 |
| $\boldsymbol{\Pi}^1_n$ | the Π class at level $n$ of the projective hierarchy | Chapter 25 |
| $\boldsymbol{\Delta}^1_n$ | the sets that belong to both $\boldsymbol{\Sigma}^1_n$ and $\boldsymbol{\Pi}^1_n$ | Chapter 25 |
| $P_x$ | the section of $P\subseteq X\times Y$ at $x$ | Chapter 26 |
| $P^y$ | the horizontal section of $P\subseteq X\times Y$ at $y$ | Chapter 38 |

- $G^{**}(B)$: the two players take turns playing nonempty finite sequences, and I wins when their concatenation belongs to $B$.
- $L_\alpha(\mathbb{R})$: level $0$ is $V_{\omega+1}$; a successor step takes the definable subsets, and a limit takes the union.
- $\boldsymbol{\Sigma}^0_\xi$: for $\xi=1$, the open sets; for $\xi>1$, the countable unions of sets in Π classes of lower levels.
- $\boldsymbol{\Pi}^0_\xi$: made up of the complements of the $\boldsymbol{\Sigma}^0_\xi$ sets.
- $\boldsymbol{\Sigma}^1_n$: real parameters are allowed; for $n=1$, the analytic sets.
- $\boldsymbol{\Pi}^1_n$: for $n=1$, the coanalytic sets.
- $\boldsymbol{\Delta}^1_n$: for $n=1$, the Borel sets.
- $P_x$: $P_x=\{y:(x,y)\in P\}$.
- $P^y$: $P^y=\{x:(x,y)\in P\}$.

## Other foundations

### Second-order arithmetic and reverse mathematics

| Symbol | Meaning | Introduced in |
| --- | --- | --- |
| $(Z)_n$ | the $n$th column $\{m:J(m,n)\in Z\}$ of the set $Z$ | Chapter 28 |
| $\mathrm{Z}_2$ | second-order arithmetic | Chapter 28 |
| $\mathrm{REC}$ | the family of all computable sets of natural numbers | Chapter 28 |
| $\Delta^0_1$ | definable both by a $\Sigma^0_1$ formula and by a $\Pi^0_1$ formula | Chapter 28 |
| $\mathrm{RCA}_0$ | the base system of second-order arithmetic | Chapter 28 |
| $\mathrm{WKL}_0$ | $\mathrm{RCA}_0$ together with weak Kőnig's lemma | Chapter 28 |
| $\mathrm{ACA}_0$ | the basic axioms, the induction axiom, and arithmetical comprehension | Chapter 28 |
| $\mathrm{ATR}_0$ | $\mathrm{ACA}_0$ together with arithmetical transfinite recursion | Chapter 28 |
| $\Pi^1_1\text{-}\mathrm{CA}_0$ | the basic axioms, the induction axiom, and comprehension for $\Pi^1_1$ formulas | Chapter 28 |
| $\Sigma^1_k\text{-}\mathrm{AC}_0$ | $\mathrm{ACA}_0$ together with the $\Sigma^1_k$ choice scheme | Chapter 28 |
| $\Delta^1_2\text{-}\mathrm{CA}_0$ | $\mathrm{RCA}_0$ together with $\Delta^1_2$ comprehension | Chapter 28 |
| $f\le_{\mathrm{W}}g$ | the problem $f$ is Weihrauch reducible to the problem $g$ | Chapter 28 |
| $\mathrm{LPO}$ | the problem of deciding whether a sequence of natural numbers has a term $0$ | Chapter 28 |
| $\mathrm{LLPO}$ | the problem of indicating that the terms at the even positions, or those at the odd positions, are all $0$ | Chapter 28 |
| $\mathrm{C}_{\mathbb{N}}$ | discrete choice: find an element of a nonempty subset of $\mathbb{N}$ | Chapter 28 |
| $\mathrm{C}_{\mathrm{I}}$ | interval choice: find a point in a nonempty closed interval of $[0,1]$ | Chapter 28 |
| $\mathrm{C}_{\mathrm{K}}$ | compact choice: find a point in a nonempty compact subset of $[0,1]$ | Chapter 28 |
| $f<_{\mathrm{W}}g$ | $f\le_{\mathrm{W}}g$, while $g$ is not reducible to $f$ | Chapter 28 |

- $(Z)_n$: $J$ is the pairing function of Example 0.5.2.
- $\mathrm{Z}_2$: the basic axioms, the induction axiom, and the unrestricted comprehension scheme.
- $\mathrm{REC}$: it is the least ω-model of $\mathrm{RCA}_0$.
- $\Delta^0_1$: $\Delta^0_1$ comprehension says that the sets defined in this way exist.
- $\mathrm{RCA}_0$: the basic axioms, $\Sigma^0_1$ induction, and $\Delta^0_1$ comprehension.
- $\mathrm{LPO}$: the answer is $0$ if there is such a term, and $1$ otherwise.
- $\mathrm{LLPO}$: the instances are the sequences with at most one term different from $0$. When the terms at the even positions are all $0$, $0$ is a solution, and when the terms at the odd positions are all $0$, $1$ is a solution.
- $\mathrm{C}_{\mathbb{N}}$: the instances of $\mathrm{C}_{\mathbb{N}}$, $\mathrm{C}_{\mathrm{I}}$, and $\mathrm{C}_{\mathrm{K}}$ are given by names, and a name only tells which points are not in the set.

### Type theory

| Symbol | Meaning | Introduced in |
| --- | --- | --- |
| $a:A$ | $a$ is a term of the type $A$ | Chapter 31 |
| $\mathsf{1}$ | the type with exactly one term $\star$ | Chapter 31 |
| $\mathsf{0}$ | the type with no terms; under propositions as types, falsehood | Chapter 31 |
| $\mathsf{2}$ | the type with exactly two terms, $0_{\mathsf{2}}$ and $1_{\mathsf{2}}$ | Chapter 31 |
| $A\to B$ | function type; under propositions as types, $A$ implies $B$ | Chapter 31 |
| $\lambda x.\,t$ | in type theory, the function that sends $x$ to $t$ | Chapter 31 |
| $A+B$ | the sum of types: a term of $A$ or a term of $B$, with a mark of its origin | Chapter 31 |
| $\prod_{x:A}B(x)$ | dependent product | Chapter 31 |
| $\sum_{x:A}B(x)$ | dependent sum, whose terms are $(a,b)$ with $b:B(a)$ | Chapter 31 |
| $\mathrm{pr}_1$ | the first projection of a dependent sum; the second projection is $\mathrm{pr}_2$ | Chapter 31 |
| $a=_A b$ | the identity type of the terms $a$ and $b$ of the type $A$ | Chapter 31 |
| $\mathrm{refl}_a$ | the term of $a=_A a$: the proof that $a$ is equal to itself | Chapter 31 |
| $\mathrm{ac}$ | the proof term of the type-theoretic axiom of choice | Chapter 31 |
| $\lVert A\rVert_{-1}$ | the propositional truncation of the type $A$ | Chapter 31 |
| $\mathrm{tr}(a)$ | the term of $\lVert A\rVert_{-1}$ given by $a:A$ | Chapter 31 |

- $\prod_{x:A}B(x)$: under propositions as types, it says that $B(x)$ holds for every $x:A$.
- $\sum_{x:A}B(x)$: under propositions as types, it is existence with a witness.
- $\mathrm{ac}$: $\mathrm{ac}=\lambda g.\,(\lambda x.\,\mathrm{pr}_1(g(x)),\ \lambda x.\,\mathrm{pr}_2(g(x)))$.
- $\lVert A\rVert_{-1}$: it only remembers whether $A$ has a term. The literature often drops the subscript and writes $\lVert A\rVert$; this book keeps the subscript, because double vertical bars denote a norm.

### Categories and toposes

| Symbol | Meaning | Introduced in |
| --- | --- | --- |
| $\mathrm{Hom}_{\mathcal{C}}(A,B)$ | all morphisms from $A$ to $B$ in the category $\mathcal{C}$ | Chapter 32 |
| $\mathbf{Set}$ | the category of sets: the objects are sets and the morphisms are functions | Chapter 32 |
| $G\text{-}\mathbf{Set}$ | the category of $G$-sets and the functions that preserve the action | Chapter 32 |
| $\mathrm{Id}_{\mathcal{C}}$ | the identity functor on the category $\mathcal{C}$ | Chapter 32 |
| $\mathrm{ETCS}$ | Lawvere's elementary theory of the category of sets | Chapter 32 |
| $\top\colon 1\to\Omega$ | the subobject classifier $\Omega$ and its morphism $\top$ | Chapter 32 |
| $q^A$ | the morphism $Y^A\to X^A$ induced by a morphism $q\colon Y\to X$ | Chapter 32 |
| $\mathrm{NBG}$ | von Neumann–Bernays–Gödel class theory | Chapter 32 |

- $\top\colon 1\to\Omega$: $1$ is a terminal object.
- $q^A$: in a topos; in the category of sets, $q^A$ sends $\varphi$ to $q\circ\varphi$.
- $\mathrm{NBG}$: includes the axiom of limitation of size.

### Point-free topology

| Symbol | Meaning | Introduced in |
| --- | --- | --- |
| $\bigvee S$ | the supremum of a subset $S$ of a complete lattice | Chapter 33 |
| $\mathcal{O}(X)$ | the frame of the open sets of a topological space $X$ | Chapter 33 |
| $\mathbf{2}$ | the two-element frame $\{0,1\}$ | Chapter 33 |
| $\mathrm{pt}(X)$ | all points of the locale $X$ | Chapter 33 |
| $\mathcal{N}_x$ | all open sets containing the point $x$ | Chapter 33 |
| $\mathrm{RO}(\mathbb{R})$ | the frame of all regular open sets of the real line | Chapter 33 |
| $\langle G\mid R\rangle$ | the frame given by the generators $G$ and the relations $R$ | Chapter 33 |
| $\iota_i(u)$ | the generator that corresponds to the open set $u$ of the $i$th factor | Chapter 33 |
| $\bigoplus_{i\in I}\mathcal{O}(X_i)$ | the frame of the product of the family of locales $(X_i)$ | Chapter 33 |
| $\operatorname{Idl}(B)$ | the frame of all ideals of the Boolean algebra $B$ | Chapter 33 |
| ${\downarrow}b$ | the ideal of all elements not greater than $b$ | Chapter 33 |
| $b\Subset a$ | there is $c$ with $b\wedge c=0$ and $c\vee a=1$ | Chapter 33 |
| $C(X)$ | the complex-valued continuous functions on a compact Hausdorff space $X$ | Chapter 33 |
| $\Sigma_A$ | the spectrum of a commutative $C^*$-algebra $A$, a compact locale | Chapter 33 |
| $[\lambda y<q]$ | the generators of $\mathbf{Fn}(E)$ | Chapter 33 |
| $\mathbf{Fn}(E)$ | the frame of the unit ball of the dual space of a real normed space $E$ | Chapter 33 |

- $\mathcal{O}(X)$: ordered by inclusion; when $X$ is a locale, it means the frame of $X$.
- $\mathrm{pt}(X)$: the points are the completely prime filters of the frame.
- $\mathcal{N}_x$: it is a completely prime filter of the frame of open sets.
- $\iota_i(u)$: in the frame of the product locale.
- $\operatorname{Idl}(B)$: here an ideal may be equal to $B$.
- $b\Subset a$: in a frame of open sets, this means that the closure of $b$ is contained in $a$.
- $C(X)$: they form a commutative $C^*$-algebra.
- $[\lambda y<q]$: read "the value of the functional at $y$ is less than $q$".
- $\mathbf{Fn}(E)$: given by the generators $[\lambda y<q]$, it is a point-free description of the unit ball; the boldface distinguishes it from the $\operatorname{Fn}(I,2)$ of Chapter 18.

### New Foundations and positive set theory

| Symbol | Meaning | Introduced in |
| --- | --- | --- |
| $\mathrm{TST}$ | the simple theory of types | Chapter 34 |
| $\tau(x)$ | the level of the variable $x$ | Chapter 34 |
| $\mathrm{NF}$ | Quine's New Foundations | Chapter 34 |
| $\mathcal{P}_1(A)$ | the set of all singleton subsets of $A$ | Chapter 34 |
| $\mathrm{T}(\kappa)$ | the operation $\mathrm{T}$ of NF | Chapter 34 |
| $\mathrm{NFU}$ | New Foundations with atoms allowed | Chapter 34 |
| $\mathrm{T}[s]$ | the sequence obtained by applying $\mathrm{T}$ to the sequence $s$ term by term | Chapter 34 |
| $\mathrm{GPK}^+_\infty$ | Esser's positive set theory | Chapter 34 |

- $\mathrm{TST}$: the variables are divided into levels, and membership points only from one level to the level above it.
- $\tau(x)$: the level carried by a variable in the simple theory of types, or the value at $x$ of the level function of a stratified formula.
- $\mathrm{NF}$: the axiom of extensionality plus the stratified comprehension scheme.
- $\mathrm{T}(\kappa)$: $\mathrm{T}(\lvert A\rvert)=\lvert\mathcal{P}_1(A)\rvert$.
- $\mathrm{T}[s]$: used in the proof of Specker's theorem; the notation is Holmes's.
- $\mathrm{GPK}^+_\infty$: the axiom of extensionality, the generalized positive comprehension scheme, the axiom of closure, and the axiom of infinity.
