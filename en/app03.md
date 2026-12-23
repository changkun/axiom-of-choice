# Appendix 3: Choice Principles Needed by Common Theorems

Before repairing a piece of furniture, one first looks at which tools the job needs. Some jobs need only a screwdriver, some need a wrench, and some cannot be done without a power drill. A power drill can do the work of a screwdriver, but a wrench and a screwdriver cannot stand in for each other. Proving a theorem likewise starts with the question of what it needs. Are the axioms of ZF alone (Section 0.2) enough, or does a choice principle have to be added, and which one? The chapters of this book write the answer at the end of the title of each theorem, lemma, proposition, and corollary; it is called the label of that result. This appendix collects the statements that mathematicians often look up and sorts them by subject into eight groups. They are analysis, algebra, topology, measure and probability, functional analysis, combinatorics, logic, and set theory. Each row gives the statement, its label, and where it is in the book.

## How to read the tables

There are five labels: [ZF], [countable choice], [dependent choice], [ultrafilter lemma], [axiom of choice]. [ZF] means that the axioms of ZF alone suffice to prove the statement. The other four stand, in order, for the axiom of countable choice, the axiom of dependent choice, the ultrafilter lemma, and the axiom of choice. The first three of these are defined in Chapter 7, and the axiom of choice in Chapter 1. A label says that ZF together with that principle proves the statement. Of the five principles, each chapter takes the weakest one known to suffice. Where it could not be found out whether a weaker principle suffices, the label names the one used by the cited proof, and the chapter says so (see below). A statement equivalent to the axiom of choice is labeled [axiom of choice · equivalent], and its chapter also derives the axiom of choice from the statement in ZF. A label is about provability, not about whether the statement is true, nor about how one particular proof is written. The usual proof of the Hahn–Banach theorem (Theorem 9.3) uses Zorn's lemma. Its label is nevertheless [ultrafilter lemma], because it also has a proof that uses only the ultrafilter lemma (Theorem 7.14).

The five principles do not form a single line. The axiom of choice implies the axiom of dependent choice (Theorem 7.3), which implies the axiom of countable choice (Theorem 7.4). The axiom of choice also implies the ultrafilter lemma (Theorem 7.8). None of these implications can be reversed, provided that ZF is consistent. Neither the axiom of dependent choice nor the ultrafilter lemma implies the axiom of choice, and the axiom of countable choice does not imply the axiom of dependent choice (Section 7.7). The ultrafilter lemma and the axiom of countable choice do not imply each other, and neither do the ultrafilter lemma and the axiom of dependent choice. Here too ZF is assumed to be consistent. In the basic Cohen model the ultrafilter lemma holds and the axiom of countable choice fails, so the ultrafilter lemma does not imply the axiom of countable choice. In Shelah's Baire property model the axiom of dependent choice holds and the ultrafilter lemma fails, so the axiom of dependent choice does not imply the ultrafilter lemma (Section 19.7). So a statement labeled [countable choice] or [dependent choice] is not necessarily provable from the ultrafilter lemma. A statement labeled [ultrafilter lemma] is not necessarily provable from the axiom of dependent choice either. Sometimes two principles, neither of which implies the other, each suffice to prove a statement. The label then names the one used by the proof in its chapter, and the note below the table names the other. For example, Kőnig's lemma (Theorem 13.2) is labeled [countable choice], and the ultrafilter lemma also proves it.

The tables and notes also use the following principles, with the place where each is defined in parentheses. Chapter 7 defines $\mathrm{AC}_\omega(\mathbb{R})$ (Definition 7.1), the Boolean prime ideal theorem (Definition 7.6), the Krein–Milman theorem (Definition 7.7), and the ordering principle (Definition 7.8). It also defines the axiom of choice for finite sets and the axiom of choice for n-element sets (Definition 7.9). The axiom of choice for two-element sets is the case $n=2$. Other chapters define the axiom of countable choice for finite sets (Definition 13.5), the partition principle (Definition 20.2), the axiom of determinacy (Section 24.1), and projective determinacy (Definition 25.4). The continuum hypothesis $\mathrm{CH}$ is in Definition 0.5.4, and the generalized continuum hypothesis $\mathrm{GCH}$ in Definition 16.4. The notes mention four models. They are the basic Cohen model (Definition 18.10), the Feferman–Lévy model (Definition 19.4), the Solovay model (Definition 19.6), and Shelah's Baire property model (item 3 of Theorem 19.5 and the paragraph after it, Section 19.5). The appendix "Implication Diagrams" draws the relations between these principles, and the appendix "Table of Models" lists the statements that hold and that fail in each model.

A label without the word "equivalent" does not say that the statement is equivalent to that principle, nor does it necessarily say that weaker principles do not suffice. Some chapters prove that other principles do not suffice. For example, the Hahn–Banach theorem is labeled [ultrafilter lemma]. Assuming ZF is consistent, the axiom of dependent choice does not imply it, and it does not imply the ultrafilter lemma (Section 9.3). So of the five principles only the ultrafilter lemma and the axiom of choice prove it, while the Hahn–Banach theorem itself is strictly weaker than the ultrafilter lemma. Other labels only name the principle used by the cited proof, and the chapter does not answer whether a weaker principle suffices. For example, the Borel determinacy theorem (Theorem 24.8) is labeled [axiom of choice]. Chapter 24 explains that this label is taken from Martin's proof and does not mean that the axiom of choice is necessary. Such cases are stated in the notes below the tables. Whenever a note says that some theory cannot prove some statement, or that one principle does not imply another, it carries the consistency assumption written in the chapter. Most often the assumption is that ZF is consistent. Others are that ZFC plus "there is an inaccessible cardinal" is consistent, that ZF plus the axiom of determinacy is consistent, and so on. A row without a note below its table means that the chapters give no further conclusion beyond the label.

A label refers to the whole statement of the theorem. When the statement carries a condition, the label says what is needed to derive the conclusion from the condition, not what the conclusion itself needs. Theorem 8.2 says that $\mathbb{R}$ has a Hamel basis if it can be well-ordered, and is labeled [ZF]. Corollary 8.3 says that $\mathbb{R}$ has a Hamel basis, and is labeled [axiom of choice]. A theorem of the form "in ZF, A implies B" is also labeled [ZF]; for example, Theorem 7.14 says that the ultrafilter lemma implies the Hahn–Banach theorem. A metatheorem asserting that some theory proves some sentence is also labeled [ZF]. Once written as a sentence of the language of set theory, it is provable in ZF (Section 0.1). A metatheorem asserting that one theory is consistent relative to another (Definition 15.2) speaks about transforming formal proofs and is not a sentence of the language of set theory. Its [ZF] says that the argument does not use the axiom of choice (the beginning of Chapter 15). In the tables, statements of these kinds are written with their conditions as the chapters give them. They are not to be read as saying that the conclusion holds in ZF.

Each table has three columns. The first column is the statement, together with the conditions its chapter gives, written briefly; the exact statement and notation are those of its chapter. The second column copies the label from the chapter. The third column is the number of the statement; when the same statement appears in several chapters, all its numbers are listed. Two theorems with similar content are sometimes merged into one row; the first column then gives what they have in common, and the note below the table states the difference. The notes below the tables give, by number, what the chapters conclude about whether weaker principles suffice, and sometimes also fill in what the first column leaves out. The proofs and the original literature for each row are in its chapter. For statements not in the tables, the data of Howard and Rubin, introduced in Chapter 7, Section 7.7, are the standard tool for looking them up.

## Analysis

Real numbers, sequences, and continuous functions. The Baire category theorem is under topology, Lebesgue measure under measure and probability, and the theorems on Banach spaces under functional analysis.

### Real numbers and continuous functions

| Statement | Label | Where |
| --- | --- | --- |
| A nonempty set of real numbers that is bounded above has a supremum | [ZF] | Theorem 0.4.6 |
| The closed interval $[a,b]$ is a compact space | [ZF] | Theorem 0.6.4 |
| A continuous real function on a closed interval or a closed rectangle is bounded and attains its minimum | [ZF] | Theorem 29.5 |
| For a family of nonempty closed sets of real numbers that are bounded above, taking the supremum is a choice function | [ZF] | Theorem 2.9 |
| The real algebraic numbers form a countable set | [ZF] | Theorem 2.2 |
| If $A\subseteq\mathbb{R}$ meets every interval $(x-1/n,x+1/n)$, then $A$ contains a sequence converging to $x$ | [countable choice] | Theorem 2.3 |
| $f\colon\mathbb{R}\to\mathbb{R}$ is continuous at a point if and only if it is sequentially continuous at that point | [countable choice] | Theorem 2.4 |
| Every $f\colon\mathbb{R}\to\mathbb{R}$ that is sequentially continuous everywhere is continuous everywhere | [ZF] | Theorem 2.5 |
| $\mathrm{AC}_\omega(\mathbb{R})$ and the conclusions of Theorem 2.3 and Theorem 2.4 (for all $A$, $f$, and $x$) are equivalent | [ZF] | Theorem 2.6 |
| If $\mathbb{R}$ has an infinite Dedekind-finite subset, there is a function that is sequentially continuous but not continuous at a point | [ZF] | Theorem 20.12 |

- Theorem 2.3, Theorem 2.4: by Theorem 2.6, "the conclusion of Theorem 2.3 holds for all $A$ and $x$" and "the conclusion of Theorem 2.4 holds for all $f$ and $x$" are each equivalent in ZF to $\mathrm{AC}_\omega(\mathbb{R})$. Assuming ZF is consistent, ZF cannot prove $\mathrm{AC}_\omega(\mathbb{R})$ (Section 2.2, Theorem 18.8). When $A\subseteq\mathbb{Q}$ or $A$ is an open interval, the conclusion of Theorem 2.3 holds in ZF (Section 2.2). In the basic Cohen model $\mathbb{R}$ has an infinite Dedekind-finite subset. So by Theorem 20.12 there is a function there that is sequentially continuous but not continuous at a point (Section 20.5).

### Additive functions and hyperreal numbers

| Statement | Label | Where |
| --- | --- | --- |
| If $\mathbb{R}$ has a Hamel basis, there is an additive function that is discontinuous everywhere | [ZF] | Theorem 8.5 |
| The graph of an additive function not of the form $f(x)=cx$ is dense in the plane | [ZF] | Theorem 8.6 |
| There is an additive function that is discontinuous everywhere and whose graph is dense in the plane | [axiom of choice] | Corollary 8.7 |
| Given a nonprincipal ultrafilter on $\mathbb{N}$, every finite hyperreal number is infinitely close to exactly one real number | [ZF] | Theorem 12.5 |

- Corollary 8.7: choice is used only for the existence of a Hamel basis (Theorem 8.5, Theorem 8.6). Assuming ZF is consistent, ZF plus the axiom of dependent choice cannot prove it (Section 8.2).
- Theorem 12.5: transferring a general sentence from $\mathbb{R}$ to the hyperreal numbers requires Corollary 12.1 with index set $\mathbb{N}$, and for this only $\mathrm{AC}_\omega(\mathbb{R})$ is needed (Section 12.5). Section 12.5 explains that as soon as an elementary extension of $\mathbb{R}$ has an element that is not a real number, a nonprincipal ultrafilter on $\mathbb{N}$ can be defined. So if ZFC is consistent, ZF cannot prove that hyperreal numbers satisfying the transfer principle exist.

### Metric spaces

| Statement | Label | Where |
| --- | --- | --- |
| In a separable complete metric space, a nested sequence of nonempty closed sets whose diameters tend to $0$ has exactly one point in common | [ZF] | Lemma 22.1 |
| The same conclusion in a complete metric space; subsets of a separable metric space are separable | [countable choice] | Proposition 22.1 |
| Five basic results of analysis under the axiom of dependent choice | [dependent choice] | Theorem 22.3 |

- Proposition 22.1: the label is the principle used by the proof. Assuming ZF is consistent, item 2 cannot be proved in ZF (Section 22.1).
- Theorem 22.3: the statement opens with "Suppose that the axiom of dependent choice holds" and has five conclusions. Item 1 is the Baire category theorem for complete metric spaces, and item 2 is the countable additivity of Lebesgue measure. Item 3 gives the sequential characterizations of closure and continuity in metric spaces. Item 4 is the uniform boundedness principle, the open mapping theorem, and the closed graph theorem, and item 5 is Theorem 22.1 for every Hilbert space. Conversely, item 1 implies the axiom of dependent choice (Theorem 7.7). Assuming ZF is consistent, the axiom of countable choice does not imply the axiom of dependent choice (Section 7.7), so the label cannot be weaker. Each of the other items has a proof that uses only the axiom of countable choice (Section 22.4); for item 4 see Theorems 9.5 to 9.7.

## Algebra

### Vector spaces, rings, and fields

| Statement | Label | Where |
| --- | --- | --- |
| If a finite set spans a vector space, some subset of this set is a basis | [ZF] | Theorem 0.6.1 |
| Given a well-order on a spanning set, the subset picked out along the well-order is a basis | [ZF] | Proposition 8.1 |
| Every vector space has a basis | [axiom of choice · equivalent] | Theorem 6.8 |
| If $\mathbb{R}$ can be well-ordered, $\mathbb{R}$ has a Hamel basis | [ZF] | Theorem 8.2 |
| $\mathbb{R}$, as a vector space over $\mathbb{Q}$, has a basis, that is, a Hamel basis | [axiom of choice] | Corollary 8.3 |
| A commutative ring with identity and $1\neq0$ has a maximal ideal | [axiom of choice · equivalent] | Theorem 6.9 |
| In a countable commutative ring with identity, every proper ideal is contained in some maximal ideal | [ZF] | Theorem 8.18 |
| A maximal ideal of a commutative ring is a prime ideal | [ZF] | Theorem 0.6.3 |
| In a polynomial ring in finitely many variables over a field, every ideal is finitely generated (Hilbert's finite basis theorem) | [ZF] | Proposition 35.2 |
| The algebraic numbers among the complex numbers form a countable algebraic closure of $\mathbb{Q}$ | [ZF] | Theorem 8.15 |
| A countable field has a countable algebraic closure, and any two countable algebraic closures are isomorphic | [ZF] | Theorem 8.16 |
| Every field has an algebraic closure, and any two algebraic closures are isomorphic | [ultrafilter lemma] | Theorem 8.17 |
| The Boolean prime ideal theorem implies the ultrafilter lemma, and conversely | [ZF] | Theorem 7.9, Theorem 7.10 |

- Theorem 0.6.3: "every commutative ring with identity and $1\neq0$ has a prime ideal" is equivalent to the ultrafilter lemma (Section 0.6).
- Theorem 8.2, Corollary 8.3: all that is needed is that $\mathbb{R}$ can be well-ordered. Assuming ZF is consistent, the axiom of dependent choice cannot prove Corollary 8.3, and the existence of a Hamel basis does not imply that $\mathbb{R}$ can be well-ordered. Whether the ultrafilter lemma can prove Corollary 8.3 is recorded as unknown in the data of Howard and Rubin (Section 8.2).
- Theorem 8.18: the same holds when the ring can be well-ordered. For a general Noetherian ring, the usual argument that obtains a maximal ideal from the ascending chain condition uses the axiom of dependent choice (Section 8.6).
- Proposition 35.2: another common proof picks out elements of least degree one after another and uses the axiom of dependent choice. The proof of Proposition 35.2 picks only finitely many times (the remark after Proposition 35.2).
- Theorem 8.17: the ultrafilter lemma implies it (Theorem 7.15). Assuming ZF is consistent, neither the existence part nor the uniqueness part can be proved in ZF. Whether the axiom of countable choice or the axiom of dependent choice implies them is recorded as unknown in the data of Howard and Rubin (Section 8.5). Under the same assumption, ZF also cannot prove that any two algebraic closures of $\mathbb{Q}$ are isomorphic. For this statement the axiom of countable choice or the ultrafilter lemma is enough (Section 8.5, Section 8.6).
- Theorem 7.9, Theorem 7.10: the first theorem says that the Boolean prime ideal theorem implies the ultrafilter lemma, and the second says the converse. Together, they make the two equivalent in ZF (Section 7.4).

### Groups and categories

| Statement | Label | Where |
| --- | --- | --- |
| Every subgroup of a free group is a free group (Nielsen–Schreier theorem) | [axiom of choice] | Theorem 8.8 |
| Every subgroup of a free group whose basis can be well-ordered is a free group | [ZF] | Proposition 8.9 |
| The Nielsen–Schreier theorem implies that every family of two-element sets has a choice function | [ZF] | Proposition 8.10 |
| Every divisible abelian group is injective | [axiom of choice · equivalent] | Theorem 8.14 |
| Every epimorphism in the category of sets has a right inverse | [axiom of choice · equivalent] | Theorem 32.1 |
| A full, faithful, and essentially surjective functor between small categories has a quasi-inverse | [axiom of choice · equivalent] | Theorem 32.3 |
| A topos in which every epimorphism has a right inverse is a Boolean topos | [ZF] | Theorem 32.4 |
| The category of $G$-sets of a group $G$ satisfies the internal axiom of choice | [axiom of choice · equivalent] | Theorem 32.5 |

- Theorem 8.8: assuming ZF is consistent, ZF cannot prove it, and neither the axiom of dependent choice nor the ultrafilter lemma implies it. It implies the axiom of choice for finite sets (Section 8.3). Whether it implies the axiom of choice, that is, whether it is equivalent to the axiom of choice, still has no accepted answer (Section 8.3, the appendix "Open Problems").
- Theorem 32.1: its converse direction is obtained from Theorem 6.3.

## Topology

### Compactness

| Statement | Label | Where |
| --- | --- | --- |
| $\{0,1\}^{\mathbb{N}}$ with the product topology is a compact space | [ZF] | Proposition 9.1 |
| The product of a family of compact topological spaces is a compact space (Tychonoff's theorem) | [axiom of choice · equivalent] | Theorem 6.10 |
| The product of a family of compact Hausdorff spaces is a compact space | [ultrafilter lemma] | Theorem 9.1 |
| The ultrafilter lemma holds if and only if every product of compact Hausdorff spaces is a compact space | [ZF] | Theorem 7.13 |
| An ultrafilter on a compact space has at least one limit, and an ultrafilter on a Hausdorff space has at most one limit | [ZF] | Lemma 9.1 |
| A topological space in which every ultrafilter has a limit is a compact space | [ultrafilter lemma] | Lemma 9.2 |
| Every topological space has a Stone–Čech compactification | [ultrafilter lemma] | Theorem 9.2 |
| A continuous map from a simplex to itself has a fixed point (Brouwer fixed point theorem) | [ZF] | Theorem 42.8 |

- Proposition 9.1: when the factors are replaced by arbitrary compact spaces, there is no rule such as "take $0$". The statement that every product of compact spaces indexed by $\mathbb{N}$ is compact implies the axiom of countable choice (Section 9.1).
- Theorem 9.1: in ZF, the ultrafilter lemma, Theorem 9.1, and "every $\{0,1\}^I$ is compact" are equivalent (Section 9.1, Theorem 7.13).
- Lemma 9.2: assuming ZF is consistent, ZF cannot prove it (Section 9.1).
- Theorem 9.2: in ZF, the existence of Stone–Čech compactifications is equivalent to the ultrafilter lemma (Section 9.2).
- Theorem 42.8: the proof is carried out in the subsystem $\mathrm{WKL}_0$ of Chapter 28 and uses no choice at all (Section 42.6).

### The Baire category theorem

| Statement | Label | Where |
| --- | --- | --- |
| In a separable complete metric space, the intersection of countably many dense open sets is dense | [ZF] | Theorem 0.6.5 |
| In a complete metric space, the intersection of countably many dense open sets is dense (Baire category theorem) | [dependent choice] | Theorem 7.6 |
| The Baire category theorem implies the axiom of dependent choice | [ZF] | Theorem 7.7 |

- Theorem 7.6, Theorem 7.7: together, they make the Baire category theorem equivalent in ZF to the axiom of dependent choice (Section 7.3). When the space is separable, no choice is needed (Theorem 0.6.5).

### Point-free topology

| Statement | Label | Where |
| --- | --- | --- |
| The product locale of compact locales is compact | [ZF] | Theorem 33.1 |
| Boolean algebras correspond to a class of compact locales (point-free form of the Stone representation theorem) | [ZF] | Theorem 33.3 |
| The ultrafilter lemma is equivalent to the Stone representation theorem, and also to "every compact locale whose frame is regular is spatial" | [ZF] | Theorem 33.4 |

- Theorem 33.1: with the lattice of open sets in place of points, Tychonoff's theorem holds in ZF. Back in spaces with points, the general case needs the axiom of choice, and the case of compact Hausdorff spaces needs the ultrafilter lemma (Chapter 33).

## Measure and probability

### Lebesgue measure

| Statement | Label | Where |
| --- | --- | --- |
| Elementary properties of Lebesgue outer measure: it is monotone, finitely subadditive, and translation invariant, and the outer measure of an interval is its length | [ZF] | Theorem 0.6.6 |
| Lebesgue outer measure is countably subadditive | [countable choice] | Theorem 20.13 |
| Lebesgue outer measure is an outer measure; the Lebesgue measurable sets form a σ-algebra containing all Borel sets, on which Lebesgue measure is countably additive and translation invariant | [countable choice] | Theorem 0.6.7 |
| If $\mathbb{R}$ is a union of countably many countable sets, a measure that gives singletons measure $0$ also gives $\mathbb{R}$ measure $0$ | [ZF] | Theorem 20.14 |
| Almost every section of a Lebesgue measurable set in the plane is measurable; the set is a null set if and only if almost every horizontal section is a null set, and also if and only if almost every vertical section is a null set (Fubini's theorem for null sets) | [countable choice] | Theorem 38.3 |
| There is a probability model of a fair coin on $\{0,1\}^{\mathbb{N}}$ | [countable choice] | Theorem 41.2 |
| If $\{0,1\}^{\mathbb{N}}$ is a union of countably many countable sets, there is no Borel probability measure of a fair coin | [ZF] | Theorem 41.3 |
| A Borel probability measure on a Polish space is concentrated on a compact set up to an arbitrarily small measure | [ZF] | Theorem 22.2 |

- Theorem 0.6.6: that a set of outer measure $0$ is a Lebesgue measurable set also holds in ZF.
- Theorem 0.6.7, Theorem 20.13: assuming ZF is consistent, ZF cannot prove that Lebesgue measure is countably additive. In the Feferman–Lévy model $\mathbb{R}$ is a union of countably many countable sets. So by Theorem 20.14 there is no countably additive measure there that is defined on all Borel sets and gives each interval its length (Section 20.5). Under the same assumption, countable additivity also does not imply the axiom of countable choice (Section 10.6). For the situation under the axiom of dependent choice, see Theorem 22.3.
- Theorem 20.14: the measure is defined on a σ-algebra that contains all singletons.
- Theorem 38.3: the label records countable choice on the basis of Fremlin's check. This does not mean that countable choice is necessary, and Chapter 38 does not discuss whether ZF suffices (Section 38.4).
- Theorem 41.2: the model is a σ-algebra on $\{0,1\}^{\mathbb{N}}$ containing all Borel sets together with a probability measure on it. The set of sequences that begin with a given binary string of length $n$ has measure $2^{-n}$. Flipping a given term of every sequence does not change the measure. By Theorem 41.3, assuming ZF is consistent, the label cannot be replaced by [ZF] (Section 41.2).

### Nonmeasurable sets

| Statement | Label | Where |
| --- | --- | --- |
| There is a Vitali set | [axiom of choice] | Theorem 10.1 |
| A Vitali set is in the domain of no solution of the measure problem | [ZF] | Theorem 10.2 |
| A Vitali set is not a Lebesgue measurable set | [countable choice] | Corollary 10.1 |
| The measure problem has no solution: there is no measure on $\mathcal{P}(\mathbb{R})$ that is translation invariant, countably additive, and gives $[0,1)$ measure $1$ | [axiom of choice] | Theorem 10.3 |
| There is no rotation-invariant, countably additive probability on all subsets of $[0,1)$ | [axiom of choice] | Theorem 41.1 |
| There is a Bernstein set | [axiom of choice] | Theorem 10.4 |
| A Bernstein set is not a Lebesgue measurable set | [countable choice] | Theorem 10.5 |
| Neither Vitali sets nor Bernstein sets have the Baire property | [ZF] | Proposition 10.3 |
| If $\mathbb{R}$ can be well-ordered, there are sets of real numbers without the regularity properties, and the measure problem has no solution | [ZF] | Theorem 38.1 |
| A well-order on $[0,1]$, as a set in the plane, is not a Lebesgue measurable set | [countable choice] | Theorem 38.4 |
| The axiom of choice implies that there are nonmeasurable sets of real numbers and sets of real numbers without the Baire property | [ZF] | Theorem 39.1 |
| The Hahn–Banach theorem implies that there is a nonmeasurable set of real numbers, and also implies the conclusion of the Banach–Tarski theorem | [ZF] | Theorem 39.2 |
| If every set of real numbers is Lebesgue measurable, $\omega_1$ is an inaccessible cardinal in $\mathbf{L}$ (Shelah) | [countable choice] | Theorem 19.4 |

- Theorem 10.1, Theorem 10.4: "$\mathbb{R}$ can be well-ordered" is enough. Assuming ZF is consistent, the axiom of dependent choice cannot prove them: in Shelah's Baire property model, by Proposition 10.3, neither kind of set exists (Section 10.6).
- Corollary 10.1, Theorem 10.5: the countable choice comes from the countable additivity of Lebesgue measure (Section 10.3, Section 10.5).
- Theorem 10.3, Theorem 41.1: choice is used only to take a Vitali set, and "$\mathbb{R}$ can be well-ordered" is enough (item 2 of Theorem 38.1, Section 41.1). Assuming ZFC plus "there is an inaccessible cardinal" is consistent, the axiom of dependent choice cannot prove them. The reason is that in the Solovay model Lebesgue measure is defined on all sets of real numbers (Section 10.6, Proposition 41.1). This book makes no claim about whether the ultrafilter lemma suffices to prove Theorem 41.1 (Section 41.1).
- Theorem 38.1: the set given by item 1 and its complement are both uncountable, both contain no nonempty perfect set, and both lack the Baire property.
- Theorem 38.4: choice is used only where Theorem 38.3 is cited, which is why the label records countable choice. The well-order in the hypothesis already provides a good deal of choice by itself, and Chapter 38 does not present countable choice as necessary (Section 38.4).
- Theorem 39.1: it also says that the ultrafilter lemma implies that some subset of $\{0,1\}^{\mathbb{N}}$ does not have the Baire property. General theorems equivalent to the axiom of choice, such as "every vector space has a basis", also imply the conclusion of item 1.
- Theorem 39.2: apart from the Hahn–Banach theorem, the two proofs use no choice principle; by Theorem 7.14, the ultrafilter lemma also implies the two conclusions (Chapter 39). Assuming ZFC plus "there is an inaccessible cardinal" is consistent, the axiom of dependent choice does not imply that there is a nonmeasurable set. Shelah proved that this assumption cannot be removed (Section 10.6).
- Theorem 19.4: Shelah's proof uses only that $\aleph_1$ is regular, for which the axiom of countable choice is enough (Theorem 19.2). The ultrafilter lemma also implies the theorem, because it implies that there is a nonmeasurable set, so that the hypothesis of the theorem fails (Section 19.5).

### Paradoxical decompositions and finitely additive measures

| Statement | Label | Where |
| --- | --- | --- |
| The free group on two generators, acting by left multiplication, has a paradoxical decomposition | [ZF] | Theorem 11.1 |
| There is a countable set in the plane that has a paradoxical decomposition using only two pieces (Sierpiński–Mazurkiewicz) | [ZF] | Theorem 11.2 |
| A free action of the free group on two generators on a nonempty set has a paradoxical decomposition | [ultrafilter lemma] | Theorem 11.3 |
| The sphere minus a countable set has a paradoxical decomposition by the rotation group (Hausdorff paradox) | [ultrafilter lemma] | Theorem 11.4 |
| The closed unit ball has a paradoxical decomposition by the isometry group (Banach–Tarski theorem) | [ultrafilter lemma] | Theorem 11.5 |
| Any two bounded sets in $\mathbb{R}^3$ with nonempty interior are equidecomposable | [ultrafilter lemma] | Corollary 11.1 |
| No nonempty subset of the line has a paradoxical decomposition | [ZF] | Theorem 11.6 |
| A nonempty set acted on by an amenable group has no paradoxical decomposition | [ZF] | Theorem 11.7 |
| On the line and in the plane there is a finitely additive, isometry-invariant measure extending Lebesgue measure (Banach's measure) | [ultrafilter lemma] | Theorem 11.8 |
| There is a finitely additive probability on all subsets of $[0,1)$ that is rotation-invariant and equals Lebesgue measure on measurable sets | [ultrafilter lemma] | Corollary 41.1 |
| There is a finitely additive probability on all subsets of $\mathbb{N}$ that is translation invariant and gives each set with a density the value of its density | [ultrafilter lemma] | Theorem 41.4 |
| If every subset of $\{0,1\}^{\mathbb{N}}$ has the Baire property, every finitely additive real function on $\mathcal{P}(\mathbb{N})$ is given by an absolutely summable sequence | [countable choice] | Theorem 22.4 |

- Theorems 11.3 to 11.5: only one step of the proofs needs choice, namely taking a representative from each orbit. Pawlikowski proved that the conclusion of this step can also be obtained without taking representatives, using only the Hahn–Banach theorem (Theorem 39.2). Assuming ZFC plus "there is an inaccessible cardinal" is consistent, the axiom of dependent choice cannot prove them (Section 11.4, the summary of Chapter 11). Corollary 11.1 follows from Theorem 11.5 in ZF (the proof idea of Corollary 11.1).
- Theorem 11.8: the measure assigns a nonnegative real number to every bounded subset of the line or the plane. It is additive on disjoint bounded sets, is invariant under isometries, and equals Lebesgue measure on bounded Lebesgue measurable sets.
- Theorem 11.8, Corollary 41.1: the label is the principle used by the cited proof. This book makes no claim about whether the axiom of dependent choice is also enough (Section 11.6, Section 41.3).
- Theorem 41.4: the Hahn–Banach theorem is enough; assuming ZF is consistent, the axiom of dependent choice is not enough (Section 41.3, the summary of Chapter 41).
- Theorem 22.4: it is written as a conditional statement in ZF, and the label gives the principle used by the proof (Section 22.5). The function $\nu$ in question satisfies $\nu(A)=\sum_{n\in A}\nu(\{n\})$ for every $A\subseteq\mathbb{N}$, and this series converges absolutely. Choice is used only in the step "a union of countably many meager sets is meager", for which $\mathrm{AC}_\omega(\mathbb{R})$ is enough (Section 22.5).

### Measurable selection, control, and learning

| Statement | Label | Where |
| --- | --- | --- |
| A measurable set-valued map into a Polish space whose values are nonempty closed sets has a measurable choice function (Kuratowski–Ryll-Nardzewski theorem) | [ZF] | Theorem 26.7 |
| An analytic set in the product of two Polish spaces has a uniformization that is measurable with respect to the σ-algebra generated by the analytic sets (Jankov–von Neumann theorem) | [dependent choice] | Theorem 26.3 |
| A trajectory satisfying a differential relation has a measurable control (Filippov's lemma) | [countable choice] | Lemma 26.1 |
| A measurable closed-set-valued map dominated by an integrable function has a nonempty Aumann integral | [countable choice] | Proposition 26.3 |
| A Borel cost function bounded below has ε-optimal measurable decision rules | [dependent choice] | Proposition 26.2 |
| The expected cost of a measurable decision rule is not less than the integral of the optimal value, and can come arbitrarily close to it | [dependent choice] | Proposition 41.2 |
| Stochastic dynamic programming with finitely many stages (Bertsekas–Shreve) | [dependent choice] | Theorem 41.5 |
| A universally separable hypothesis class of Borel sets on $[0,1]$ with finite VC dimension is learnable | [countable choice] | Theorem 44.1 |
| For the guessing scheme of Theorem 14.2 obtained from a transversal, the event that the person numbered $n$ guesses right is not measurable for infinitely many $n$ | [countable choice] | Corollary 41.2 |

- Theorem 26.7: separability replaces choice, and the proof does not use the axiom of choice (Section 26.5).
- Lemma 26.1: let $U$ be a nonempty compact set, and let a continuous function $x$ satisfy $x'(t)\in\{f(t,x(t),u):u\in U\}$ almost everywhere. Then there is a Lebesgue measurable $u$ such that $x'(t)=f(t,x(t),u(t))$ holds almost everywhere.
- Lemma 26.1, Proposition 26.3: the measurable selection theorem uses only ZF, and choice enters only through Lebesgue measure (Section 26.6). The set-valued map of Proposition 26.3 is defined on $[0,1]$, and its values are nonempty closed sets of $\mathbb{R}^n$.
- Proposition 26.2: the cost function is defined on a Borel set in a product of Polish spaces all of whose sections are nonempty. Item 2 says that there is a universally measurable rule that is optimal at the points where the optimal value is attained.
- Theorem 41.5: the value functions are given by a recursion, and there are ε-optimal universally measurable decision plans; when all the infima are attained, there is an optimal plan.
- Theorem 26.3, Proposition 26.2, Proposition 41.2, Theorem 41.5: the theorems of Chapter 26 are all proved in ZF plus the axiom of dependent choice. Chapter 41 explains that the labels of Proposition 26.2, Proposition 41.2, and Theorem 41.5 rest on this framework, in which the theory of analytic sets is developed. They do not say that the axiom of dependent choice is necessary (Section 41.5).
- Theorem 44.1: Chapter 44 attributes it to Blumer, Ehrenfeucht, Haussler, and Warmuth. The measure theory of Chapter 44 uses the axiom of countable choice, because product measures are needed; whether ZF is enough is not discussed there (the remark after Proposition 44.1).

## Functional analysis

### The Hahn–Banach theorem and dual spaces

| Statement | Label | Where |
| --- | --- | --- |
| A linear functional on a subspace that is dominated by a sublinear functional extends to the whole space and remains dominated (Hahn–Banach theorem) | [ultrafilter lemma] | Theorem 9.3 |
| The ultrafilter lemma implies the Hahn–Banach theorem | [ZF] | Theorem 7.14 |
| A bounded linear functional on a subspace of a real normed space has a norm-preserving extension | [ultrafilter lemma] | Corollary 9.1 |
| In a real normed space, for every vector $x$ there is a bounded linear functional of norm at most $1$ whose value at $x$ is the norm of $x$ | [ultrafilter lemma] | Corollary 33.1 |
| A bounded linear functional on a subspace of a separable real normed space extends to the whole space without increasing its norm | [ZF] | Proposition 9.2 |
| For a real normed space $E$, the frame $\mathbf{Fn}(E)$ is regular, the locale with this frame is compact, and $[\lambda y<q]=1$ if and only if the norm of $y$ is less than $q$ (point-free form of the Hahn–Banach theorem) | [ZF] | Theorem 33.6 |
| There is a Banach limit on $\ell^\infty$ | [ultrafilter lemma] | Theorem 9.4 |
| If every subset of $\{0,1\}^{\mathbb{N}}$ has the Baire property, the dual space of $\ell^\infty$ is $\ell^1$, and there is no Banach limit | [countable choice] | Corollary 22.1 |
| The axiom of choice holds if and only if both the Krein–Milman theorem and the ultrafilter lemma hold | [ZF] | Theorem 7.16 |

- Theorem 9.3: assuming ZF is consistent, the Hahn–Banach theorem does not imply the ultrafilter lemma (Pincus), and the axiom of dependent choice does not imply the Hahn–Banach theorem either (Section 9.3). Under the axiom of dependent choice, it is equivalent to the statement that every nonzero Banach space carries a nonzero bounded linear functional (Section 9.3). It implies that there is a nonmeasurable set, and it also implies the Banach–Tarski theorem (Theorem 39.2).
- Corollary 9.1, Corollary 33.1: both follow from the Hahn–Banach theorem. Assuming ZF is consistent, the Hahn–Banach theorem does not imply the ultrafilter lemma (Pincus), so the ultrafilter lemma is more than is needed (the remark after Corollary 33.1). Of the five principles, still only the ultrafilter lemma and the axiom of choice prove the two. Assuming ZF is consistent, the axiom of dependent choice does not imply them. Take a model that satisfies the axiom of dependent choice and in which every set of real numbers has the Baire property. There the nonzero Banach space $\ell^\infty/c_0$ carries only the zero functional (item 3 of Corollary 22.1, Section 22.5, Figure 22.2).
- Theorem 33.6: for the definitions of $\mathbf{Fn}(E)$ and of the generators $[\lambda y<q]$ ($y\in E$, $q$ a rational number), see Section 33.5.
- Theorem 9.4: the proof obtains it from the Hahn–Banach theorem (Section 9.4). Assuming ZF is consistent, the axiom of dependent choice cannot prove that Banach limits exist (Section 9.4).
- Corollary 22.1: it is written as a conditional statement in ZF, and the label gives the principle used by the proof (Section 22.5). Its item 3 says that $\ell^\infty/c_0$ is a nonzero Banach space whose only bounded linear functional is $0$, so the Hahn–Banach theorem fails. Assume that ZF is consistent. By Corollary 22.1 and Shelah's Baire property model, the axiom of dependent choice does not imply that $\ell^\infty$ carries a bounded linear functional that does not come from $\ell^1$ (Section 22.5).
- Theorem 7.16: assuming ZF is consistent, the Boolean prime ideal theorem does not imply the Krein–Milman theorem (Section 7.5).

### Banach spaces and Hilbert spaces

| Statement | Label | Where |
| --- | --- | --- |
| A linear operator between normed spaces is continuous if and only if it is bounded | [ZF] | Theorem 0.6.8 |
| A pointwise bounded family of bounded linear operators on a Banach space is uniformly bounded (uniform boundedness principle) | [countable choice] | Theorem 9.5 |
| A surjective bounded linear operator between Banach spaces maps open sets to open sets (open mapping theorem) | [countable choice] | Theorem 9.6 |
| A linear operator between Banach spaces whose graph is a closed set is bounded (closed graph theorem) | [countable choice] | Theorem 9.7 |
| If every subset of $\{0,1\}^{\mathbb{N}}$ has the Baire property, every linear operator from a Banach space to a normed space is bounded | [countable choice] | Theorem 22.5 |
| In a separable Hilbert space, a closed convex set has a unique nearest point; the Riesz representation theorem | [ZF] | Theorem 22.1 |
| An infinite-dimensional separable complex Hilbert space has an orthonormal basis arranged in a sequence and is unitarily equivalent to $\ell^2_{\mathbb{C}}$ | [ZF] | Theorem 40.1 |
| An everywhere defined symmetric linear map on a separable Hilbert space is bounded (Hellinger–Toeplitz theorem) | [ZF] | Theorem 40.2 |
| Commutative $C^*$-algebras correspond to a class of compact regular locales (point-free form of Gelfand duality) | [ZF] | Theorem 33.5 |

- Theorems 9.5 to 9.7: the usual proofs go through the Baire category theorem and use dependent choice; all three have proofs that use only the axiom of countable choice. In ZF, the open mapping theorem and the closed graph theorem imply each other, and they imply the uniform boundedness principle. All three theorems require the spaces to be complete (Section 9.5).
- Theorem 22.5: it is written as a conditional statement in ZF, and the label gives the principle used by the proof (Section 22.5). In a model satisfying the axiom of dependent choice in which every set of real numbers has the Baire property, its condition holds (Section 22.5).
- Theorem 22.1: without the condition of separability, the same proof works for every Hilbert space and needs only the axiom of countable choice (Section 22.2).
- Theorem 40.2: without the condition of separability, the same proof uses Theorem 9.5 and needs only the axiom of countable choice (Section 40.2).

## Combinatorics

### Trees and Ramsey's theorem

| Statement | Label | Where |
| --- | --- | --- |
| If the vertex set can be well-ordered (for example, if it is countable), a finitely branching rooted tree with infinitely many vertices has a branch | [ZF] | Theorem 13.1 |
| A finitely branching rooted tree with infinitely many vertices has a branch (Kőnig's lemma) | [countable choice] | Theorem 13.2 |
| Kőnig's lemma is equivalent to the axiom of countable choice for finite sets | [ZF] | Proposition 13.1 |
| A finite coloring of the two-element subsets, or of the $n$-element subsets, of $\mathbb{N}$ has an infinite homogeneous set (Ramsey's theorem) | [ZF] | Theorem 13.3, Theorem 13.4 |
| A finite coloring of the two-element subsets of an arbitrary infinite set has an infinite homogeneous set | [countable choice] | Theorem 13.5 |
| The previous row for $2$-colorings implies the axiom of countable choice for finite sets | [ZF] | Proposition 13.2 |

- Theorem 13.2: the proof uses only the axiom of countable choice for finite sets. The ultrafilter lemma also implies it, because the ultrafilter lemma implies the ordering principle (Section 13.2). Assuming ZF is consistent, ZF cannot prove it (Section 13.2).
- Theorem 13.5: the axiom of countable choice implies it, it implies Kőnig's lemma, and Kőnig's lemma implies that every countable family of two-element sets has a choice function. Assuming ZF is consistent, Theorem 13.5 cannot be proved in ZF, and none of these steps can be reversed (Section 13.3).

### Colorings, matchings, and spanning trees

| Statement | Label | Where |
| --- | --- | --- |
| If every finite subgraph of a graph with a countable vertex set can be $k$-colored, the whole graph can be $k$-colored | [ZF] | Theorem 13.6 |
| A graph whose finite subgraphs can all be $k$-colored can be $k$-colored (de Bruijn–Erdős theorem) | [ultrafilter lemma] | Theorem 13.7 |
| For $k\ge3$, the previous row for every graph implies the ultrafilter lemma (Läuchli's theorem) | [ZF] | Theorem 13.8 |
| Finitely many finite sets satisfying Hall's condition have an injective choice function | [ZF] | Theorem 13.9 |
| Arbitrarily many finite sets satisfying Hall's condition have an injective choice function (Hall's marriage theorem) | [ultrafilter lemma] | Theorem 13.10 |
| A connected graph has a spanning tree | [axiom of choice · equivalent] | Theorem 13.11 |
| The irrational rotation graph can be $2$-colored | [ultrafilter lemma] | Proposition 25.4 |
| A $2$-coloring of the irrational rotation graph does not have the Baire property; the graph has a Borel $3$-coloring | [ZF] | Theorem 25.9 |

- Theorem 13.7, Theorem 13.8: for $k\ge3$, the de Bruijn–Erdős theorem is equivalent in ZF to the ultrafilter lemma. For $k=2$ it is equivalent to "every family of two-element sets has a choice function"; assuming ZF is consistent, it is then strictly weaker than the ultrafilter lemma (Section 13.4).
- Theorem 13.10: it implies the axiom of choice for finite sets, so, assuming ZF is consistent, ZF cannot prove it. When the index set and the elements are countable, the proof is carried out in ZF (Section 13.5).
- Theorem 13.11: when the vertex set can be well-ordered, ZF alone proves that there is a spanning tree (Section 13.6).
- Proposition 25.4: the axiom of choice for two-element sets also proves it. Of the five principles, the ones that prove it are the ultrafilter lemma and the axiom of choice. Assuming ZF is consistent, the axiom of dependent choice is not enough (Section 25.5).
- Theorem 25.9: item 1 says that in any $2$-coloring, the set of points given the first color does not have the Baire property. The step from this to the fact that the graph has no Borel $2$-coloring uses countable choice (Section 25.5).

### Games, puzzles, and voting

| Statement | Label | Where |
| --- | --- | --- |
| If $\{0,1\}^{\mathbb{N}}$ can be well-ordered, there is an infinite game in which neither player has a winning strategy | [ZF] | Theorem 14.1 |
| If the set of classes of binary sequences that differ in only finitely many terms has a transversal, the hat puzzle has a guessing scheme with only finitely many wrong guesses | [ZF] | Theorem 14.2 |
| With finitely many voters and at least three options, a social welfare function satisfying the Pareto condition and independence of irrelevant alternatives has a dictator (Arrow's impossibility theorem) | [ZF] | Theorem 42.3 |
| With infinitely many voters, there is a social welfare function that satisfies these two conditions and has no dictator | [ultrafilter lemma] | Theorem 42.4 |

- Theorem 14.1: the moves are taken from $\{0,1\}$. Assuming ZF is consistent, ZF cannot prove its condition; its conclusion cannot be proved in ZF either, provided that ZF plus the axiom of determinacy is consistent (Section 14.2).
- Theorem 14.2: assuming ZF is consistent, ZF plus the axiom of dependent choice cannot prove that the hat puzzle has a solution, nor that such a transversal exists (Section 14.3). Corollary 41.2 shows that this guessing scheme gives nonmeasurable events.
- Theorem 42.3, Theorem 42.4: the set of options is a finite set with at least three elements. When the set of voters is $\mathbb{N}$, the conclusion of Theorem 42.4 is equivalent in ZF to "there is a nonprincipal ultrafilter on $\mathbb{N}$" (Proposition 42.1). Assuming ZF is consistent, the axiom of dependent choice cannot prove it (Section 42.3).

## Logic

### Completeness and compactness

| Statement | Label | Where |
| --- | --- | --- |
| In a countable language, a consistent theory has a model (completeness theorem) | [ZF] | Theorem 0.1.2 |
| In any language, a consistent theory has a model | [ultrafilter lemma] | Theorem 0.1.3 |
| In a countable language, a theory each of whose finite subsets has a model has a model (compactness theorem) | [ZF] | Theorem 0.1.4 |
| The compactness theorem in any language | [ultrafilter lemma] | Theorem 0.1.5 |
| The ultrafilter lemma implies the completeness theorem and the compactness theorem for any language | [ZF] | Theorem 7.11 |
| The compactness theorem for any language implies the ultrafilter lemma | [ZF] | Theorem 7.12 |
| In a countable language, a consistent theory has a model whose domain is countable | [ZF] | Theorem 15.4 |
| An infinite structure has an elementary extension into whose domain any given set can be injected (upward Löwenheim–Skolem theorem) | [ultrafilter lemma] | Theorem 12.6 |

- Theorem 0.1.3, Theorem 0.1.5: in ZF both are equivalent to the ultrafilter lemma (Theorem 7.11, Theorem 7.12).
- Theorem 15.4: asking only for some model with a countable domain needs no choice. The downward Löwenheim–Skolem theorem asks for more: it finds a countable elementary substructure in a given infinite structure. That theorem is equivalent in ZF to the axiom of dependent choice (the remark after Theorem 15.4).
- Theorem 12.6: it implies that there is a nonprincipal ultrafilter on $\mathbb{N}$ (Proposition 12.4). So if ZFC is consistent, ZF plus the axiom of dependent choice cannot prove it (Section 12.6).

### Ultraproducts and Skolemization

| Statement | Label | Where |
| --- | --- | --- |
| There is a nonprincipal ultrafilter on an infinite set | [ultrafilter lemma] | Theorem 12.2 |
| For a family of structures whose product is nonempty, the ultraproduct satisfies Łoś's theorem | [axiom of choice] | Theorem 12.3 |
| Łoś's theorem when the index set is $\mathbb{N}$ | [countable choice] | Theorem 12.4 |
| The diagonal map from a structure to its ultrapower is an elementary embedding | [axiom of choice] | Corollary 12.1 |
| In a countable language, an ultraproduct indexed by $\mathbb{N}$ and formed with a nonprincipal ultrafilter is $\aleph_1$-saturated | [countable choice] | Theorem 12.7 |
| In a countable language, a set of prenex sentences has a model if and only if its Skolemization has a model | [ZF] | Theorem 43.2 |
| Each model of a prenex sentence can be expanded to a model of its Skolemization | [axiom of choice · equivalent] | Theorem 43.3 |

- Theorem 12.2: if ZFC is consistent, ZF plus the axiom of dependent choice cannot prove that there is a nonprincipal ultrafilter on $\mathbb{N}$ (Section 12.1).
- Theorem 12.3, Corollary 12.1: the two are equivalent in ZF (Usuba). If ZF is consistent, the ultrafilter lemma cannot prove Łoś's theorem. If ZFC is consistent, the axiom of dependent choice cannot prove it either, and Łoś's theorem does not imply the axiom of choice (Section 12.3). So Łoś's theorem, labeled [axiom of choice], is weaker than the axiom of choice.
- Theorem 12.4: if ZFC is consistent, neither ZF nor the ultrafilter lemma can prove it. When there is a nonprincipal ultrafilter on $\mathbb{N}$, it conversely implies the axiom of countable choice (Section 12.3).
- Theorem 12.7: it also requires the product of that sequence of structures to be nonempty. The bibliographic notes of Chapter 12 explain that, by the proof of Usuba's Theorem 4.1, it can fail without the axiom of countable choice. The situation there is that $\mathbb{N}$ carries a nonprincipal ultrafilter while the axiom of countable choice fails, and it presupposes that ZFC is consistent (Section 12.3).

### Theorems that the axiom of choice does not add

| Statement | Label | Where |
| --- | --- | --- |
| Arithmetical sentences: whatever ZFC plus $\mathrm{GCH}$ can prove, ZF can prove | [ZF] | Theorem 27.3 |
| ZF proves that $\Sigma^1_2$ sentences and $\Pi^1_2$ sentences have the same truth value in $\mathbf{V}$ and in $\mathbf{L}$ (Shoenfield absoluteness theorem) | [ZF] | Theorem 27.4 |
| $\Sigma^1_2$ sentences and $\Pi^1_2$ sentences: whatever ZF plus $\mathbf{V}=\mathbf{L}$ can prove, ZF can prove | [ZF] | Theorem 27.5 |
| If ZFC proves or refutes the Riemann hypothesis, ZF also proves or refutes it | [ZF] | Corollary 29.1 |
| For arithmetical sentences and sentences of these two kinds, ZF, ZF plus the axiom of dependent choice, and ZFC prove exactly the same ones | [ZF] | Theorem 39.4 |
| ZF plus the axiom of countable choice plus "every set of real numbers is Lebesgue measurable" proves $\mathrm{Con}(\mathrm{ZFC})$ | [ZF] | Theorem 39.5 |
| If $\Phi$ consists of arithmetical sentences, $\Sigma^1_2$ sentences, and $\Pi^1_2$ sentences, and $\sigma$ is also such a sentence, then $\mathrm{ZFC}+\Phi\vdash\sigma$ implies $\mathrm{ZF}+\Phi\vdash\sigma$; $\mathrm{ZFC}+\Phi$ is consistent relative to $\mathrm{ZF}+\Phi$ (Definition 15.2) | [ZF] | Theorem 46.1 |

- The rows of this section say what some theory proves, and [ZF] means that such a metatheorem is provable in ZF (Section 0.1). The second sentence of Theorem 46.1 says that if $\mathrm{ZF}+\Phi$ is consistent, then $\mathrm{ZFC}+\Phi$ is also consistent. Since $\Phi$ need not be given by a formula, this theorem is not a sentence of the language of set theory. Its [ZF] says that its argument does not use the axiom of choice (Chapter 46). The proof in ZF that Theorem 27.3 gives goes through the constructible universe; it does not delete the steps that use choice from the original proof (Chapter 27).

### Second-order arithmetic

| Statement | Label | Where |
| --- | --- | --- |
| In $\mathrm{RCA}_0$, Kőnig's lemma is equivalent to arithmetical comprehension | [ZF] | Theorem 28.3 |
| In $\mathrm{RCA}_0$, the strength of the countable forms of prime ideals, maximal ideals, bases, and the Hahn–Banach theorem | [ZF] | Theorem 28.4 |
| ZF proves that the choice scheme for $\Sigma^1_2$ formulas holds in the standard structure of second-order arithmetic | [ZF] | Corollary 28.1 |
| The choice scheme for arbitrary formulas holds in the standard structure of second-order arithmetic | [countable choice] | Proposition 28.2 |

- Theorem 28.3, Theorem 28.4, Corollary 28.1: they say what some system proves, and [ZF] refers to such metatheorems (Section 28.2).
- Theorem 28.4: in $\mathrm{RCA}_0$, "countable commutative rings have prime ideals" and the Hahn–Banach theorem for separable Banach spaces are both equivalent to weak Kőnig's lemma. "Countable commutative rings have maximal ideals" and "countable vector spaces over countable fields have bases" are both equivalent to arithmetical comprehension.
- Proposition 28.2: the proof uses only $\mathrm{AC}_\omega(\mathbb{R})$; for formulas more complex than $\Sigma^1_2$, Chapter 28 does not assert that countable choice is necessary (Section 28.5).

### Other foundational systems

| Statement | Label | Where |
| --- | --- | --- |
| IZF and other intuitionistic set theories, together with the axiom of choice, prove every instance of the law of excluded middle (Diaconescu's theorem) | [ZF] | Theorem 30.1 |
| In Martin-Löf type theory, the type-theoretic axiom of choice has a proof | [ZF] | Theorem 31.1 |
| In Martin-Löf type theory, the extensional axiom of choice implies the law of excluded middle | [ZF] | Corollary 31.1 |
| Every nonempty set carries an extensional choice function, that is, every structure can be made into an epsilon structure | [axiom of choice · equivalent] | Theorem 45.5 |
| A sentence without epsilon terms that is provable in the epsilon calculus is provable in first-order logic (second epsilon theorem) | [ZF] | Theorem 45.7 |
| NF proves that the universal set has no well-order and that the axiom of choice in the form of transversals fails (Specker's theorem) | [ZF] | Theorem 34.4 |

- Theorem 30.1: it is a metatheorem, and writing out the formal proof it speaks of needs no choice principle (Chapter 30).
- Theorem 45.5: when the domain can be well-ordered, an extensional choice function exists in ZF (Proposition 45.1).

## Set theory

### Equivalent forms of the axiom of choice

| Statement | Label | Where |
| --- | --- | --- |
| The product of a family of nonempty sets is nonempty | [axiom of choice · equivalent] | Theorem 1.3 |
| A set of pairwise disjoint nonempty sets has a transversal | [axiom of choice · equivalent] | Theorem 1.4 |
| Every set can be well-ordered (well-ordering theorem) | [axiom of choice · equivalent] | Theorem 3.1, Theorem 6.1 |
| A partially ordered set in which every chain has an upper bound has a maximal element (Zorn's lemma) | [axiom of choice · equivalent] | Theorem 6.2 |
| Every partially ordered set has a maximal chain (Hausdorff maximal principle) | [axiom of choice · equivalent] | Theorem 6.6 |
| A nonempty family of sets of finite character has a maximal member (Tukey's lemma) | [axiom of choice · equivalent] | Theorem 6.7 |
| Every surjection has a right inverse | [axiom of choice · equivalent] | Theorem 6.3 |
| Of any two sets, one can always be injected into the other | [axiom of choice · equivalent] | Theorem 6.4 |
| Any two sets are always comparable when sizes are compared by surjections | [axiom of choice · equivalent] | Theorem 20.7 |
| Every infinite set is equinumerous with its product with itself | [axiom of choice · equivalent] | Theorem 6.5 |
| Every set can be well-ordered if and only if the cardinal of every set is an ordinal, and also if and only if every infinite set is equinumerous with some $\omega_\alpha$ | [ZF] | Theorem 5.17 |
| A set can be well-ordered if and only if the set of its nonempty subsets has a choice function | [ZF] | Corollary 3.1 |
| The generalized continuum hypothesis implies the axiom of choice | [ZF] | Theorem 21.5 |

- The rows labeled [axiom of choice · equivalent]: their chapters derive the axiom of choice from them in ZF. The formulation of Theorem 6.3 in the category of sets is Theorem 32.1.

### Countability and cardinals

| Statement | Label | Where |
| --- | --- | --- |
| There is no surjection from $X$ onto $\mathcal{P}(X)$ (Cantor's theorem) | [ZF] | Theorem 0.5.7 |
| If each of two sets can be injected into the other, the two are equinumerous (Cantor–Bernstein theorem) | [ZF] | Theorem 0.5.8 |
| The ordinals that can be injected into $X$ form an ordinal, which itself cannot be injected into $X$ (Hartogs's theorem) | [ZF] | Theorem 5.12 |
| Given a family of injections, the union of countably many countable sets is countable | [ZF] | Theorem 0.5.6 |
| The union of countably many countable sets is countable | [countable choice] | Theorem 2.1, Theorem 7.2 |
| An infinite set has a countably infinite subset | [countable choice] | Theorem 7.1 |
| An infinite set is Dedekind-infinite | [countable choice] | Theorem 2.8, Theorem 20.3 |
| A set is finite if and only if it is Dedekind-finite | [countable choice] | Corollary 2.2 |
| The power set of the power set of an infinite set is Dedekind-infinite | [ZF] | Theorem 20.4 |
| In a strictly partially ordered set without infinite descending sequences, every nonempty subset has a minimal element | [dependent choice] | Theorem 7.5 |
| $\omega_1$ is a regular cardinal | [countable choice] | Theorem 19.2 |
| There is a function from $\mathcal{P}(\mathbb{N}\times\mathbb{N})$ onto $\omega_1$, that is, $\aleph_1\le^*2^{\aleph_0}$ | [ZF] | Theorem 20.6 |
| Every partition of a set has at most as many blocks as the set has elements (partition principle) | [axiom of choice] | Theorem 2.10(1), Theorem 20.8 |
| Cantor's formulation is equivalent to $\mathrm{CH}$ | [ZF] | Theorem 21.1 |
| $\mathbb{R}$ is equinumerous with $\omega_1$ if and only if $\mathrm{CH}$ holds and $\mathbb{R}$ can be well-ordered | [ZF] | Theorem 21.2(4) |

- Theorem 2.1, Theorem 7.2: assuming ZF is consistent, ZF cannot prove it, because in the Feferman–Lévy model $\mathbb{R}$ is a union of countably many countable sets (Section 19.4). Assuming ZF is consistent, it also does not imply the axiom of countable choice (Section 7.7).
- Theorem 7.1, Theorem 2.8, Theorem 20.3: by Theorem 2.7 the two formulations imply each other in ZF. Assuming ZF is consistent, ZF cannot prove it (Theorem 18.8), and it does not imply the axiom of countable choice (Section 7.7).
- Theorem 7.5: its conclusion conversely implies the axiom of dependent choice. Assuming ZF is consistent, the axiom of countable choice does not imply the axiom of dependent choice, so the label is not [countable choice] (Section 7.2). When the set is countable, ZF is enough (Lemma 43.1).
- Theorem 19.2: both "the union of countably many countable sets is countable" and $\mathrm{AC}_\omega(\mathbb{R})$ imply it. Whether the ultrafilter lemma implies it is not recorded in the data of Howard and Rubin (Section 19.1). Assuming ZF is consistent, ZF cannot prove it, because in the Feferman–Lévy model $\omega_1$ is a singular cardinal (Section 19.4, Proposition 19.1).
- Theorem 2.10, Theorem 20.8: item 2 of Theorem 2.10 says that the image of a surjection is not larger than its domain. In ZF it and item 1 imply each other. The partition principle implies the axiom of dependent choice; whether it implies the axiom of choice still has no accepted answer (Section 2.4, Section 20.4, the appendix "Open Problems"). Assuming ZF is consistent, ZF cannot prove it, and it fails in the Feferman–Lévy model (Section 20.4).
- Theorem 21.1: Cantor's formulation says that every subset of $\mathbb{R}$ is either countable or equinumerous with $\mathbb{R}$.

### The constructible universe and independence

| Statement | Label | Where |
| --- | --- | --- |
| ZF proves that the axiom of choice holds in $\mathbf{L}$; $\mathbf{V}=\mathbf{L}$ implies the axiom of choice | [ZF] | Theorem 16.5 |
| ZF proves that $\mathrm{GCH}$ holds in $\mathbf{L}$; $\mathbf{V}=\mathbf{L}$ implies $\mathrm{GCH}$ | [ZF] | Theorem 16.6 |
| If ZF is consistent, so is ZF plus $\mathbf{V}=\mathbf{L}$, the axiom of choice, and $\mathrm{GCH}$ (Gödel) | [ZF] | Theorem 16.7 |
| If ZF is consistent, so is ZF plus "there is an infinite set of real numbers without a countably infinite subset" | [ZF] | Theorem 18.8 |
| If ZF is consistent, so is ZFC plus the negation of $\mathrm{CH}$ | [ZF] | Corollary 18.3 |
| If ZFC plus "there is an inaccessible cardinal" is consistent, so is ZF plus the axiom of dependent choice plus "every set of real numbers has the regularity properties" (Solovay) | [ZF] | Theorem 19.5(1) |
| If ZF plus the axiom of countable choice plus "every set of real numbers is measurable" is consistent, so is ZFC plus "there is an inaccessible cardinal" (Shelah) | [ZF] | Theorem 19.5(2) |
| If ZF is consistent, so is ZF plus the axiom of dependent choice plus "every set of real numbers has the Baire property" (Shelah) | [ZF] | Theorem 19.5(3) |
| If $\mathbf{V}=\mathbf{L}$, then $\mathbb{N}^{\mathbb{N}}$ has a well-order definable at the second level of the analytical hierarchy | [ZF] | Theorem 16.8, Theorem 25.6 |
| If $\mathbf{V}=\mathbf{L}$, there are $\boldsymbol{\Delta}^1_2$ sets that are nonmeasurable or lack the Baire property, and there is a $\boldsymbol{\Pi}^1_1$ set without the perfect set property | [ZF] | Corollary 25.1 |
| $\mathrm{HOD}$ satisfies the axiom of choice | [ZF] | Theorem 23.13 |

- Theorem 16.7, Theorem 18.8, Corollary 18.3, and Theorem 19.5 are metatheorems about relative consistency. Their arguments do not use the axiom of choice (Definition 15.2; the last sentence of Theorem 16.7 is a sentence in ZF). The unprovability results obtained from them all presuppose the consistency written in the table.
- Theorem 18.8: hence, if ZF is consistent, ZF cannot prove the axiom of choice, $\mathrm{AC}_\omega(\mathbb{R})$, "$\mathbb{R}$ can be well-ordered", or "every infinite set has a countably infinite subset".
- Theorem 19.5: the regularity properties in item 1 are the three properties of being Lebesgue measurable, having the Baire property, and having the perfect set property. If the axiom of countable choice in item 2 is replaced by the axiom of dependent choice, the conclusion still holds.
- Theorem 16.8, Theorem 25.6: each element of this well-order has only countably many elements before it. Theorem 16.8 says that a parameter-free formula from the second level of the analytical hierarchy defines it, and that the same holds for its complement. Theorem 25.6 says that it is a $\boldsymbol{\Delta}^1_2$ set.
- Corollary 25.1: the nonmeasurable $\boldsymbol{\Delta}^1_2$ sets and those without the Baire property are subsets of $\mathbb{R}$. An uncountable $\boldsymbol{\Pi}^1_1$ set containing no nonempty perfect set exists in $\mathbb{R}$ and also in $\mathbb{N}^{\mathbb{N}}$.

### Descriptive set theory

| Statement | Label | Where |
| --- | --- | --- |
| Every level of the Borel hierarchy has new sets | [countable choice] | Theorem 25.1 |
| There is an analytic set whose complement is not an analytic set, and it is not a Borel set (Suslin) | [countable choice] | Theorem 25.2 |
| A subset of a Polish space is a Borel set if and only if both it and its complement are analytic sets (Suslin's theorem) | [countable choice] | Theorem 25.3 |
| Analytic sets are Lebesgue measurable, have the Baire property, and have the perfect set property | [dependent choice] | Theorem 25.4 |
| Projective determinacy implies that projective sets are Lebesgue measurable, have the Baire property, and have the perfect set property | [dependent choice] | Theorem 25.7 |
| There is a closed set that has no Borel uniformization | [dependent choice] | Theorem 26.1 |
| A Borel set all of whose sections are countable has a projection that is a Borel set, and has a Borel uniformization (Luzin–Novikov theorem) | [dependent choice] | Theorem 26.2 |
| A coanalytic set has a coanalytic uniformization, and a $\boldsymbol{\Sigma}^1_2$ set has a $\boldsymbol{\Sigma}^1_2$ uniformization (Novikov–Kondô theorem) | [dependent choice] | Theorem 26.4 |
| If $\mathbf{V}=\mathbf{L}$, then for $n\ge2$ every $\boldsymbol{\Sigma}^1_n$ set has a $\boldsymbol{\Sigma}^1_n$ uniformization | [ZF] | Theorem 26.5 |

- Theorems 25.1 to 25.7: Chapter 25 is based on ZF plus the axiom of dependent choice. The cited proofs of the results labeled [dependent choice] are carried out there, which does not mean that dependent choice is necessary (Chapter 25). Assuming ZF is consistent, without countable choice the Borel hierarchy can reach its top at some finite level (Section 25.1). The measurability part of Theorem 25.4 can be proved without any choice (Section 25.2).
- Theorems 26.1 to 26.5: the theorems of Chapter 26 are all proved in ZF plus the axiom of dependent choice. Among them, Theorem 26.5 uses only ZF, and its condition $\mathbf{V}=\mathbf{L}$ itself implies the axiom of choice (Chapter 26).

### Infinite games and determinacy

| Statement | Label | Where |
| --- | --- | --- |
| When the moves are taken from a well-ordered set, open games and closed games are determined; in particular, the open subsets and closed subsets of $\mathbb{N}^{\mathbb{N}}$ are determined | [ZF] | Theorem 24.1 |
| If $\mathbb{N}^{\mathbb{N}}$ can be well-ordered, there is a game that is not determined | [ZF] | Theorem 24.2 |
| The axiom of determinacy implies that $\mathbb{R}$ cannot be well-ordered and that the axiom of choice fails | [ZF] | Corollary 24.3 |
| The axiom of determinacy implies $\mathrm{AC}_\omega(\mathbb{R})$ | [ZF] | Theorem 24.4 |
| The axiom of determinacy implies that every set of real numbers is Lebesgue measurable, has the Baire property, and has the perfect set property | [ZF] | Theorem 24.6 |
| Every Borel subset of $\mathbb{N}^{\mathbb{N}}$ is determined (Martin) | [axiom of choice] | Theorem 24.8 |
| If there are $n$ Woodin cardinals and a measurable cardinal above them, every $\boldsymbol{\Pi}^1_{n+1}$ set is determined | [axiom of choice] | Theorem 25.8 |
| If there are $\omega$ Woodin cardinals and a measurable cardinal above all of them, the axiom of determinacy holds in $\mathbf{L}(\mathbb{R})$ | [axiom of choice] | Theorem 24.9 |

- Theorem 24.8: the label is taken from Martin's proof and does not mean that the axiom of choice is necessary. According to Martin, Hurkens's doctoral dissertation of 1993 avoided the axiom of choice by means of multivalued strategies. With the definition of Borel sets in Section 0.6, assuming ZF is consistent, ZF cannot prove this theorem (Section 24.6).
- Theorem 24.9, Theorem 25.8: the large cardinal hypotheses are stated in ZFC, and measures and elementary embeddings are both used under the axiom of choice (Section 24.6, Section 25.4).

### Large cardinals

| Statement | Label | Where |
| --- | --- | --- |
| There is no probability measure on all subsets of $\omega_1$ that gives singletons measure $0$ (Ulam) | [axiom of choice] | Theorem 23.1 |
| If some set carries such a measure, there is an uncountable regular cardinal not exceeding its size that also satisfies the condition in the note (Ulam's theorem) | [axiom of choice] | Theorem 23.2 |
| A measurable cardinal is a regular cardinal and cannot be injected into the power set of a smaller ordinal | [ZF] | Theorem 23.4 |
| A measurable cardinal is an inaccessible cardinal | [axiom of choice] | Corollary 23.1 |
| The level $V_\kappa$ below an inaccessible cardinal $\kappa$ satisfies ZFC | [axiom of choice] | Theorem 23.6 |
| If there is a measurable cardinal, then $\mathbf{V}\neq\mathbf{L}$ (Scott's theorem) | [ZF] | Theorem 23.9 |
| In ZFC(j) there is no nontrivial elementary embedding from $\mathbf{V}$ to $\mathbf{V}$ (Kunen inconsistency theorem) | [axiom of choice] | Theorem 23.10 |
| There is no nontrivial elementary embedding from $\mathbf{V}$ to $\mathbf{V}$ that is defined by a formula with parameters (Suzuki's theorem) | [ZF] | Theorem 23.11 |

- Theorems 23.1 to 23.10: the [axiom of choice] of Chapter 23 records the principle used by the proofs given there. In a few places the chapter points out that the axiom of dependent choice is not enough; elsewhere it does not assert that weaker principles are not enough (Chapter 23). Assuming ZF plus the axiom of determinacy is consistent, ZF plus the axiom of dependent choice cannot prove Theorem 23.1 (Section 23.1), and ZF cannot prove Corollary 23.1 (Section 23.2).
- Theorem 23.2: the condition is that for every cardinal smaller than $\kappa$, the next cardinal is still smaller than $\kappa$.
- Theorem 23.9: the axiom of choice used in the proof is obtained from $\mathbf{V}=\mathbf{L}$, so the theorem holds in ZF (Section 23.4).
- Theorem 23.10: item 2 says that in ZFC there is no nontrivial elementary embedding from $V_{\lambda+2}$ to itself. Whether item 1 holds in ZF(j) is still unsolved; the definable case is ruled out by Theorem 23.11. As long as ZFC plus I0 is consistent, item 2 cannot be proved in ZF (Section 23.5).
