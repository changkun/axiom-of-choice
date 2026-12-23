# Appendix 1: Implication Diagrams

Some streets in a city are one-way. Being able to drive from one intersection to another does not mean that one can drive back the same way. When a map draws no road between two intersections, that does not mean the two places are really cut off from each other either. The relations between choice principles are like this too. To say that principle A implies principle B is to say that B can be proved from A in ZF, that is, in set theory without the axiom of choice. B then need not imply A. When no arrow is drawn between two principles, that does not mean that one of them does not imply the other either. The chapters of this book prove or cite many such implications. This appendix collects them in four diagrams and several tables. The diagrams show the main directions, and the tables give where each statement is found and which theorem proves each arrow.

## How to read the diagrams and tables

Each box in a diagram is a statement, and an arrow from A to B means that A implies B in ZF. When a box contains several statements, they are equivalent to one another in ZF. The number in parentheses in a box is the definition, theorem, or section where the statement is found. For a solid arrow, the book writes out in full the proof together with the lemmas it uses. The other arrows are dashed. For them the chapter in question gives only a proof idea and a source, or one step of the proof is given only as an idea. For example, the axiom of constructibility implies the generalized continuum hypothesis (Theorem 16.6). The proof is written out, but the condensation lemma it uses (Lemma 16.4) is given only as an idea, so this arrow is dashed. A solid arrow is not drawn if solid arrows already connect its two ends; a dashed arrow is not drawn if arrows already connect its two ends. By this rule, every implication listed in the tables whose two ends lie in the same diagram is either drawn or can be composed of drawn arrows. There are two exceptions. The closed graph theorem implies the open mapping theorem, and drawing this arrow would give two boxes of Figure A1.2 a pair of arrows going both ways. The axiom of constructibility implies $\mathbf{V}=\mathrm{HOD}$, and Figure A1.4 does not draw this arrow. An arrow that leaves a box is drawn solid as long as the book proves it in full from some principle in the box.

The four diagrams divide the work as follows. Figure A1.1 is the overall diagram. The ten statements of Chapter 6 are all equivalent to the axiom of choice; they are put in one box together with the equivalents proved in other chapters. The weak principles of Chapter 7 are divided into boxes by equivalence. Of these, the existence and uniqueness of algebraic closures (Theorem 7.15) is drawn in Figure A1.3 and the Krein–Milman theorem in Figure A1.4. So the four diagrams together contain all the named principles of Chapters 6 and 7. Figure A1.2 shows the consequences on the side of the axiom of countable choice, and Figure A1.3 those on the side of the ultrafilter lemma. Figure A1.4 shows the statements stronger than the axiom of choice and the other consequences of the axiom of choice. The same box in several diagrams is the same statement, and these boxes join the diagrams to one another.

A single-headed arrow means different things in different diagrams. No single-headed arrow in Figure A1.1 can be reversed. Assuming ZF is consistent, there is a model of ZF in which the statement at the head of the arrow holds and the statement at its tail does not. A single-headed arrow in Figures A1.2 to A1.4 asserts one direction only and says nothing about the converse. The main non-implications concerning these statements that the chapters prove or cite are listed in the table of the last section, "Implications that cannot be reversed". When no arrow joins two statements, that does not mean that one of them does not imply the other.

Each diagram is followed by a table. The first column is the statement, and the second is the definition, theorem, or section where it is found. The third column gives the statements that imply it, with the theorem that proves the implication in parentheses. Where an entry is marked "idea", the book does not write out the proof of that implication in full, and the diagram draws the arrow dashed. Each arrow appears once, in the row of the statement it points to. The statements equivalent to the axiom of choice have a table of their own, whose format is explained in that section. The completeness theorem and the compactness theorem in the tables are the completeness theorem (Theorem 0.1.3) and the compactness theorem (Theorem 0.1.5) for arbitrary languages.

## The overall diagram

![Figure A1.1 The implications between the choice principles of Chapters 6 and 7. An arrow points from the statement that implies to the statement that is implied. The statements in one box are equivalent to one another in ZF, and the box in the second row includes all the equivalents of the axiom of choice. For a solid arrow there is a full proof in the book; for a dashed arrow there is no full proof in the book. Assuming ZF is consistent, no arrow in the diagram can be reversed.](../figures/en/svg/app01-main.svg)

At the center of Figure A1.1 are the axiom of choice and its equivalents, which the next section lists one by one. From there three branches go down. The left branch is "the set of reals is well-orderable", which asks only that one set have a well-order. The middle branch is the axiom of dependent choice, which is equivalent to the Baire category theorem (Theorem 7.6, Theorem 7.7). Further down, it implies the axiom of countable choice. The axiom of countable choice in turn implies $\mathrm{AC}_\omega(\mathbb{R})$, "every infinite set has a countably infinite subset", and "the union of countably many countable sets is countable". The right branch is the ultrafilter lemma. Equivalent to it are the Boolean prime ideal theorem, the completeness theorem, the compactness theorem, and the theorem on products of compact Hausdorff spaces. So are the de Bruijn–Erdős theorem, the Stone representation theorem, and "every compact locale whose frame is regular is spatial". The ultrafilter lemma implies the Hahn–Banach theorem and the ordering principle. The ordering principle implies the axiom of choice for finite sets. This in turn implies the axiom of choice for two-element sets and the one for four-element sets, which are equivalent in ZF (Theorem 7.19, Proposition 7.1). For the Hahn–Banach theorem, the derivation from the ultrafilter lemma has only a proof idea (Theorem 7.14), while the derivation from Zorn's lemma has a full proof (Theorem 9.3). So the diagram also has a solid arrow from the box of the axiom of choice to the Hahn–Banach theorem. At the top, the generalized continuum hypothesis implies the axiom of choice (Theorem 21.5) and is stronger than it.

There are no arrows between the three branches, and the chapters also explain that the principles at the tops of the three branches pairwise do not imply one another. Assuming ZF is consistent, the ultrafilter lemma does not imply the axiom of countable choice, and the axiom of dependent choice does not imply the ultrafilter lemma (Section 19.7). Under the same assumption, "the set of reals is well-orderable" neither implies the axiom of dependent choice nor is implied by it. The same holds for it and the ultrafilter lemma (Section 7.6). So these principles cannot be arranged in a single line, and their strength can only be drawn as a diagram with branches. The left branch and the middle branch meet at $\mathrm{AC}_\omega(\mathbb{R})$: when the set of reals is well-orderable, every family of nonempty subsets of $\mathbb{R}$ has a choice function (Proposition 7.1).

The table below gives where the statements of Figure A1.1 are found and which statements imply them. It leaves out the axiom of choice with its class and the generalized continuum hypothesis. The generalized continuum hypothesis is listed in the table of Figure A1.4.

| Statement | Where | Implied by |
| --- | --- | --- |
| Axiom of dependent choice | Definition 7.2 | Axiom of choice (Theorem 7.3); Baire category theorem (Theorem 7.7) |
| Baire category theorem | Section 0.6, Theorem 7.6 | Axiom of dependent choice (Theorem 7.6) |
| Axiom of countable choice | Definition 7.1 | Axiom of dependent choice (Theorem 7.4) |
| The set of reals is well-orderable | Proposition 7.1 | Axiom of choice (Proposition 7.1) |
| $\mathrm{AC}_\omega(\mathbb{R})$ | Definition 7.1 | Axiom of countable choice, "the set of reals is well-orderable" (Proposition 7.1); axiom of determinacy (Theorem 24.4) |
| Every infinite set has a countably infinite subset | Theorem 7.1 | Axiom of countable choice (Theorem 7.1) |
| The union of countably many countable sets is countable | Theorem 7.2 | Axiom of countable choice (Theorem 7.2) |
| Ultrafilter lemma | Definition 7.4 | Axiom of choice (Theorem 7.8); Boolean prime ideal theorem (Theorem 7.9); compactness theorem (Theorem 7.12); products of compact Hausdorff spaces are compact (Theorem 7.13, idea); de Bruijn–Erdős theorem (Theorem 13.8, idea) |
| Boolean prime ideal theorem | Definition 7.6 | Ultrafilter lemma (Theorem 7.10, idea); Stone representation theorem (Theorem 33.4) |
| Completeness theorem | Theorem 0.1.3 | Ultrafilter lemma (Theorem 7.11, idea) |
| Compactness theorem | Theorem 0.1.5 | Ultrafilter lemma (Theorem 7.11, idea); completeness theorem (Theorem 0.1.5, idea) |
| Products of compact Hausdorff spaces are compact | Theorem 7.13, Theorem 9.1 | Ultrafilter lemma (Theorem 9.1; Theorem 7.13, idea) |
| De Bruijn–Erdős theorem | Theorem 13.7 | Compactness theorem (Theorem 13.7) |
| Every compact locale whose frame is regular is spatial | Theorem 33.4 | Ultrafilter lemma (Theorem 33.4) |
| Stone representation theorem | Definition 33.6 | "Every compact locale whose frame is regular is spatial" (Theorem 33.4) |
| Hahn–Banach theorem | Theorem 7.14, Theorem 9.3 | Ultrafilter lemma (Theorem 7.14, idea); Zorn's lemma (Theorem 9.3) |
| Ordering principle | Definition 7.8 | Compactness theorem (Theorem 7.17) |
| Axiom of choice for finite sets | Definition 7.9 | Ordering principle (Theorem 7.18) |
| Axiom of choice for two-element sets | Definition 7.9 | Axiom of choice for finite sets, axiom of choice for four-element sets (Proposition 7.1); Nielsen–Schreier theorem (Proposition 8.10) |
| Axiom of choice for four-element sets | Definition 7.9 | Axiom of choice for finite sets (Proposition 7.1); axiom of choice for two-element sets (Theorem 7.19) |

Two arrows in the table start outside Figure A1.1: for the axiom of determinacy see Figure A1.2, and for the Nielsen–Schreier theorem see Figure A1.4.

## Statements equivalent to the axiom of choice

The table below lists the twenty-one statements that the chapters prove equivalent to the axiom of choice in ZF. For each statement, the second column gives the statements that imply it, and the third the statements it implies. Together the two columns link the statement to the axiom of choice. The theorem in parentheses is also where the statement is found, with one exception: Section 9.1, which gives another proof of the forward direction of Tychonoff's theorem. The axiom of choice itself is in Section 1.1. The well-ordering theorem appears again as Theorem 3.1, and "every surjection has a right inverse" in the language of category theory is Theorem 32.1.

| Statement | Implied by | Implies |
| --- | --- | --- |
| The product of nonempty sets is nonempty | Axiom of choice (Theorem 1.3) | Axiom of choice (Theorem 1.3) |
| A set of disjoint nonempty sets has a transversal | Axiom of choice (Theorem 1.4) | Axiom of choice (Theorem 1.4) |
| Well-ordering theorem | Axiom of choice (Theorem 6.1) | Axiom of choice (Theorem 6.1) |
| Every infinite set is equinumerous with some $\omega_\alpha$ | Well-ordering theorem (Theorem 5.17) | Well-ordering theorem (Theorem 5.17) |
| Zorn's lemma | Well-ordering theorem (Theorem 6.2) | Axiom of choice (Theorem 6.2) |
| Every surjection has a right inverse | Axiom of choice (Theorem 6.3) | Axiom of choice (Theorem 6.3) |
| Comparability of cardinals | Well-ordering theorem (Theorem 6.4) | Well-ordering theorem (Theorem 6.4) |
| Every infinite set $X$ satisfies $X\times X\approx X$ | Well-ordering theorem (Theorem 6.5) | Well-ordering theorem (Theorem 6.5) |
| Hausdorff maximal principle | Zorn's lemma (Theorem 6.6) | Zorn's lemma (Theorem 6.6) |
| Tukey's lemma | Zorn's lemma (Theorem 6.7) | Axiom of choice (Theorem 6.7) |
| Every vector space has a basis | Tukey's lemma (Theorem 6.8) | Axiom of choice (Theorem 6.8, idea) |
| Every nonzero commutative ring with identity has a maximal ideal | Zorn's lemma (Theorem 6.9) | Tukey's lemma (Theorem 6.9, idea) |
| Tychonoff's theorem | Axiom of choice (Section 9.1; Theorem 6.10, idea) | Axiom of choice (Theorem 6.10) |
| The Krein–Milman theorem and the ultrafilter lemma both hold | Axiom of choice (Theorem 7.16, idea) | Axiom of choice (Theorem 7.16, idea) |
| Divisible abelian groups are injective | Zorn's lemma (Theorem 8.14) | Axiom of choice (Theorem 8.14, through the axiom of multiple choice; for the second step see the proof idea of Theorem 6.8) |
| Every connected graph has a spanning tree | Zorn's lemma (Theorem 13.11) | Axiom of choice (Theorem 13.11) |
| Any two sets are comparable under $\le^*$ | Comparability of cardinals (Theorem 20.7) | Well-ordering theorem (Theorem 20.7) |
| A full, faithful, and essentially surjective functor between small categories has a quasi-inverse | Axiom of choice (Theorem 32.3) | Every surjection has a right inverse (Theorem 32.3) |
| For every group $G$, $G\text{-}\mathbf{Set}$ satisfies the internal axiom of choice | Every surjection has a right inverse (Theorem 32.5) | Every surjection has a right inverse (Theorem 32.5) |
| Every model can be expanded to a model of its Skolemization | Axiom of choice (Theorem 43.3) | Axiom of choice (Theorem 43.3) |
| Every nonempty set has an extensional choice function | Axiom of choice (Theorem 45.5) | Axiom of choice (Theorem 45.5) |

Of the twenty-one statements, eight and the axiom of choice imply each other directly. For the other thirteen, at least one direction goes through another equivalent, and the table writes down the intermediate step as the proofs of the chapters take it. For example, "every vector space has a basis" is implied by Tukey's lemma (Theorem 6.8), and Tukey's lemma by Zorn's lemma (Theorem 6.7). Zorn's lemma is implied by the well-ordering theorem (Theorem 6.2), and the well-ordering theorem by the axiom of choice (Theorem 6.1). From "divisible abelian groups are injective", Theorem 8.14 first derives the axiom of multiple choice, and then the axiom of choice is derived from the axiom of multiple choice. This book gives the second step only in the proof idea of Theorem 6.8, so this arrow is marked "idea". Figure 6.13 draws the arrows between the ten statements of Chapter 6 in a single diagram.

## The side of the axiom of countable choice

![Figure A1.2 Consequences on the side of the axiom of countable choice, drawn in the same way as Figure A1.1. The axiom of determinacy and "the set of reals is well-orderable" contradict each other, yet both imply countable choice for sets of reals. A single-headed arrow here asserts only one direction; it does not mean that the converse does not hold.](../figures/en/svg/app01-countable.svg)

Figure A1.2 starts from three boxes of Figure A1.1. They are the axiom of dependent choice with the Baire category theorem, the axiom of countable choice, and "the set of reals is well-orderable". The axiom of determinacy implies $\mathrm{AC}_\omega(\mathbb{R})$ (Theorem 24.4) but contradicts the axiom of choice: it implies that $\mathbb{R}$ cannot be well-ordered (Corollary 24.3). So the axiom of determinacy and "the set of reals is well-orderable" cannot both hold, and in the diagram they meet only at $\mathrm{AC}_\omega(\mathbb{R})$. Both $\mathrm{AC}_\omega(\mathbb{R})$ and "the union of countably many countable sets is countable" imply that $\omega_1$ is a regular cardinal (Theorem 19.2). This in turn implies that $\mathbb{R}$ is not a union of countably many countable sets (Corollary 19.1). At the lower left is a chain from combinatorics. When every infinite set has a countably infinite subset, Ramsey's theorem on arbitrary infinite sets holds (Theorem 13.5). This form of Ramsey's theorem implies the axiom of countable choice for finite sets, which is equivalent to Kőnig's lemma (Proposition 13.2, Proposition 13.1).

The three theorems on Banach spaces are usually proved through the Baire category theorem, using the axiom of dependent choice. Of these proofs, the book writes out in full the one for the uniform boundedness principle (Theorem 9.5). Chapter 9 explains that the uniform boundedness principle and the closed graph theorem can also be proved with only the axiom of countable choice (Theorem 9.5, Theorem 9.7). The open mapping theorem implies the closed graph theorem (Theorem 9.7). For the converse, "the closed graph theorem implies the open mapping theorem", Chapter 9 only cites the literature, after Theorem 9.6. Drawing it would give the two theorems a pair of arrows going both ways, so the diagram leaves it out and the table records it. The label [countable choice] of Theorem 9.6 rests on exactly this step, together with the proof of the closed graph theorem that uses only the axiom of countable choice. When the set of reals is well-orderable, $\mathbb{R}$ has a Hamel basis (Theorem 8.2), and from a Hamel basis a discontinuous additive function can be constructed (Theorem 8.5).

| Statement | Where | Implied by |
| --- | --- | --- |
| Axiom of determinacy | Section 24.1 | none |
| $\mathbb{R}$ has a Hamel basis | Definition 8.2 | The set of reals is well-orderable (Theorem 8.2) |
| There is a discontinuous additive function | Theorem 8.5 | $\mathbb{R}$ has a Hamel basis (Theorem 8.5) |
| Uniform boundedness principle | Theorem 9.5 | Baire category theorem (Theorem 9.5); axiom of countable choice (Theorem 9.5, idea) |
| Open mapping theorem | Theorem 9.6 | Baire category theorem (Theorem 9.6, idea); closed graph theorem (after Theorem 9.6, from the literature) |
| Closed graph theorem | Theorem 9.7 | Open mapping theorem (Theorem 9.7); axiom of countable choice (the second proof of Theorem 9.7) |
| Łoś's theorem with index set $\mathbb{N}$ | Theorem 12.4 | Axiom of countable choice (Theorem 12.4); Łoś's theorem (Theorem 12.3 with $I=\mathbb{N}$) |
| $\omega_1$ is a regular cardinal | Theorem 19.2 | $\mathrm{AC}_\omega(\mathbb{R})$, "the union of countably many countable sets is countable" (Theorem 19.2) |
| $\mathbb{R}$ is not a union of countably many countable sets | Corollary 19.1 | $\omega_1$ is a regular cardinal (Corollary 19.1) |
| Ramsey's theorem on arbitrary infinite sets | Theorem 13.5 | Every infinite set has a countably infinite subset (Theorem 13.5) |
| Axiom of countable choice for finite sets | Definition 13.5 | Ramsey's theorem on arbitrary infinite sets (Proposition 13.2); Kőnig's lemma (Proposition 13.1) |
| Kőnig's lemma | Theorem 13.2 | Axiom of countable choice for finite sets (Proposition 13.1) |

In the row of Łoś's theorem with index set $\mathbb{N}$, deriving it from Łoś's theorem is only taking a special case; Łoś's theorem itself is in Figure A1.4.

## The side of the ultrafilter lemma

![Figure A1.3 Consequences on the side of the ultrafilter lemma, drawn in the same way as Figure A1.1. The ultrafilter lemma implies that there is a nonprincipal ultrafilter on the set of natural numbers. A solid arrow joins the two directly, and there is also a path through the upward Löwenheim–Skolem theorem. A single-headed arrow here asserts only one direction; it does not mean that the converse does not hold.](../figures/en/svg/app01-ultrafilter.svg)

Figure A1.3 starts from the box of the ultrafilter lemma. The theorem on products of compact Hausdorff spaces gives the Stone–Čech compactification (Theorem 9.2). The compactness theorem gives Hall's marriage theorem for families of finite sets (Theorem 13.10). The ultrafilter lemma gives the existence and uniqueness of algebraic closures (Theorem 7.15; Theorem 8.17 of Chapter 8 is the same result). The two branches on the right meet in probability. The Hahn–Banach theorem gives Banach limits (Theorem 9.4), and the ultrafilter lemma gives nonprincipal ultrafilters on $\mathbb{N}$ (Theorem 12.2). From either of these one can construct a finitely additive probability measure on $\mathbb{N}$ that is 0 on finite sets (Definition 41.2). The construction from a nonprincipal ultrafilter is the proof of Theorem 41.4; the construction from a Banach limit is in the paragraph after Theorem 41.4. The upward Löwenheim–Skolem theorem also implies that there is a nonprincipal ultrafilter on $\mathbb{N}$ (Proposition 12.4). From this Chapter 12 explains that the label of Theorem 12.6 can only be the ultrafilter lemma (Section 12.6).

| Statement | Where | Implied by |
| --- | --- | --- |
| There is a nonprincipal ultrafilter on $\mathbb{N}$ | Theorem 12.2 | Ultrafilter lemma (Theorem 12.2); upward Löwenheim–Skolem theorem (Proposition 12.4) |
| Upward Löwenheim–Skolem theorem | Theorem 12.6 | Ultrafilter lemma (Theorem 12.6, idea) |
| Every topological space has a Stone–Čech compactification | Theorem 9.2 | Products of compact Hausdorff spaces are compact (Theorem 9.2) |
| Existence and uniqueness of algebraic closures | Theorem 7.15, Theorem 8.17 | Ultrafilter lemma (Theorem 7.15, idea) |
| Hall's marriage theorem for families of finite sets | Theorem 13.10 | Compactness theorem (Theorem 13.10, idea) |
| There is a Banach limit | Theorem 9.4 | Hahn–Banach theorem (Theorem 9.4) |
| There is a finitely additive probability measure on $\mathbb{N}$ that is 0 on finite sets | Definition 41.2, Theorem 41.4 | There is a nonprincipal ultrafilter on $\mathbb{N}$ (Theorem 41.4); there is a Banach limit (after Theorem 41.4) |

## Statements stronger than the axiom of choice, and other consequences of the axiom of choice

![Figure A1.4 Statements stronger than the axiom of choice, and other consequences of the axiom of choice, drawn in the same way as Figure A1.1. The arrow from the axiom of constructibility to the axiom of choice is solid; the arrow from it to the generalized continuum hypothesis is dashed. A single-headed arrow here asserts only one direction; it does not mean that the converse does not hold.](../figures/en/svg/app01-choice.svg)

The upper half of Figure A1.4 holds three statements that imply the axiom of choice. The axiom of constructibility implies the axiom of choice (Theorem 16.5) and the generalized continuum hypothesis (Theorem 16.6, which uses Lemma 16.4, given only as an idea). It also implies $\mathbf{V}=\mathrm{HOD}$ (Theorem 23.12, idea), an arrow that the diagram does not draw. The generalized continuum hypothesis implies the well-ordering theorem, and hence the axiom of choice (Theorem 21.5); $\mathbf{V}=\mathrm{HOD}$ also implies the well-ordering theorem (Corollary 23.2). The lower half holds the statements that follow from the axiom of choice and are not in Figures A1.1 to A1.3. The axiom of choice implies the Krein–Milman theorem; Chapter 7 only explains that this is a standard result of functional analysis (the proof idea of Theorem 7.16). The Boolean prime ideal theorem does not imply the Krein–Milman theorem (Section 7.5). There are three further chains. The first is Łoś's theorem and its special case with index set $\mathbb{N}$ (Theorem 12.3, Theorem 12.4). The second is the Nielsen–Schreier theorem, which implies the axiom of choice for two-element sets (Theorem 8.8, Proposition 8.10). The third starts with the partition principle, which implies the dual Cantor–Bernstein theorem. The dual Cantor–Bernstein theorem implies "no partition has more blocks than points" (Theorem 20.8, Theorem 20.9). The partition principle first appears in Chapter 2, as item 1 of Theorem 2.10.

| Statement | Where | Implied by |
| --- | --- | --- |
| Axiom of constructibility | Definition 16.3 | none |
| $\mathbf{V}=\mathrm{HOD}$ | Definition 23.8, Corollary 23.2 | Axiom of constructibility (Theorem 23.12, idea; not drawn in the diagram) |
| Generalized continuum hypothesis | Definition 16.4 | Axiom of constructibility (Theorem 16.6, idea) |
| Axiom of choice | Section 1.1 | Axiom of constructibility (Theorem 16.5) |
| Well-ordering theorem | Theorem 6.1 | Generalized continuum hypothesis (Theorem 21.5); $\mathbf{V}=\mathrm{HOD}$ (Corollary 23.2) |
| Krein–Milman theorem | Definition 7.7 | Axiom of choice (the proof idea of Theorem 7.16, from the literature) |
| Łoś's theorem | Theorem 12.3 | Axiom of choice (Theorem 12.3) |
| Nielsen–Schreier theorem | Theorem 8.8 | Axiom of choice (Theorem 8.8, idea) |
| Partition principle | Definition 20.2 | Axiom of choice (Theorem 20.8) |
| Dual Cantor–Bernstein theorem | Definition 20.2 | Partition principle (Theorem 20.9) |
| No partition has more blocks than points | Theorem 20.9 | Dual Cantor–Bernstein theorem (Theorem 20.9) |

The axiom of choice and the well-ordering theorem are also implied by each of their equivalents; see the section "Statements equivalent to the axiom of choice".

## Implications that cannot be reversed

To say that A does not imply B is to say that there is a model of ZF in which A holds and B does not hold. Constructing such a model always takes the consistency of some theory as an assumption; the second column of the table below gives the assumption that the chapter in question uses. By Theorem 16.7, the consistency of ZF implies the consistency of ZFC, and the converse is clear, so "ZF is consistent" and "ZFC is consistent" are the same assumption.

| Implication that fails | Assumption | Source |
| --- | --- | --- |
| Axiom of choice $\to$ generalized continuum hypothesis | ZF is consistent | Section 21.5, Corollary 18.3 |
| The set of reals is well-orderable $\to$ axiom of choice | ZF is consistent | Section 7.6 |
| Axiom of dependent choice $\to$ axiom of choice | ZF is consistent | Section 7.7 |
| Ultrafilter lemma $\to$ axiom of choice | ZF is consistent | Section 7.7 |
| $\mathrm{AC}_\omega(\mathbb{R})$ $\to$ the set of reals is well-orderable | ZF is consistent | Section 7.7, Figure 7.3 |
| Axiom of countable choice $\to$ axiom of dependent choice | ZF is consistent | Section 7.7 |
| $\mathrm{AC}_\omega(\mathbb{R})$ $\to$ axiom of countable choice | ZF is consistent | Section 7.7, Figure 7.3 |
| Every infinite set has a countably infinite subset $\to$ axiom of countable choice | ZF is consistent | Section 7.7 |
| The union of countably many countable sets is countable $\to$ axiom of countable choice | ZF is consistent | Section 7.7 |
| Hahn–Banach theorem $\to$ ultrafilter lemma | ZF is consistent | Section 7.7, Section 9.3 |
| Ordering principle $\to$ ultrafilter lemma | ZF is consistent | Section 7.7, Figure 7.3 |
| Axiom of choice for finite sets $\to$ ordering principle | ZF is consistent | Section 7.7, Figure 7.3 |
| Axiom of choice for two-element sets $\to$ axiom of choice for finite sets | ZF is consistent | Section 7.6 |
| Ultrafilter lemma $\to$ axiom of countable choice | ZF is consistent | Section 7.4, Section 19.7 |
| Axiom of dependent choice $\to$ ultrafilter lemma | ZF is consistent | Section 19.7 |
| Axiom of dependent choice $\to$ Hahn–Banach theorem | ZF is consistent | Section 7.5, Section 9.3 |
| The implications in the four directions between "the set of reals is well-orderable" and each of the axiom of dependent choice and the ultrafilter lemma | ZF is consistent | Section 7.6 |
| $\mathbb{R}$ has a Hamel basis $\to$ the set of reals is well-orderable | ZF is consistent | Section 8.2 |
| Axiom of determinacy $\to$ axiom of countable choice | ZF plus the axiom of determinacy is consistent | Section 24.4 |
| Kőnig's lemma $\to$ Ramsey's theorem for 2-colorings on arbitrary infinite sets; the latter $\to$ axiom of countable choice | ZF is consistent | Section 13.3 |
| Axiom of dependent choice $\to$ there is a nonprincipal ultrafilter on $\mathbb{N}$ | ZF is consistent | Section 7.4 |
| Axiom of dependent choice $\to$ there is a Banach limit | ZF is consistent | Section 9.4 |
| Axiom of dependent choice $\to$ there is a finitely additive probability measure on $\mathbb{N}$ that is 0 on finite sets | ZF is consistent | Section 41.3 |
| Axiom of choice $\to$ axiom of constructibility | ZF is consistent | Corollary 18.3 |
| Łoś's theorem $\to$ axiom of choice | ZFC is consistent | Section 12.3 |
| Ultrafilter lemma $\to$ Łoś's theorem | ZF is consistent | Section 12.3 |
| Axiom of dependent choice $\to$ Łoś's theorem | ZFC is consistent | Section 12.3 |
| Axiom of dependent choice, ultrafilter lemma, ordering principle, each $\to$ Nielsen–Schreier theorem | ZF is consistent | Section 8.3 |
| Boolean prime ideal theorem $\to$ Krein–Milman theorem | ZF is consistent | Section 7.5 |

Figure A1.1 has fourteen single-headed arrows. The first thirteen rows of the table are, in order, the converses of thirteen of them. The arrow from the axiom of choice to the Hahn–Banach theorem is not listed separately, and it cannot be reversed either. If the Hahn–Banach theorem implied the axiom of choice, it would imply the ultrafilter lemma (Theorem 7.8), contradicting the tenth row. This is the ground on which the caption of Figure A1.1 says that no arrow can be reversed. Rows fourteen to seventeen are non-implications between different branches of Figure A1.1. The remaining rows concern the statements of Figures A1.2 to A1.4. The row of Kőnig's lemma follows the wording of Section 13.3 and states the case of 2-colorings. The box of Ramsey's theorem in Figure A1.2 states the case of k-colorings (Theorem 13.5). For all infinite sets together, the two cases are equivalent in ZF. Treat all colors but the first as one color, apply the case of 2-colorings once, and then use induction on the number of colors. So both non-implications of that row hold for this box.

For a few more arrows, there is no accepted answer to whether the converse holds. Whether the Nielsen–Schreier theorem implies the axiom of choice was still listed as unsolved in 2025 (Section 8.3). A preprint of December 2026 claims a proof that it does; it has not yet been refereed. Three more arrows are these. The axiom of choice implies the partition principle, the partition principle implies the dual Cantor–Bernstein theorem, and the dual Cantor–Bernstein theorem implies that no partition has more blocks than points. Lévy asked as early as 1965 whether they can be reversed, and none of the three questions has an accepted answer (Section 20.4 and the historical notes of Chapter 20). On whether the partition principle implies the axiom of choice, a manuscript made public in the fall of 2026 claims to give a negative answer. The manuscript has not yet been refereed. For the current state, see the appendix "Open Problems". Which statements hold and which do not in the various models is shown in the appendix "Table of Models".
