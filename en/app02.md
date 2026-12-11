# Appendix 2: Table of Models

To show that "everyone who can swim can ride a bicycle" is false, it is enough to find one person who can swim but cannot ride a bicycle. Showing that one choice principle does not imply another works the same way: find a world that satisfies all the axioms of ZF, in which the first principle holds and the second does not. Such a world is what Chapter 15 calls a model. Chapters 16 to 21 construct or use eight models of ZF, and Chapter 17 also has three models with atoms. Each model was first built for one question, for example whether the real numbers can be well-ordered, whether a union of countably many countable sets is countable, or whether every set of real numbers can be given a measure. Many other statements hold or fail in the same model, and they are scattered over the chapters. This appendix collects them.

## How to read the tables

In each table below, a row is a statement and a column is a model. A cell reading "holds" means that the statement holds in the model; a cell reading "does not hold" means that its negation holds there; a blank means that the chapters of this book give no answer, not that the question has no answer. The handbook of Howard and Rubin mentioned in Chapter 19, Section 19.7 collects many such models and lists, for each model, the statements known to hold in it and those known not to hold.

Every cell has a source: either an explicit statement of some chapter about the model, or a direct consequence of such a statement through a theorem this book proves in ZF or an implication explained in the text. For example, $\mathbb{R}$ is not well-orderable in the basic Cohen model (Corollary 18.2), and by item 1 of Theorem 21.2, $2^{\aleph_0}=\aleph_1$ does not hold there either. After each table, the sources of its cells are listed model by model.

The existence of a model rests on preconditions, most of them the assumption that some theory is consistent; the last section lists these preconditions. Every "does not imply" read off the tables carries the corresponding precondition. In the basic Cohen model the ultrafilter lemma holds and the axiom of countable choice does not, and constructing this model needs only the assumption that ZF is consistent; so if ZF is consistent, ZF plus the ultrafilter lemma cannot prove the axiom of countable choice. In Shelah's Baire property model the axiom of dependent choice holds and the ultrafilter lemma does not, and this model too needs only the assumption that ZF is consistent; so under the same assumption, the axiom of dependent choice does not imply the ultrafilter lemma (Section 19.7).

Some rows each stand for several equivalent formulations. In ZF, the ultrafilter lemma is equivalent to the Boolean prime ideal theorem (Theorem 7.9, Theorem 7.10); $\mathrm{CH}$ is equivalent to Cantor's formulation "every subset of $\mathbb{R}$ is either countable or equinumerous with $\mathbb{R}$" (Theorem 21.1); the existence of a Vitali set is equivalent to the existence of a transversal of the set $\mathbb{R}/{\sim}$ formed by the equivalence classes under rational difference (Proposition 19.2). "$\omega_1$ injects into $\mathbb{R}$" is the $\aleph_1\le2^{\aleph_0}$ of Chapter 21.

The statements of the rows are defined in the following places: the axiom of choice, Chapter 1; the axiom of countable choice and $\mathrm{AC}_\omega(\mathbb{R})$, Definition 7.1; the axiom of dependent choice, Definition 7.2; the ultrafilter lemma, Definition 7.4; the Boolean prime ideal theorem, Definition 7.6; the ordering principle, Definition 7.8; the axiom of choice for finite sets and the axiom of choice for two-element sets, Definition 7.9; well-orderable, Definition 3.1; Dedekind-finite and Dedekind-infinite, Definition 2.2; alephs, Chapter 5; regular cardinals and singular cardinals, Definition 19.2; $\mathrm{CH}$, Definition 0.5.4; Cantor's formulation and $2^{\aleph_0}=\aleph_1$, Definition 21.1; $\mathrm{GCH}$, Definition 16.4; the partition principle, Definition 20.2; Lebesgue measure, Lebesgue measurable, the Baire property, and Borel sets, Section 0.6; the perfect set property, Definition 24.2; Vitali sets, Definition 10.2; the Hahn–Banach theorem, Theorem 7.14; the Banach–Tarski theorem, Theorem 11.5; Hamel bases, Definition 8.2; the axiom of determinacy, Section 24.1; the axiom of constructibility $\mathbf{V}=\mathbf{L}$, Definition 16.3; the Nielsen–Schreier theorem, Theorem 8.8.

The three permutation models of Chapter 17 are models of set theory with atoms, $\mathrm{ZFA}$, not models of ZF; they have a table of their own, the last one.

## Eight models of ZF

| Model | Source | How it is obtained |
| --- | --- | --- |
| Constructible universe $\mathbf{L}$ | Chapter 16 | Start from the empty set; each level adds only the definable subsets of the level before |
| Generic extension adding $\aleph_2$ Cohen reals | Corollary 18.1, Section 21.5 | Force over a countable transitive model of ZFC |
| Basic Cohen model | Definition 18.10 | Add countably infinitely many Cohen reals and keep only the symmetric sets |
| Feferman–Lévy model | Definition 19.4 | Collapse the $\omega_1,\omega_2,\dots$ of the ground model all to countable ordinals and keep only the symmetric sets |
| Shelah's Baire property model | Theorem 19.5(3) | In a forcing extension, take the sets hereditarily definable from a real and ordinals |
| Solovay model | Definition 19.6 | Collapse an inaccessible cardinal to $\aleph_1$ and take the sets hereditarily definable from ordinals and countable sequences of ordinals |
| Gitik model | Section 19.6 | Make the cofinality of every strongly compact cardinal $\omega$, then take the symmetric part |
| $\mathbf{L}(\mathbb{R})$ | Section 24.6 | Start from all the real numbers; each level adds only the definable subsets of the level before |

$\mathbf{L}(\mathbb{R})$ is always a model of ZF. Its column in the tables below describes the situation under the large cardinal assumptions of Theorem 24.9, where the axiom of determinacy holds in it; this is how Chapter 21 uses it.

Figure A2.1 draws the eight models and twenty-eight statements in one table. The models of the first two columns satisfy the axiom of choice, and those of the last six do not; the row below the header gives the assumption required to construct each model. The next three sections take the figure apart, each with the sources of its cells; the models of the section "Three permutation models" that follows them are not in the figure.

![Figure A2.1 The table of eight models of ZF against twenty-eight statements. The two columns on the left are the constructible universe L and the generic extension adding ℵ₂ Cohen reals, which satisfy the axiom of choice; the six columns on the right are models in which the axiom of choice fails. The row below the header gives the required assumption of each model, and the note below the figure explains the abbreviations used in that row. The statements fall into three groups: choice principles, reals and cardinals, and sets of reals and analysis. A check mark means that the statement holds in the model, a cross that it does not hold, and a blank that the chapters of this book give no answer. The two rows "axiom of choice" and "ℝ is well-orderable" have crosses in all six columns on the right.](../figures/en/svg/app02-table.svg)

## Three models in which the axiom of choice fails, assuming only that ZF is consistent

| Statement | Basic Cohen model | Feferman–Lévy model | Shelah's Baire property model |
| --- | --- | --- | --- |
| **Choice principles** | | | |
| Axiom of choice | does not hold | does not hold | does not hold |
| Axiom of dependent choice | does not hold | does not hold | holds |
| Axiom of countable choice | does not hold | does not hold | holds |
| $\mathrm{AC}_\omega(\mathbb{R})$ | does not hold | does not hold | holds |
| Ultrafilter lemma | holds |  | does not hold |
| Ordering principle | holds |  |  |
| Axiom of choice for two-element sets | holds |  |  |
| A union of countably many countable sets is countable | holds | does not hold | holds |
| **Reals and cardinals** | | | |
| $\mathbb{R}$ is well-orderable | does not hold | does not hold | does not hold |
| $\mathbb{R}$ is a union of countably many countable sets | does not hold | holds | does not hold |
| There is an infinite Dedekind-finite set of real numbers | holds | does not hold | does not hold |
| $\omega_1$ injects into $\mathbb{R}$ | holds | does not hold | holds |
| $\omega_1$ is a regular cardinal | holds | does not hold | holds |
| Every uncountable aleph is a singular cardinal | does not hold |  | does not hold |
| $\mathrm{CH}$ | does not hold |  | does not hold |
| $2^{\aleph_0}=\aleph_1$ | does not hold | does not hold | does not hold |
| $\mathrm{GCH}$ | does not hold | does not hold | does not hold |
| Partition principle | does not hold | does not hold |  |
| **Sets of reals and analysis** | | | |
| Every set of real numbers is Lebesgue measurable | does not hold |  | does not hold |
| Every set of real numbers has the Baire property | does not hold |  | holds |
| Every set of real numbers has the perfect set property | does not hold |  | does not hold |
| A Vitali set exists | holds |  | does not hold |
| Every set of real numbers is a Borel set |  | holds | does not hold |
| Lebesgue measure is countably additive |  | does not hold | holds |
| Hahn–Banach theorem | holds |  | does not hold |
| Banach–Tarski theorem | holds |  |  |
| $\mathbb{R}$ has a Hamel basis | holds |  | does not hold |
| Axiom of determinacy | does not hold | does not hold | does not hold |

**Basic Cohen model** (Definition 18.10). Corollary 18.2: $\mathbb{R}$ has an infinite Dedekind-finite subset, $\mathbb{R}$ is not well-orderable, and $\mathrm{AC}_\omega(\mathbb{R})$ and the axiom of choice do not hold. Section 19.3: the axiom of countable choice and the axiom of dependent choice do not hold; the Boolean prime ideal theorem holds, and hence the ultrafilter lemma, the Hahn–Banach theorem, and the Banach–Tarski theorem hold, and there is a nonmeasurable set of real numbers; every family of nonempty finite sets has a choice function, and the axiom of choice for two-element sets is a special case of this; a Vitali set exists, and there is a set of real numbers without the Baire property; a union of countably many countable sets is countable, and $\omega_1$ is a regular cardinal; $\omega_1$ injects into $\mathbb{R}$. That the ordering principle holds is shown at the end of Section 17.6 and at the end of Section 18.7, and that $\mathrm{CH}$ does not hold, in Section 21.1. Section 8.2: Beriashvili, Schindler, Wu, and Yu proved that $\mathbb{R}$ has a Hamel basis in this model. The remaining cells follow from these in ZF: a union of countably many countable sets is countable while $\mathbb{R}$ is uncountable (Theorem 0.5.9), so $\mathbb{R}$ is not a union of countably many countable sets; $\omega_1$ is regular, so not every uncountable aleph is singular; $2^{\aleph_0}=\aleph_1$ does not hold (item 1 of Theorem 21.2), and $\mathrm{GCH}$ does not hold (Theorem 21.5); the perfect set property implies Cantor's formulation (Section 21.5; the proof of item 1 of Corollary 24.7 uses only the perfect set property), and Cantor's formulation does not hold here, so the perfect set property does not hold; the partition principle implies the axiom of dependent choice (Section 2.4), so the partition principle does not hold; the axiom of determinacy implies $\mathrm{AC}_\omega(\mathbb{R})$ (Theorem 24.4), so it does not hold. Outside the table: $\mathbb{R}$ is not comparable with its Hartogs number (Section 20.2); there is a function that is sequentially continuous at a point but not continuous there (Theorem 20.12); Łoś's theorem for countable index sets (Theorem 12.4) does not hold (Section 12.3); every family of nonempty well-orderable sets has a choice function (Section 19.3).

**Feferman–Lévy model** (Definition 19.4). Section 19.4: $\mathbb{R}$ is a union of countably many countable sets, so "a union of countably many countable sets is countable" does not hold. Proposition 19.1: $\mathrm{AC}_\omega(\mathbb{R})$ does not hold, and $\mathbb{R}$ is not well-orderable; $\omega_1$ is a singular cardinal; $\omega_1$ does not inject into $\mathbb{R}$; every set of real numbers is a Borel set; there is no measure that is defined on all Borel sets, is countably additive, and gives every interval its length, so Lebesgue measure is not countably additive. By item 1 of Proposition 7.1 and Theorem 7.4, the axiom of countable choice and the axiom of dependent choice do not hold; by Theorem 6.1, the axiom of choice does not hold; by item 1 of Theorem 21.2 and Theorem 21.5, $2^{\aleph_0}=\aleph_1$ and $\mathrm{GCH}$ do not hold; the axiom of determinacy implies $\mathrm{AC}_\omega(\mathbb{R})$ (Theorem 24.4), so it does not hold. Section 20.5: every infinite subset of $\mathbb{R}$ has a countably infinite subset. Section 20.4: the partition principle does not hold (Theorem 20.10, Theorem 20.11). Outside the table: the dual Cantor–Bernstein theorem does not hold (Section 20.4); there is a function from $\mathbb{R}$ onto $\omega_1$, that is, $\aleph_1\le^*2^{\aleph_0}$ (Theorem 20.6); Lebesgue outer measure is not countably subadditive (Section 20.5); a union of countably many meager sets can fail to be meager (Section 19.4); the Borel hierarchy reaches its top at some finite level (Section 25.1); the $\omega_1$ of this model is the $\omega_\omega$ of the ground model used in the construction (Section 19.4).

**Shelah's Baire property model** (item 3 of Theorem 19.5). The axiom of dependent choice holds, and every set of real numbers has the Baire property. Section 19.5: there is no Vitali set and no Bernstein set (Proposition 10.3); there is no nonprincipal ultrafilter, so the ultrafilter lemma does not hold; $\mathbb{R}$ has no Hamel basis (see also Section 8.2); there is a set of real numbers equinumerous with $\omega_1$, and there is also a nonmeasurable set of real numbers. That the Hahn–Banach theorem does not hold is shown in Corollary 22.1 and Section 22.5. Obtained in ZF from the axiom of dependent choice: the axiom of countable choice and $\mathrm{AC}_\omega(\mathbb{R})$ (Theorem 7.4, item 1 of Proposition 7.1); a union of countably many countable sets is countable (Theorem 7.2), so $\mathbb{R}$ is not a union of countably many countable sets; there is no infinite Dedekind-finite set (Theorem 20.3); $\omega_1$ is regular (Theorem 19.2), so not every uncountable aleph is singular; Lebesgue measure is countably additive (Theorem 0.6.7); there is a set of real numbers that is not a Borel set (Theorem 25.2). $\mathbb{R}$ is not well-orderable, since otherwise $\mathbb{R}/{\sim}$ would have a transversal (Proposition 14.2), that is, a Vitali set would exist (Proposition 19.2); hence the axiom of choice, $2^{\aleph_0}=\aleph_1$, and $\mathrm{GCH}$ do not hold (Theorem 6.1, item 1 of Theorem 21.2, Theorem 21.5). $\omega_1$ is regular and injects into $\mathbb{R}$, so by Corollary 19.2 the perfect set property does not hold; by item 4 of Theorem 21.2, $\mathrm{CH}$ does not hold; by item 2 of Corollary 24.7, the axiom of determinacy does not hold. Outside the table: there is no Banach limit on $\ell^\infty$, and every linear operator from a Banach space is bounded (Section 22.5); the hat puzzle has no solution (Section 19.5).

## Three models that need large cardinals

| Statement | Solovay model | Gitik model | $\mathbf{L}(\mathbb{R})$ |
| --- | --- | --- | --- |
| **Choice principles** | | | |
| Axiom of choice | does not hold | does not hold | does not hold |
| Axiom of dependent choice | holds | does not hold | holds |
| Axiom of countable choice | holds | does not hold | holds |
| $\mathrm{AC}_\omega(\mathbb{R})$ | holds | does not hold | holds |
| Ultrafilter lemma | does not hold |  | does not hold |
| Ordering principle | does not hold |  |  |
| Axiom of choice for two-element sets | does not hold |  |  |
| A union of countably many countable sets is countable | holds | does not hold | holds |
| **Reals and cardinals** | | | |
| $\mathbb{R}$ is well-orderable | does not hold | does not hold | does not hold |
| $\mathbb{R}$ is a union of countably many countable sets | does not hold |  | does not hold |
| There is an infinite Dedekind-finite set of real numbers | does not hold |  | does not hold |
| $\omega_1$ injects into $\mathbb{R}$ | does not hold |  | does not hold |
| $\omega_1$ is a regular cardinal | holds | does not hold | holds |
| Every uncountable aleph is a singular cardinal | does not hold | holds | does not hold |
| $\mathrm{CH}$ | holds |  | holds |
| $2^{\aleph_0}=\aleph_1$ | does not hold | does not hold | does not hold |
| $\mathrm{GCH}$ | does not hold | does not hold | does not hold |
| Partition principle | does not hold | does not hold | does not hold |
| **Sets of reals and analysis** | | | |
| Every set of real numbers is Lebesgue measurable | holds |  | holds |
| Every set of real numbers has the Baire property | holds |  | holds |
| Every set of real numbers has the perfect set property | holds |  | holds |
| A Vitali set exists | does not hold |  | does not hold |
| Every set of real numbers is a Borel set | does not hold |  | does not hold |
| Lebesgue measure is countably additive | holds |  | holds |
| Hahn–Banach theorem | does not hold |  | does not hold |
| Banach–Tarski theorem | does not hold |  | does not hold |
| $\mathbb{R}$ has a Hamel basis | does not hold |  | does not hold |
| Axiom of determinacy |  | does not hold | holds |

**Solovay model** (Definition 19.6). Section 19.5: the axiom of dependent choice holds; every set of real numbers is Lebesgue measurable, has the Baire property, and has the perfect set property; there is no Vitali set; there is no nonprincipal ultrafilter, and the ultrafilter lemma does not hold; the Hahn–Banach theorem does not hold (Corollary 22.1); the Banach–Tarski theorem does not hold (see also Section 11.4); $\mathbb{R}$ has no Hamel basis; $\mathrm{CH}$ holds in the form of Cantor's formulation (see also Section 21.5); $\omega_1$ does not inject into $\mathbb{R}$ (the proof of Corollary 19.2), and hence the partition principle does not hold (Theorem 20.10; see also Theorem 20.6); $\mathbb{R}$ is not well-orderable, and $2^{\aleph_0}=\aleph_1$ does not hold (Corollary 21.1); there is a family of two-element sets without a choice function, and $\mathbb{R}/{\sim}$ cannot be linearly ordered, so the axiom of choice for two-element sets and the ordering principle do not hold. Obtained in ZF from the axiom of dependent choice: the axiom of countable choice and $\mathrm{AC}_\omega(\mathbb{R})$ (Theorem 7.4, item 1 of Proposition 7.1); a union of countably many countable sets is countable (Theorem 7.2), so $\mathbb{R}$ is not a union of countably many countable sets; there is no infinite Dedekind-finite set (Theorem 20.3); $\omega_1$ is regular (Theorem 19.2), so not every uncountable aleph is singular; Lebesgue measure is countably additive (Theorem 0.6.7); there is a set of real numbers that is not a Borel set (Theorem 25.2). The axiom of choice and $\mathrm{GCH}$ do not hold (Theorem 6.1, Theorem 21.5, Section 21.5). Outside the table: the $\omega_1$ of this model is the original inaccessible cardinal (Section 19.5); every linear operator from a Banach space is bounded (Theorem 22.5); the hat puzzle has no solution (Section 19.5).

**Gitik model** (Section 19.6). Every limit ordinal has cofinality $\omega$, and every uncountable aleph is a singular cardinal, so $\omega_1$ is not regular; the axiom of countable choice and the axiom of dependent choice do not hold. Proposition 19.3: $\omega_1$ is the union of a sequence of countable sets, so "a union of countably many countable sets is countable" does not hold; $\mathrm{AC}_\omega(\mathbb{R})$ does not hold, and $\mathbb{R}$ is not well-orderable. From this, in ZF: the axiom of choice, $2^{\aleph_0}=\aleph_1$, and $\mathrm{GCH}$ do not hold (Theorem 6.1, item 1 of Theorem 21.2, Theorem 21.5); the axiom of determinacy does not hold (Theorem 24.4); the partition principle implies the axiom of dependent choice (Section 2.4), so the partition principle does not hold. Outside the table: there is no inaccessible cardinal and no measurable cardinal (item 3 of Proposition 19.3); "the power set of a well-orderable set is well-orderable" does not hold (Section 19.6).

**$\mathbf{L}(\mathbb{R})$** (under the assumptions of Theorem 24.9). The axiom of determinacy holds (Theorem 24.9). From this, in ZF: $\mathbb{R}$ is not well-orderable, and the axiom of choice does not hold (Corollary 24.3); $\mathrm{AC}_\omega(\mathbb{R})$ holds (Theorem 24.4); every set of real numbers is Lebesgue measurable, has the Baire property, and has the perfect set property (Theorem 24.6); $\mathrm{CH}$ holds, $\omega_1$ does not inject into $\mathbb{R}$, and $2^{\aleph_0}=\aleph_1$ does not hold (Theorem 21.3), and by Theorem 20.10 the partition principle does not hold either; the ultrafilter lemma does not hold (Section 24.3); Lebesgue measure is countably additive (Section 24.4); the Hahn–Banach theorem does not hold, because it implies that a nonmeasurable set of real numbers exists (Theorem 39.2); the Banach–Tarski theorem does not hold (Section 39.3); $\mathrm{GCH}$ does not hold (Theorem 21.5). The axiom of dependent choice holds in $\mathbf{L}(\mathbb{R})$; this is a theorem of Kechris (Section 24.6). From it, in ZF: the axiom of countable choice (Theorem 7.4); a union of countably many countable sets is countable (Theorem 7.2), so $\mathbb{R}$ is not a union of countably many countable sets; there is no infinite Dedekind-finite set (Theorem 20.3); $\omega_1$ is regular (Theorem 19.2), so not every uncountable aleph is singular; there is a set of real numbers that is not a Borel set (Theorem 25.2); there is no Vitali set (Corollary 10.1); every set of real numbers has the Baire property, so $\mathbb{R}$ has no Hamel basis (Section 8.2).

## Two models in which the axiom of choice holds

The axiom of choice holds in these two models. Every row of the tables of the two preceding sections, except the three rows about the continuum hypothesis, is settled by the axiom of choice and takes the same value in both models. The table below lists only the statements on which the two models differ, or about which there is a conclusion for only one of them.

| Statement | Constructible universe $\mathbf{L}$ | Generic extension adding $\aleph_2$ Cohen reals |
| --- | --- | --- |
| $\mathbf{V}=\mathbf{L}$ | holds | does not hold |
| Every set of natural numbers is constructible | holds | does not hold |
| $\mathrm{CH}$ | holds | does not hold |
| $2^{\aleph_0}=\aleph_1$ | holds | does not hold |
| $\mathrm{GCH}$ | holds | does not hold |
| $\omega_2$ injects into $\mathbb{R}$ | does not hold | holds |
| $\mathbb{R}$ has a well-order defined by a formula without parameters | holds |  |

**Constructible universe $\mathbf{L}$** (Chapter 16). $\mathbf{V}=\mathbf{L}$, the axiom of choice, and $\mathrm{GCH}$ hold in it (Theorem 16.3, Theorem 16.5, Theorem 16.6), so $\mathrm{CH}$ and $2^{\aleph_0}=\aleph_1$ hold, and $\omega_2$ does not inject into $\mathbb{R}$, which is equinumerous with $\omega_1$. $\mathbb{R}$ has a well-order defined by a formula without parameters (Section 16.5), and the restriction of this well-order to $\mathbb{N}^{\mathbb{N}}$ is $\Sigma^1_2$ (Theorem 16.8); there is a nonmeasurable $\boldsymbol{\Delta}^1_2$ set of real numbers, there is also a $\boldsymbol{\Delta}^1_2$ set of real numbers without the Baire property, and there is an uncountable $\boldsymbol{\Pi}^1_1$ set of real numbers that contains no nonempty perfect set (Corollary 25.1).

**Generic extension adding $\aleph_2$ Cohen reals** (Corollary 18.1). ZFC holds in it, $\mathrm{CH}$ does not hold, and $\omega_2$ injects into $\mathbb{R}$ (the proof of Corollary 18.1, Section 21.5), so $2^{\aleph_0}=\aleph_1$ does not hold; $\mathrm{GCH}$ implies $\mathrm{CH}$ (after Definition 16.4), so it does not hold either. The added Cohen reals are not constructible (end of Section 18.5), so $\mathbf{V}=\mathbf{L}$ does not hold. When the ground model satisfies $\mathrm{GCH}$, $2^{\aleph_0}$ is exactly $\aleph_2$ (Section 18.5).

The remaining cells of these two columns of Figure A2.1 follow from the axiom of choice and the following theorems: the axiom of dependent choice, the axiom of countable choice, $\mathrm{AC}_\omega(\mathbb{R})$, and the ultrafilter lemma (Theorem 7.3, Theorem 7.4, item 1 of Proposition 7.1, Theorem 7.8); the axiom of choice for two-element sets is a special case of the axiom of choice; every set is well-orderable (Theorem 6.1), so the ordering principle holds, $\mathbb{R}$ is well-orderable, and $\omega_1$ injects into $\mathbb{R}$ (item 3 of Theorem 21.2); a union of countably many countable sets is countable (Theorem 7.2), so $\mathbb{R}$ is not a union of countably many countable sets; there is no infinite Dedekind-finite set (Theorem 20.3); $\omega_1$ is regular (Theorem 19.2), so not every uncountable aleph is singular; the partition principle (Theorem 20.8); a Vitali set exists (Theorem 10.1), is not measurable (Corollary 10.1), and does not have the Baire property (Proposition 10.3); a Bernstein set exists (Theorem 10.4), neither it nor its complement contains a nonempty perfect set, and one of the two is uncountable (the proof of Corollary 19.2), so the perfect set property does not hold; there is a set of real numbers that is not a Borel set (Theorem 25.2); Lebesgue measure is countably additive (Theorem 0.6.7); the Hahn–Banach theorem (Theorem 7.14); the Banach–Tarski theorem (Theorem 11.5); $\mathbb{R}$ has a Hamel basis (Corollary 8.3); the axiom of determinacy does not hold (Corollary 24.3).

## Three permutation models

These three models are models of set theory with atoms, $\mathrm{ZFA}$ (Chapter 17). A theorem of ZF need not hold unchanged in $\mathrm{ZFA}$, so the table below fills in only the conclusions that Chapters 17 and 8 state about these models.

| Statement | Basic Fraenkel model | Second Fraenkel model | Ordered Mostowski model |
| --- | --- | --- | --- |
| Axiom of choice | does not hold | does not hold | does not hold |
| Axiom of countable choice |  | does not hold |  |
| Axiom of choice for finite sets | does not hold | does not hold | holds |
| Axiom of choice for two-element sets | does not hold | does not hold | holds |
| Ordering principle | does not hold | does not hold | holds |
| Boolean prime ideal theorem | does not hold | does not hold | holds |
| Ultrafilter lemma | does not hold | does not hold | holds |
| Every infinite set has a countably infinite subset | does not hold |  | does not hold |
| The power set of every infinite set is Dedekind-infinite | does not hold |  |  |
| Nielsen–Schreier theorem | does not hold |  |  |

**Basic Fraenkel model** (Section 17.3). Theorem 17.2: the set $A$ of atoms is infinite and has no countably infinite subset, and its power set is Dedekind-finite; the set of all two-element subsets of $A$ has no choice function, so the axiom of choice for two-element sets, the axiom of choice for finite sets, and the axiom of choice do not hold; there is no linear order on $A$, so the ordering principle does not hold. Chapter 17 points out that the proof that derives the ordering principle from the Boolean prime ideal theorem by way of the ultrafilter lemma (Theorem 7.9, Theorem 7.11, Theorem 7.17) works in $\mathrm{ZFA}$ as well (Section 17.5), so the Boolean prime ideal theorem and the ultrafilter lemma do not hold either. The free group with the set of all atoms as its basis has a subgroup that is not free, and the Nielsen–Schreier theorem does not hold (Section 8.3).

**Second Fraenkel model** (Section 17.4). The family formed by countably many pairs of socks has no choice function, so the axiom of countable choice, the axiom of choice for two-element sets, the axiom of choice for finite sets, and the axiom of choice do not hold (Theorem 17.3). The set of atoms cannot be linearly ordered (Section 17.5, Exercise 17.3), so the ordering principle does not hold, and for the reason given in the previous paragraph, the Boolean prime ideal theorem and the ultrafilter lemma do not hold either. This is Fraenkel's model of 1922 (historical notes of Chapter 17).

**Ordered Mostowski model** (Section 17.5). The set of atoms can be linearly ordered, but the set of its nonempty subsets has no choice function; the set of atoms is not well-orderable, and the axiom of choice does not hold (Lemma 17.5); the set of atoms is an infinite set without a countably infinite subset (Exercise 17.5). The ordering principle holds (Theorem 17.4), and by Theorem 7.18 the axiom of choice for finite sets also holds (Section 17.5), with the axiom of choice for two-element sets as a special case. The proof idea of Theorem 17.4 shows that the Boolean prime ideal theorem holds in this model, and by Theorem 7.9 the ultrafilter lemma also holds. This proof uses the Boolean prime ideal theorem once, in the original domain.

Sentences that speak only about objects from some set upward to some fixed level, that is, boundable statements, can be carried over to models of ZF by the Jech–Sochor embedding theorem (Corollary 17.2). Example 17.5 carries over the following: there is an infinite set without a countably infinite subset; there is an infinite set whose power set is Dedekind-finite; there is a set that cannot be linearly ordered; there is a family of countably many two-element sets without a choice function. That the Nielsen–Schreier theorem cannot be proved in ZF is obtained in the same way (Section 8.3). In the ordered Mostowski model, "the ordering principle holds and the axiom of choice does not" is not a boundable statement and cannot be carried over in this way; the same conclusion in ZF comes from the basic Cohen model (end of Section 17.6).

## Preconditions for the existence of the models

- **Constructible universe $\mathbf{L}$.** No additional assumption is needed: ZF proves that every axiom of ZF, as well as $\mathbf{V}=\mathbf{L}$, the axiom of choice, and $\mathrm{GCH}$, holds when relativized to $\mathbf{L}$. So if ZF is consistent, ZF plus $\mathbf{V}=\mathbf{L}$ plus the axiom of choice plus $\mathrm{GCH}$ is also consistent (Theorem 16.7).
- **Generic extension adding $\aleph_2$ Cohen reals.** The construction starts from a countable transitive model of ZFC (Corollary 18.1), where a countable transitive model is understood in the sense of Section 15.6 and is only required to satisfy a sufficiently large finite list of axioms; Chapter 21 takes a ground model satisfying $\mathrm{GCH}$, for example $\mathbf{L}$. If ZF is consistent, ZFC plus the negation of $\mathrm{CH}$ plus "there is a set of natural numbers that is not constructible" is also consistent (Corollary 18.3).
- **Basic Cohen model.** The construction starts from a countable transitive model of ZFC and needs only the assumption that ZF is consistent (Theorem 18.8).
- **Feferman–Lévy model.** The construction starts from a countable transitive model of ZFC that satisfies $2^{\aleph_n}=\aleph_{n+1}$ for every $n$, for example a model satisfying $\mathbf{V}=\mathbf{L}$, and needs only the assumption that ZF is consistent (Section 19.4).
- **Shelah's Baire property model.** The construction starts from a model satisfying ZFC and $\mathrm{CH}$, and needs only the assumption that ZF is consistent (item 3 of Theorem 19.5).
- **Solovay model.** The ground model must contain an inaccessible cardinal, and the assumption needed is that ZFC plus "there is an inaccessible cardinal" is consistent (item 1 of Theorem 19.5). If only the axiom of countable choice and the measurability of every set of real numbers are required, this assumption still cannot be removed (item 2 of Theorem 19.5).
- **Gitik model.** The assumption needed is that ZFC plus "for every ordinal $\alpha$ there is a strongly compact cardinal greater than $\alpha$" is consistent (Section 19.6).
- **$\mathbf{L}(\mathbb{R})$.** It is defined in ZF and is always a model of ZF (Section 24.6). The situation described by the cells of the tables requires assuming, in ZFC, that there are $\omega$ Woodin cardinals and a measurable cardinal greater than all of them (Theorem 24.9). Section 24.6 records Woodin's result: ZFC plus "there are $\omega$ Woodin cardinals" is consistent if and only if ZFC plus "the axiom of determinacy holds in $\mathbf{L}(\mathbb{R})$" is consistent.
- **Three permutation models.** They are constructed in $\mathrm{ZFA}$: the basic Fraenkel model requires the set of atoms to be infinite, and the other two require it to be countably infinite. If ZF is consistent, $\mathrm{ZFA}$ plus the axiom of choice plus "the set of atoms is countably infinite" is also consistent (Proposition 17.3). The proof that the ordering principle and the Boolean prime ideal theorem hold in the ordered Mostowski model uses the Boolean prime ideal theorem in the original domain (Theorem 17.4).
