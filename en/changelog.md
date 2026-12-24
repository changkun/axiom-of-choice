# Changelog

What changed in each update, the latest first.

## December 24, 2026

This update corrects what the book says about the state of the Riemann hypothesis. The theorems of Chapter 29 are unchanged.

- **Corrected:** The introduction of Chapter 29 called the Riemann hypothesis a famous unsolved problem. It now says that a proof, written in Lean and checked by programs, was made public in November 2026.
- **New:** The historical notes of Chapter 29 describe this proof and its state as of December 2026: it has not been published in a journal. They also explain that the proof does not by itself show that ZFC proves the Riemann hypothesis, because the type theory of Lean is stronger than ZFC. The chronology in Appendix 6 has one more entry.

## December 23, 2026

This update corrects statements and proofs in most chapters. The entries follow the order of the book, and the text of every page is easier to read.

- **Corrected:** Section 0.1, Part 1, and Chapter 1 said that the label at a theorem names the weakest choice principle its proof needs. It names the weakest principle known to suffice. The label [ZF] means that no choice principle is needed.
- **Corrected:** Section 0.2 and Theorem 4.3 in Chapter 4 said that the axiom schema of separation follows from replacement alone. The proof also uses the axiom of the empty set.
- **Corrected:** Some statements that ZF or ZFC cannot prove something left out the condition that the theory is consistent. The condition is now stated in Chapters 1, 3, 6, 7, 8, 12, 14, 21, 27, 42, 44, and 45.
- **Corrected:** Section 2.2 now gives the rules of choice for sets of rational numbers and for open intervals. In Chapter 3, one step of the proof needs three elements in a common γ-set, not two. The page also said that a well-order of the real numbers bears no relation to their sizes. It now says that it is not the order by size.
- **Corrected:** Section 11.7 said that measurable sets in the plane have equal area when one can be cut up and reassembled into the other. This holds for bounded sets. Proposition 10.3 now takes a first interval of length at most 1. The proof of item 4 of Theorem 0.6.6 now also covers half-open intervals.
- **Corrected:** The summary of Chapter 12 now says that an ultraproduct is $\aleph_1$-saturated when the language is countable and the ultrafilter on $\mathbb{N}$ is nonprincipal. The proof idea of Lemma 16.1 now covers "for all". In Chapter 17, the injections and linear orders exist in the original domain only when that domain satisfies choice.
- **Corrected:** The proof of Theorem 21.1 uses three properties of the real numbers, not two. The one that was missing is that they are uncountable. In Chapter 22, the Baire theorem and the Hahn–Banach theorem hold without choice for separable complete metric spaces and separable normed spaces. The proof idea of Theorem 22.4 now joins finitely many flipped images in its first step, and treats $-\nu$ as well in its second.
- **Corrected:** The formalization section of Chapter 23 now names every result without a Lean proof. Theorems 23.2, 23.5 to 23.12, and 23.14 and items 1 and 3 of Theorem 23.13 have a Lean statement only. Item 2 of Theorem 23.13 and Corollary 23.2 have none; the page had said only that "the other theorems" have none.
- **Corrected:** The summary of Chapter 25 said that projective determinacy follows from Woodin cardinals. Theorem 25.8 also needs a measurable cardinal above them. The proof of item 3 of Proposition 25.1 now includes finite intersections at the first level.
- **Corrected:** The proof idea of Theorem 26.6 said that a class whose sets all have scales within the class can be uniformized within it. The class must also be closed under certain operations; the Borel sets fail (Theorem 26.1). The summary said that the answer depends on further axioms from the third projective level up. This already happens for $\boldsymbol{\Pi}^1_2$ sets, at the second level.
- **Corrected:** In Section 27.4, the translation of arithmetic into set theory lacked the rule for $x=S(y)$. In Section 30.5, only the numbers that realize an implication are codes of machines. The page said that all realizing numbers are.
- **Corrected:** Section 32.5 now says that an object of a topos can be empty, so "for all" does not by itself give "there is". Section 31.7 gives the full reason why a choice operator conflicts with univalence: the chosen term must stay fixed under a swap that fixes nothing.
- **Corrected:** Theorem 33.5, Gelfand duality without points, is labeled [ZF] but used completeness with Cauchy sequences. Definition 33.7 now asks that every Cauchy filter converges. With countable choice the two agree; in ZF the new condition is stronger. The compact Hausdorff space in this section must be nonempty.
- **Corrected:** Chapter 34 now says that extensionality in the simple theory of types holds from level 1 on. The main part of the consistency proof for New Foundations is checked by machine, but one step still exists only on paper. The state described is that of December 2026.
- **Corrected:** Section 35.3 said that choice carries part of the strength of the excluded middle. In the set theory IZF it carries all of it; in CZF it gives it only for bounded formulas. Section 37.5 stated as a fact that no two incomparable natural theories are known. It is Koellner's remark of 2010, to which Hamkins objected in 2022. In Section 38.5, finite additivity comes from the linearity of the Banach limit, not from Definition 9.3.
- **Corrected:** Chapter 39 gave wrong reasons for several rows of its comparison table; they are now grouped by the theorems that prove them. The page said that with added conditions the two options "give the same theorems". It now says that the theorems just named hold under both.
- **Corrected:** In the example of Section 40.5, the number of outcomes "up" in 10,000 trials is between 2350 and 2650 with probability above 0.99. The page said between 2400 and 2600. Whether a hidden-variable model exists depends on axioms like the continuum hypothesis only for Pitowsky's model of 1982. Chapter 41 said that the nonmeasurable sets given by the axiom of choice are exactly the sets without a probability. It now claims this only for the Vitali set. The hints for Exercises 41.2 and 41.3 were rewritten.
- **Corrected:** Chapter 42 said that ultrafilters are the notions of "majority" closed under intersection and complement. They satisfy three conditions, which are now listed. The result that orders fair between generations cannot be represented by real numbers is now stated only for anonymity and the strong Pareto condition.
- **Corrected:** Chapter 44 now says which of its two models of ZFC contains the other: the larger one satisfies the continuum hypothesis. In the proof idea of Theorem 44.2, the uniform distribution is on the points left over, not on the whole set $S$. Chapter 43 no longer calls the "selection functions" of Escardó and Oliva choice functions.
- **Corrected:** The proof idea of Theorem 45.6 removed any epsilon term of highest rank. It must be a term with critical formulas that is not contained in another such term. Theorem 45.4 is the completeness of the calculus without quantifiers.
- **Corrected:** In Chapter 46, Feferman's claim of 1999 covers "practically all" mathematics used in science; the page said all, which was his conjecture of 1987. The page also no longer says that every step of a computation depends on real numbers.
- **Corrected:** Appendix 1 said that nothing in its table implies $\mathbf{V}=\mathrm{HOD}$. The axiom of constructibility does (Theorem 23.12), and the figure now has the arrow. Appendix 6 corrects dates and credits, including Stone's two notes of 1934 and 1935.
- **Corrected:** Small corrections. Section 0.1 credits the compactness theorem for the countable case to Gödel's paper of 1930, not to his dissertation of 1929. In Chapter 6, Lebesgue called an implication between two false propositions "of no interest", not "meaningless". The index set in Example 24.3 must be nonempty. In Chapter 41, the aim of dynamic programming is the infimum of the expected costs, not a least cost. In Chapter 43, the least factor greater than 1 has no smaller factor except 1; the exception was missing.
- **New:** Chapter 8 and Appendix 5 report a preprint of December 2026 that claims to prove the axiom of choice from the Nielsen–Schreier theorem. It has not been refereed. Appendix 5 also gives the state of Problems 1 and 2 as of late December 2026. Many theorems now have a sentence before them that says in plain words what they state. The reading list in Appendix 11 has one more paper, by Hamkins (2022).
- **Wording:** All pages are easier to read. Long sentences are split, and terms are explained where they first appear. On the Chinese pages, bold labels that showed literal asterisks now display as bold.
- **Figures and films:** Seventeen figures were corrected, among them figures of Chapters 9, 11, 21, 22, 23, 29, 31, 33, 41, and 43. The animated page now says that the error in König's proof of 1904 was found "soon afterwards", not "the next day". It also names regularity among the axioms that ZF adds to Zermelo's.

## December 12, 2026

Two animated pages show the statement of the axiom, its history, and the worlds with and without it.

- **Figures and films:** The animated page is linked from Chapters 1 and 6. It is available [in English](https://changkun.de/axiom-of-choice/en/animation/) and [in Chinese](https://changkun.de/axiom-of-choice/animation/).

## December 11, 2026

The English edition was published. It has the introduction, 46 chapters, and 11 appendices of the Chinese edition.

## December 7, 2026

The book was first published, in Chinese, with all its parts.
