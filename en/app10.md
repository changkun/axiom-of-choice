# Appendix 10: Chapter Dependency Diagram

In a university course catalog, some courses list "prerequisites". Someone who has not studied linear algebra cannot keep up with the first lecture of functional analysis. Other courses borrow a single result from another course in one particular week, and leafing through that course's lecture notes at that time is enough. The chapters of this book relate to one another in the same way. Some chapters rest as a whole on the definitions and constructions of an earlier chapter; others use one earlier theorem in a single proof. This appendix draws the first kind of relation in two diagrams and lists both kinds in one table. It also checks three reading routes: whether a reader who follows a route meets a chapter that has not been read and that cannot be done without.

## How to read the diagrams and the table

A chapter needs another chapter "read first" in two cases: its main text uses the definitions, theorems, or constructions of that chapter again and again, or one of its main constructions rests on a theorem of that chapter. For example, Chapter 10 builds a Bernstein set along a well-order of the real numbers. It uses the ordinals of Chapter 5 together with the well-ordering theorem (Theorem 6.1) and transfinite recursion (Lemma 6.1) of Chapter 6, so Chapter 10 needs Chapters 5 and 6 first. A chapter need only "consult" another chapter when its arguments or statements also use results, definitions, or constructions of that chapter, but only in a few places. A look at that chapter on reaching them is then enough. Merely mentioning another chapter without using its content, as in "such a model is constructed in Chapter 19", does not count as a dependency. Neither does setting the results of two chapters side by side for comparison. Citations in the historical notes and the bibliographic notes do not count either. The diagrams and the table follow the mathematical content of the chapters. When the section "Lean formalization" of a chapter uses Lean declarations of another unit, that section states which unit each of them comes from. Such uses are not counted separately in the table. The appendix "Notes on Lean" explains how to read that section.

The two diagrams draw only the relation "read first": an arrow from A to B means that B needs A first. The relation "consult" is listed only in the table. Figure A10.1 draws the relations between Parts 1 to 9, and Figure A10.2 those between Chapters 1 to 26. Chapters 27 to 46 appear only in Figure A10.1, grouped by part; their relations chapter by chapter are in the table at the end of this appendix. An arrow of Figure A10.2 that can be composed of other arrows is not drawn. Chapter 7, for instance, needs Chapters 1 and 6 first, while Chapter 6 already needs Chapter 1 first. So the diagram draws only the two arrows from Chapter 1 to Chapter 6 and from Chapter 6 to Chapter 7. Hence the full set of prerequisites of a chapter consists of all the chapters that can be reached in the diagram by walking backward along the arrows. The table lists only the direct prerequisites.

Part 0 is preliminary material for consultation, and neither diagram draws it. Its six sections follow one another in order. Section 0.2 needs Section 0.1 first, Section 0.3 needs Section 0.2, and Section 0.4 needs Sections 0.2 and 0.3. Section 0.5 needs Section 0.4 first, and Section 0.6 needs Sections 0.4 and 0.5. The table shows which sections of Part 0 each chapter uses.

## Between the parts

![Figure A10.1 The dependencies between Parts 1 to 9. An arrow from part A to part B means that at least a third of the chapters of B need some chapter of A first. A thick arrow means that at least half of the chapters of B do. Part 0 is there for all the parts to consult and is not drawn.](../figures/en/svg/app10-parts.svg)

The arrows of Figure A10.1 are most concentrated at Part 2. In each of Parts 3, 4, 7, and 8, at least half of the chapters need Part 2 first. In Part 3, six of the seven chapters need Chapter 6 or Chapter 7 first. The two thick arrows from Part 1 to Parts 2 and 3 both come from Chapter 1. Chapters 6 and 7 and Chapters 10 to 13 all need the statement of the axiom of choice in Chapter 1 first.

Part 8 receives the most arrows. Of its five chapters, Chapters 36 to 39 need Part 2 first, Chapters 35, 36, 38, and 39 need Part 3 first, and Chapters 37 to 39 need Parts 4 and 5 first. The thick arrow from Part 3 to Part 8 comes mainly from Chapter 8 and Chapter 10: Chapters 35, 36, 38, and 39 each need at least one of these two chapters first. Part 9 rests mainly on Part 6: Chapters 40, 44, and 46 need Chapter 27 first, and Chapter 42 needs Chapter 28 first. The arrows into Part 7 come only from Parts 1 and 2. The three chapters of Part 6 each have prerequisites of their own. Chapter 27 needs Chapter 16 first, Chapter 28 needs Chapters 6, 8, 9, and 13, and Chapter 29 needs Chapter 2, so four thin arrows point to Part 6.

Links that involve only one or two chapters, fewer than a third of the chapters, are not drawn. For example, Chapter 17 needs Chapter 1 first, Chapter 19 needs Chapter 10, and Chapter 33 needs Chapter 9. Chapter 44 needs Chapter 38 of Part 8 first, and Chapter 46 needs Chapter 36 of Part 8. All of them are in the table.

## The chapters of Parts 1 to 5

![Figure A10.2 The dependencies between Chapters 1 to 26. An arrow from chapter A to chapter B means that B needs A first; an arrow that can be composed of other arrows is not drawn. From top to bottom, Part 1 takes two rows, Part 2 one row, Part 3 two rows, and Parts 4 and 5 three rows each.](../figures/en/svg/app10-chapters.svg)

Figure A10.2 has two starting points. Chapter 1 states the axiom of choice, and Chapters 2, 3, 4, 6, and 11 start directly from it. The ordinals, cardinals, and transfinite recursion of Chapter 5 use only Part 0. Chapter 6 needs both Chapter 1 and Chapter 5 first, and Chapter 7 follows Chapter 6. In Part 3, Chapters 8, 9, 12, and 13 start from the weak choice principles of Chapter 7. Chapter 10 uses the ordinals of Chapter 5 and the well-ordering theorem of Chapter 6. Chapter 14 continues Chapter 10, turning the two methods used there for building Vitali sets and Bernstein sets into general methods.

Part 4 is a chain. Chapter 15 needs Chapter 5 first. Chapters 16 and 17 both need Chapter 15 first, and Chapter 17 also needs Chapter 7. Chapter 18 needs Chapters 16 and 17 first. Chapter 19 needs Chapter 18 first, and also the Vitali sets of Chapter 10. The chapters of Part 5 attach at different earlier places. Chapter 20 attaches to the Dedekind-finite sets of Chapter 2 and the models of Chapter 19, Chapter 21 to Chapter 18, and Chapter 22 to Chapter 9. Chapter 23 attaches to the ultrafilters of Chapter 12 and the regular and inaccessible cardinals of Chapter 19. Chapter 24 attaches to the infinite games of Chapter 14, Chapter 25 needs Chapter 24 and the trees of Chapter 13 first, and Chapter 26 follows Chapter 25.

Every arrow in the diagram points from an earlier chapter to a later one. In a few places the main text argues the other way round and uses a result of a later chapter. The reader can accept the result used for the time being and come back after reading the later chapter. The table marks these places with "(later)", meaning that the chapter uses a result or definition of the later chapter. Citing a model constructed later in order to show that some statement cannot be proved is not marked "(later)". Two of these places are whole sections built on later chapters. Section 17.6 uses the forcing and symmetric extensions of Chapter 18, and is best read after Chapter 18. Section 21.3 uses results of Chapter 24 on the axiom of determinacy (Theorem 24.6, Corollary 24.7, and others), and is best read after Chapter 24. Sections 21.2 and 21.5 also use results of Chapter 24 (Theorem 24.9, Corollary 24.7). The remaining places are as follows. Section 1.3 says that two statements are equivalent: the set of all nonempty subsets of the set of real numbers has a choice function, and the set of real numbers has a well-order. One direction of this uses Corollary 3.1. Chapter 3 uses the comparison theorem for well-ordered sets from Chapter 5 and the proof of Theorem 6.1 in Chapter 6. Chapter 4 uses results on ordinals from Chapter 5, the axiom of dependent choice of Chapter 7, and the countable models of Chapter 15. Chapter 5 shows from Theorem 6.1 that "the cardinal of every infinite set is an aleph" is equivalent to the axiom of choice. Chapter 8 uses the compactness of product spaces from Chapter 9 and Theorem 13.11 of Chapter 13. Chapter 10 uses the constructible universe of Chapter 16 and the regular cardinals of Chapter 19. Chapter 15 uses the reflection principle and Theorem 16.7 of Chapter 16. Section 15.6 also uses the fact that the argument of Chapter 18 needs only finitely many axioms. Theorem 16.8 of Chapter 16 uses Definition 27.2. Section 17.6 also uses the regular cardinals of Chapter 19, and Chapter 17 further uses Theorem 20.2 and Theorem 20.4. Chapter 18 uses Theorem 20.12. Chapter 19 uses several results and definitions of Chapters 20 to 24 (for example Theorem 20.11, Corollary 21.1, Corollary 22.1, Theorem 23.6, Definition 24.2). Chapter 23 uses results of Chapter 24 on the axiom of determinacy. Chapter 24 uses the Borel hierarchy of Chapter 25.

## Three reading routes

The three routes below are for different readers to choose from. Each first lists what is to be read, then says where it runs in the two diagrams and what has to be consulted outside it along the way.

**To see only what the axiom of choice does.** Consult Part 0 as needed. Read Part 1, Chapters 6 and 7, Part 3, Chapters 20 and 22, Chapter 27, and Chapter 39. Add the appendix "Choice Principles Needed by Common Theorems" and the appendix "Common Misconceptions", and leave out Part 4. In Figure A10.2 this route starts from Chapter 1, enters Part 3 through Chapters 6 and 7, and then goes on to Chapters 20 and 22 of Part 5. Chapter 27 and Chapter 39 lie in Parts 6 and 8 of Figure A10.1. In four places, a unit that a chapter on the route needs first or consults lies outside the route.

The first place is Chapter 5, which Chapters 6, 10, and 20 need first. Chapter 6 uses three tools: transfinite recursion (Lemma 6.1), the comparison of well-ordered sets (Lemma 6.2), and the Hartogs number (Lemma 6.3). Section 6.1 restates them and explains the ideas of their proofs, so the reader can go on without reading Chapter 5; the complete proofs are in Chapter 5. In addition, the proof of Theorem 6.5 uses Theorem 5.15, and the proof idea for the converse of Theorem 6.8 uses the cumulative hierarchy of Section 5.3. These have to be looked up when the reader reaches them. When Chapter 10 builds a Bernstein set, it uses the ordinals of Chapter 5. A set that can be well-ordered is equinumerous with some ordinal, and the least such ordinal is an initial ordinal. Chapter 20 uses the Hartogs numbers of Section 5.4 and the cardinals of Section 5.5. Chapters 3, 4, 7, 12, 14, and 27 also use the ordinals, the comparison of well-ordered sets, well-founded relations (Definition 5.6), or transfinite recursion from Chapter 5. Looking these up on reaching them is enough.

The second place is Part 4. Chapter 20 needs Chapters 18 and 19 first, but uses only properties of two models from them. The basic Cohen model of Section 18.7 has an infinite Dedekind-finite set of real numbers. In the Feferman–Lévy model of Section 19.4 the set of real numbers is a union of countably many countable sets. Chapter 20 states these two facts where it uses them, so consulting these two sections is enough. It also consults the constructible universe of Chapter 16, and the basic Fraenkel model and the Jech–Sochor embedding theorem of Chapter 17. Chapter 22 mentions the Solovay model of Section 19.5, and that too needs only consulting. Chapters 4 and 10 each also have one place that uses results of Part 4, which comes later. Section 4.6 uses the countable models of Chapter 15, and Section 10.4 uses the constructible universe of Chapter 16 and the regular cardinals of Chapter 19.

The third place is Chapter 16, which Chapter 27 needs first: Section 27.3 takes, inside a model of ZF, the constructible universe of that model itself. Chapter 27 states the results it needs as Theorem 27.1 and gives a proof idea, so the reader can accept this theorem and read on. To know why it holds, one needs to read Sections 16.1 to 16.6 and the proof of Theorem 16.7. Chapter 27 also consults the relativization of Section 15.1, the absoluteness of Section 15.3, the Cohen reals of Chapter 18, and the Solovay model of Chapter 19.

The fourth place is Chapters 19 and 24, which Chapter 39 needs first; this place weighs the most. Chapter 39 compares two options: to accept the full axiom of choice, or to keep only the axiom of dependent choice and add a further assumption. The comparison repeatedly uses the content of these two chapters. From Chapter 19 it uses the regular and inaccessible cardinals (Theorem 19.2 and others), and the Solovay model and the results of Shelah in Section 19.5 (Theorem 19.4, Theorem 19.5, Corollary 19.2). From Chapter 24 it uses the axiom of determinacy of Section 24.1, the definition of regularity properties (Definition 24.2), and the consequences of the axiom of determinacy (Theorem 24.4, Theorem 24.6, Corollary 24.7). It also uses the determinacy obtained from large cardinals in Section 24.6 (Theorem 24.9). Before Chapter 39, a reader on this route should read at least Sections 19.1, 19.2, and 19.5 and Sections 24.1 and 24.3 to 24.6, or else take these results as known. In addition, Chapter 39 consults Theorem 15.1, Theorem 16.7, Theorem 21.1, Definition 23.4, Theorem 23.6, Proposition 36.3, and Example 37.1.

**To see how independence is proved.** On top of the previous route, read Chapter 5, the whole of Part 4, and Chapters 23 to 26. In Figure A10.2 this route fills in the whole chain that starts from Chapter 5: Chapter 15, Chapters 16 and 17, Chapters 18 and 19, and then Chapters 20 and 23. It also adds the branch from Chapter 14 to Chapters 24, 25, and 26. Chapters 5, 15 to 19, 23, and 24, which the previous route had to read or consult outside itself, are now all on the route. Every chapter that a chapter on the route needs first is on the route as well. Outside the route only three places still have to be consulted: Chapter 21 (Chapter 19 uses Corollary 21.1, and Chapter 39 uses Theorem 21.1), Proposition 36.3, and Example 37.1. Two points about the order need attention. First, Section 17.6 is best read after Chapter 18. Second, Chapters 1, 3 to 5, 8, 10, 15 to 19, 23, and 24 on this route use later chapters in a few places. The results and definitions used are given in the paragraph above that lists these uses, and the reader can accept them for the time being on reaching them.

**To read only the history.** Read the introductions and the historical notes of the chapters, together with the appendix "Chronology". Where the introduction of a chapter cites an earlier theorem by its number, it says at that place what the theorem states. For example, the introductions of Chapters 29, 40, and 44 cite Theorem 27.3, and each of them explains what it is about. So reading the introductions does not require reading the main text first. The history of the whole book can be read along six threads, each made up of a few chapters of Figure A10.2. The well-ordering problem is in Chapters 3 and 4, the measure problem in Chapters 10 and 11, and infinite games in Chapters 14 and 24. Independence is in Chapters 16 to 19, large cardinals in Chapters 23 and 24, and definable sets in Chapters 25 and 26.

## The units each chapter needs first and consults

The table has one row for each chapter. The column "Read first" gives the units that the chapter needs first, and the column "Consult" the units that it need only consult. A number beginning with 0 is a section of Part 0, and the other numbers are chapters. The mark "(later)" means that the chapter so marked comes after the chapter of the row, which uses its results or definitions. Among the numbers without "(later)", three or more consecutive ones are written in the form "9 to 11". The table lists only direct relations. To find all the prerequisites of a chapter, one can trace the column "Read first" back row by row. For Chapters 1 to 26 one can also search backward along the arrows in Figure A10.2. For example, Chapter 41 needs Section 0.6 and Chapters 10, 14, 19, 22, and 26 first. Chapter 26 in turn needs Chapter 25 first, and Chapter 25 needs Chapter 24 first.

| Chapter | Read first | Consult |
| --- | --- | --- |
| 1 Statement of the axiom of choice | 0.1, 0.3 to 0.5 | 0.2, 3 (later) |
| 2 Implicit uses | 0.4, 0.5, 1 | 0.3, 0.6 |
| 3 Well-ordering theorem | 0.5, 1 | 0.3, 0.4, 5 (later), 6 (later) |
| 4 ZF axiom system | 0.1, 0.2, 0.5, 1 | 0.3, 0.4, 5 (later), 7 (later), 15 (later) |
| 5 Ordinals and cardinals | 0.2, 0.4, 0.5 | 0.3, 1, 6 (later) |
| 6 Equivalents | 0.3, 0.5, 0.6, 1, 5 | 0.2, 0.4 |
| 7 Weak choice principles | 0.1, 0.5, 0.6, 1, 6 | 0.4, 2, 5 |
| 8 Algebra | 0.6, 6, 7 | 0.1, 0.5, 9 (later), 13 (later) |
| 9 Topology and functional analysis | 0.6, 6, 7 | 0.4, 1 |
| 10 Nonmeasurable sets | 0.5, 0.6, 1, 5, 6 | 0.1, 0.3, 0.4, 7, 16 (later), 19 (later) |
| 11 Paradoxical decompositions | 0.6, 1 | 0.5, 6 to 9 |
| 12 Ultrafilters and ultraproducts | 0.1, 1, 7 | 0.4, 0.5, 4, 5, 10 |
| 13 Combinatorics and graph theory | 0.1, 1, 7 | 0.4, 0.5, 6 |
| 14 Transfinite recursive constructions | 0.5, 6, 10 | 0.3, 0.4, 0.6, 1, 3, 5, 7, 12 |
| 15 Models and consistency | 0.1, 0.2, 0.4, 5 | 0.5, 4, 12, 16 (later), 18 (later) |
| 16 Constructible universe | 0.1, 0.5, 5, 15 | 0.4, 3, 6, 12, 27 (later) |
| 17 Permutation models | 0.1, 1, 5, 7, 15 | 0.2, 0.4, 0.6, 6, 11, 13, 16, 18 (later), 19 (later), 20 (later) |
| 18 Forcing | 0.5, 15 to 17 | 0.1, 1, 2, 5 to 7, 20 (later) |
| 19 Models where the axiom of choice fails | 5, 7, 10, 15, 16, 18 | 0.1, 0.5, 0.6, 6, 8, 9, 11, 12, 14, 20 (later), 21 (later), 22 (later), 23 (later), 24 (later) |
| 20 Cardinals in ZF | 0.5, 2, 5, 6, 18, 19 | 0.3, 0.4, 0.6, 1, 7, 16, 17 |
| 21 Continuum hypothesis | 0.5, 5, 6, 18 | 0.3, 0.6, 2, 10, 16, 19, 24 (later) |
| 22 Analysis under dependent choice | 0.6, 7, 9 | 0.3, 0.5, 1, 6, 8, 10, 19, 20 |
| 23 Large cardinals | 12, 16, 19 | 0.1, 0.5, 0.6, 5, 6, 10, 15, 18, 24 (later) |
| 24 Axiom of determinacy | 0.5, 0.6, 14 | 0.1, 5 to 7, 10, 12, 15, 16, 19, 23, 25 (later) |
| 25 Descriptive set theory | 0.6, 13, 24 | 0.5, 1, 5, 7, 10, 14, 16, 19, 23 |
| 26 Uniformization | 0.6, 1, 25 | 0.3, 0.5, 16 |
| 27 Absoluteness and conservativity | 0.1, 0.4, 0.6, 16 | 0.2, 5, 6, 10, 13, 15, 18, 19 |
| 28 Reverse mathematics | 0.6, 6, 8, 9, 13, 27 | 0.1, 0.4, 0.5, 7, 26 |
| 29 Riemann hypothesis | 0.4, 0.6, 2, 27 | 0.1, 0.5 |
| 30 Constructive mathematics | 0.1, 0.3, 1 | 0.2, 0.4, 7, 15, 18, 28 |
| 31 Type theory | 1, 30 | 0.1, 0.3, 7 |
| 32 Category theory and toposes | 6, 30 | 0.1 to 0.6, 1, 4, 5, 11, 15, 18 |
| 33 Point-free topology | 6, 7, 9 | 22, 28, 30, 32 |
| 34 New Foundations | 0.2, 5 | 0.1, 0.3, 0.5, 1, 4, 6, 7, 15 to 17, 19, 23 |
| 35 Nonconstructive existence proofs | 0.4, 0.5, 1, 2, 8, 10, 30 | 0.1 to 0.3, 0.6, 3, 4, 6, 7, 16, 23, 31 |
| 36 Justification of axioms | 1, 2, 4, 6, 8, 27 | 0.1, 0.2, 0.4, 5, 7, 9 to 11, 16, 19, 20, 22 to 25, 28, 35 |
| 37 Multiverse view and realism | 5, 15, 16, 18, 23 to 25 | 0.1, 1, 4, 10, 19, 27, 36 |
| 38 Uncountable sets and regularity properties | 0.5, 0.6, 6, 10, 11, 14, 19, 24 | 0.4, 3, 7, 9, 12, 18, 20 to 22, 25, 26 |
| 39 Comparing choice principles | 6 to 12, 19, 22, 24, 27 | 0.1, 0.6, 15, 16, 21, 23, 36, 37 |
| 40 Physics | 9, 22, 27 | 0.1, 0.5, 0.6, 6, 14, 18, 19, 25, 33 |
| 41 Probability theory and statistics | 0.6, 10, 14, 19, 22, 26 | 0.4, 0.5, 7, 9, 11, 12, 20, 25 |
| 42 Social choice theory | 12, 26, 28 | 0.3, 0.5, 0.6, 7, 19, 24 |
| 43 Computer science | 0.1, 5, 31 | 0.4, 0.6, 7, 15, 18, 27, 28, 30, 32, 33 |
| 44 Machine learning | 0.5, 18, 27, 31, 38, 42 | 0.1, 0.6, 6, 10, 21, 22, 25, 26, 30 |
| 45 Linguistics | 0.1, 1, 32 | 0.2, 3, 6, 12, 15, 18 |
| 46 Indispensability arguments | 15, 27, 28, 36, 40, 43 | 0.1, 0.4, 0.6, 4, 6, 8 to 10, 16, 19, 22, 39, 41, 42, 44, 45 |
