# Appendix 9: Notes on Lean

When a piece of furniture is assembled, each step of the instructions names the parts it uses. Once it is assembled, going through the parts list shows which parts were used. The theorems of this book have such a list as well. The section "Lean formalization" of each section and chapter writes the theorems of the text, as far as possible, as statements that the proof assistant Lean (Chapter 31) can read. The proofs that are written out are checked by Lean step by step. For a checked proof, Lean can also list the axioms it uses directly or indirectly. Such a section explains only the theorems of its own unit, except that the one in Chapter 1 also explains the way of reading shared by the whole book. This appendix explains what the whole book has in common: the Lean needed to read these statements, how the code is organized, and which versions are used. It then explains how to compile the code oneself and view the axioms a proof uses, and gives the scale of the formalization of the whole book.

## The Lean needed to read the statements

The section "Lean formalization" of Chapter 1 covers the basics of reading Lean statements. It introduces the two libraries of this book: `AC` is built on Mathlib, the mathematics library of Lean, and `ACStrict` depends only on Lean itself. It explains types and propositions (`x : α`, `P : Prop`): `theorem` states and proves a proposition, and `def` gives a name to an object or a proposition. It also covers how parameters and hypotheses are written, the levels of types, `Type u`, and how to read the column "Axiom report" of the tables. Read that section first, before the table of any unit. The table below lists the notations that recur throughout the book and the places that explain them.

| Object in the text | Written in Lean | Explained in |
| --- | --- | --- |
| Proposition | `P : Prop` | Chapter 1 |
| Set | a type `α : Type u` | Chapter 1 |
| Subset, family of sets | in `AC` a subset is `Set α` and a family of sets is `S : I → Set α` or `Set (Set α)`; in `ACStrict` they are predicates, such as `S : I → α → Prop` | Chapter 1 |
| Function | in `AC` a Lean function `f : α → β`; in `ACStrict` a graph `F : α → β → Prop` | Chapter 1 |
| Injection, bijection | `X ↪ Y`, `X ≃ Y`; being equinumerous is `Nonempty (X ≃ Y)` | Section 0.5 |
| Finite, countable | `Finite X`, `AC.Sec05.IsCountable X` | Section 0.5 |
| Choice principles | `AC.AxiomOfChoice`, `AC.ZornLemma`, `AC.CountableChoice`, and others | Chapters 1, 6, and 7 |
| Ordinal, cardinal | Mathlib's `Ordinal` (order types), `Cardinal.mk X` | Chapter 5 |
| A model of ZFC | Mathlib's `ZFSet` | Chapter 5 |
| Language, sentence, theory | `L : Language`, `Sentence L`, `Theory L` (the notation of Foundation, a library of mathematical logic; some chapters use Mathlib's `FirstOrder.Language`, for example Chapter 12) | Section 0.1 |
| Provable, consistent | `T ⊢ σ`, `Entailment.Consistent T` | Section 0.1 |
| The language of set theory, ZF | `ℒₛₑₜ`, `𝗭𝗙` | Section 0.2 |
| ZFC | `𝗭𝗙𝗖` | Chapter 23 |
| Terms, formulas, and provability of the epsilon calculus | `ETerm L`, `EFormula L`, `EpsProvable` | Chapter 45 |

By the objects they speak about, the Lean statements of the book fall into three kinds, and the three say different things.

The first kind is about Lean's types, and most declarations of the book are of this kind. Sets are written as types, subsets as `Set α` or as predicates, and a theorem holds for every type at every level. Such a theorem is a theorem of Lean's logic, and this logic includes the axiom of choice `Classical.choice`: in `AC` every type has a well-order (`AC.Ch06.wellOrdering` of Chapter 6). So the fact that such a statement holds does not by itself show that it holds in ZF. Which axioms the proof uses is seen from the axiom report described below.

The second kind is about `ZFSet`. Mathlib constructs in Lean a model of ZFC whose sets form the type `ZFSet`; in it the membership relation is well-founded and the axiom of choice holds. Some theorems of Chapters 5, 15, 16, 18, 19, 23 to 27, and 37 are of this kind, for example the theorems about von Neumann ordinals, the cumulative hierarchy, transitive models, and forcing. Chapter 34 uses `ZFSet` to show that the hypotheses of its arguments can be satisfied. Chapter 17 builds the universe with atoms `Obj A` in the same way, and the theorems there are read in the same way. What Lean confirms is that the statement holds in this one model; this does not yet mean that ZF proves it.

The third kind is about provability in a formal theory and is built on Foundation, a library of mathematical logic. `𝗭𝗙 ⊢ σ` says that Foundation's theory `𝗭𝗙` proves the sentence `σ` of the language of set theory. `𝗭𝗙` proves the same sentences as the ZF of the text (this follows from the argument of Section 0.2 and has no Lean proof), and its axioms do not include the axiom of choice. So such a row confirms the label [ZF] by its statement alone, even when its axiom report has `Classical.choice`: this axiom is used in the argument on Lean's side, and the axioms of `𝗭𝗙` do not include it. Consistency is written `Entailment.Consistent T`. Foundation constructs a model of ZFC in Lean and from it proves that `𝗭𝗙` and `𝗭𝗙𝗖` are consistent (`zf_consistent`, `zfc_consistent`, Chapter 16). So when the premise is exactly "ZF is consistent" or "ZFC is consistent", the premise already holds in Lean, and an implication with it as the premise says only its conclusion (Chapters 15, 16, and 27). This is not so when the premise is that ZF together with other sentences is consistent (Chapter 46). Nor is such an implication the relative consistency of Definition 15.2. Definition 15.2 requires a transformation of formal proofs, while the Lean statement says only the implication (Chapters 15 and 16). Chapter 45 is the only unit that writes out its own syntax and calculus. The epsilon calculus has a term-forming rule that binds a variable, and none of the existing libraries has such a rule. So its terms, formulas, calculus, and semantics are written out in `lean/AC/Ch45/`. The languages, theories, and provability of the other units are all built on the syntax of the libraries.

## How the code is organized

The files linked from the tables can be read directly on the book's web pages: each link in a table opens that file. To compile and check the code, one needs a copy of the whole code repository. The repository is public at github.com/changkun/axiom-of-choice, and the version control program git makes a copy of it with the command:

```
git clone https://github.com/changkun/axiom-of-choice
```

The Lean code of this book is a Lake project in the directory `lean/` of this repository. Lake is Lean's build tool; it is installed together with Lean and compiles the code according to `lean/lakefile.toml`. This file declares the two libraries of the book, `ACStrict` and `AC`, and the two libraries they depend on, Mathlib and Foundation. A Lean file is a module: the module name of `lean/AC/Ch06/Zorn.lean` is `AC.Ch06.Zorn`, and the `import` lines at the beginning of a file import other modules.

The two libraries differ in what they depend on. `ACStrict` depends only on Lean's core and imports no module outside itself. It contains a few theorems, chosen because their proofs do not use the axiom of choice. They are: finite choice (Theorem 1.1); the equivalence of the axiom of choice with "a product of nonempty sets is nonempty" and with "every surjection has a right inverse" (Theorems 1.3 and 6.3); Cantor's theorem and the Cantor–Bernstein theorem (Theorems 0.5.7 and 0.5.8); the implications from the well-ordering theorem and from Zorn's lemma to the axiom of choice (the converses of Theorems 6.1 and 6.2); Diaconescu's theorem (Theorem 30.1). Of its nine files, `ACStrict/Basic.lean` defines graphs of functions, choice functions, and the axiom of choice, and each of the others treats one topic, for example `ACStrict/Zorn.lean`. The names of its declarations have the form `ACStrict.ac_of_zorn`, without a unit name.

`AC` is built on Mathlib and Foundation and contains the remaining declarations, one file or one directory for each section and each chapter. Section 0.1 is `AC/Sec01.lean`, and Chapter 1 is `AC/Ch01.lean`. Some units are a directory. For example, Chapter 5 is divided by topic into several files, `AC/Ch05/Ordinals.lean`, `AC/Ch05/Cardinals.lean`, and others. The file with the same name as the directory, `AC/Ch05.lean`, imports them and lists which theorems each file corresponds to. In general a file with the same name as a directory only imports other files; for Chapters 3 and 37 this file also contains declarations. The declarations of a unit begin with a prefix such as `AC.Ch05.` or `AC.Sec01.`, and the files in one directory share this prefix. The names of the solutions of the Lean exercises of the chapters contain `Exercises`, for example `AC.Ch01.Exercises.least_is_choice`. When the unit is a file, they are in that file. When the unit is a directory, they are in general in its `Exercises.lean`; those of Chapter 37 are in `AC/Ch37.lean`. The statements shared by several chapters are in [AC/Defs.lean](../lean/AC/Defs.lean). These are the choice principles of Chapters 1, 6, and 7, for example `AC.AxiomOfChoice`, and their names carry no unit name.

Two root files connect all the files. [AC.lean](../lean/AC.lean) first imports `AC.Defs` and then the sections and chapters in reading order; [ACStrict.lean](../lean/ACStrict.lean) imports the nine files and lists the theorems each file corresponds to. Each file begins with an explanatory note, and each declaration is preceded by a doc comment, written between `/--` and `-/`, which says what in the text it corresponds to.

To get from the text to the code, one row of a table is enough. The column "Lean declaration" gives the full name, whose beginning tells which library the declaration is in and which unit it belongs to. The column "File" links to the file that contains it. In a file, the declarations are written between `namespace AC.Ch06` and `end AC.Ch06`. Such a stretch is called a namespace, and inside it the names leave out the prefix: `AC.Ch06.transfinite_recursion` is written `theorem transfinite_recursion` in [AC/Ch06/Lemmas.lean](../lean/AC/Ch06/Lemmas.lean). When a theorem has already been proved in another unit, its row gives the declaration and the file of that unit. For example, Theorem 5.7 of Chapter 5 is Lemma 6.1, and the table gives that declaration. The statements of a section can also use declarations of other units, and that section says which unit they come from; for example, Chapter 21 uses `AC.Ch07.RealsWellOrderable` of Chapter 7.

## Versions

`lean/lean-toolchain` has a single line, `leanprover/lean4:v4.35.0`; that is, this book uses Lean 4.35.0. `lean/lakefile.toml` requires version `v4.35.0` of Mathlib, which goes with this version of Lean; for Foundation it names a commit directly. A commit is a version of the code recorded by git, identified by a string of hexadecimal digits. `lean/lake-manifest.json` records the commits actually used:

| Library | Requirement in `lakefile.toml` | Commit in `lake-manifest.json` |
| --- | --- | --- |
| Mathlib | `v4.35.0` | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Foundation | the same commit | `fbcfee52cb4a892087fa978366282a9ebd844f29` |

This file also records the commits of the libraries that the two depend on, and this fixes the versions. Lake's documentation (src/lake/README.md in github.com/leanprover/lean4) says that the commits used are recorded in `lake-manifest.json` so that later compilations use the same versions. It also says that dependencies already fixed are updated only by `lake update`; other commands do not update them. Lean itself is managed by the installer elan, which selects this version according to `lean-toolchain` and downloads it automatically when needed (elan's documentation, github.com/leanprover/elan). So later compilations of this code still use these versions. Do not run `lake update`: it serves to update dependencies already fixed and may change the versions recorded above. The declarations in the tables, the cited theorems of Mathlib and Foundation, and the axiom reports all refer to these versions.

## Compiling the code

In a copy of the code repository, after installing elan as its documentation describes, run in the directory `lean/`:

```
lake exe cache get
lake build
```

The first command downloads files that have been compiled in advance by Mathlib's automated pipeline, which saves the time of compiling Mathlib on one's own machine. This cache contains only Mathlib and the libraries it depends on. It does not contain the compiled output of the projects that depend on Mathlib (Mathlib's documentation: the README of github.com/leanprover-community/mathlib4, leanprover-community.github.io/install/project.html, and the page "Using mathlib4 as a dependency" of the Mathlib wiki). The second command compiles the default targets in `lakefile.toml`, that is, the two libraries of this book. Foundation and these two libraries are not in the cache and are compiled on one's own machine. By Lake's own help text (`lake help build`), compiling does not update the dependencies. When only the library `ACStrict` is wanted, run `lake build ACStrict`.

The check script in the root directory of the repository does the same compilation and then compares the code with the text:

```
./scripts/check.sh lean
```

It needs Python 3.11 or later, and also git: the script uses git to list the files of the repository. It checks the following. `sorry` (Lean's placeholder for a proof not yet written) does not occur in `lean/AC`, `lean/ACStrict`, or the two root files, and there are no `axiom` declarations. `ACStrict` imports no module outside itself. Every file of the repository under these two directories is imported by the file one level up that has the same name as its directory, so all of them take part in the compilation. `lake build` succeeds. Every theorem of every section and chapter has a row in its table. Every declaration in the tables exists; one with a proof is a `theorem`, and one marked "no Lean proof yet" is a `def` whose value is a proposition. The axioms that Lean reports agree with the column "Axiom report". Where the column reads "no axioms" or lists axiom names, the two are exactly the same; where it reads "has `Classical.choice`", the report contains this axiom. If the report of any declaration in the tables contains `sorryAx`, the check fails. No declaration of `ACStrict` in the tables depends on `Classical.choice`. The table at the end of this appendix agrees with the tables of the sections and chapters.

## Viewing the axioms a proof uses

Lean's command `#print axioms`, followed by the name of a declaration, lists all the axioms that the declaration uses directly or indirectly. The column "Axiom report" of the tables is its output. The command is written in a file that imports the module containing the declaration. For example, save the following as a file `Axioms.lean`:

```lean
import ACStrict.Zorn
import AC.Ch06.Zorn

#print axioms ACStrict.ac_of_zorn
#print axioms AC.Ch06.zorn_of_wellOrdering
```

First compile the two libraries as in the previous section, then run `lake env lean` in `lean/`, followed by the path of this file. For example, when the file is in the root directory of the repository, the command is `lake env lean ../Axioms.lean`. `lake env` runs the command after it in the environment that Lake has set up for this project, and so Lean finds the compiled modules. The command `lake env` itself does not compile anything. Lean prints:

```
'ACStrict.ac_of_zorn' depends on axioms: [propext, Quot.sound]
'AC.Ch06.zorn_of_wellOrdering' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Both declarations are in the table of Chapter 6. The first is the converse of Theorem 6.2, that Zorn's lemma implies the axiom of choice, and is in `ACStrict`. The second is Theorem 6.2, that the well-ordering theorem implies Zorn's lemma, and is in `AC`. The axioms in the reports are Lean's three standard axioms: propositional extensionality `propext`, the axiom of the quotient construction `Quot.sound`, and Lean's built-in axiom of choice `Classical.choice`. The section "Lean formalization" of Chapter 1 explains what each of them says, one by one, and Section 31.8 explains their status in Lean. Lean's law of excluded middle is derived from these three, by the argument of Theorem 30.1. So the first proof does not use Lean's built-in axiom of choice, and the law of excluded middle it needs is the hypothesis `em` (Chapter 6). The second report has `Classical.choice`. This axiom comes with Mathlib and does not tell whether the theorem needs the axiom of choice; what Lean confirms is that every step of the argument holds. Lean's reference manual (lean-lang.org/doc/reference/latest/Axioms/) lists `sorryAx` besides these three. It enters a proof with the placeholder `sorry`, can prove any proposition, and should not appear in a finished proof. The check above ensures that the code of this book contains no `sorry` and that no declaration in the tables depends on `sorryAx`.

In `ACStrict` the report of each theorem is fixed right after it; for example, in [ACStrict/Cantor.lean](../lean/ACStrict/Cantor.lean), Cantor's theorem is followed by:

```lean
/-- info: 'ACStrict.cantor' does not depend on any axioms -/
#guard_msgs in #print axioms cantor
```

The comment records the expected report, and compilation fails when the actual report differs from it; so when `lake build` succeeds, these reports have not changed.

What a report shows and what it does not show is discussed in full in that section of Chapter 1. There are three main points. First, a report without `Classical.choice` confirms that the proof does not use Lean's built-in axiom of choice. As regards the law of excluded middle this requirement is stricter than ZF. A proof that does not use this axiom is strong evidence that the theorem is provable in ZF, but it is not yet a formal proof of that. Second, a report that contains the axiom does not tell whether the theorem needs the axiom of choice. Third, the report does not check whether the Lean statement is the theorem of the text. In `AC` there are also reports without `Classical.choice`. For example, the proofs of Chapters 30 and 31 cite no theorems of Mathlib, and their reports are as meaningful as those in `ACStrict`.

Rows whose hypothesis or conclusion is a choice principle are read in the way Chapter 1 describes. In `AC` the choice principles are all provable, so such a row confirms that the argument written in the file is correct; it does not show that the hypothesis is necessary. Some hypotheses can even be refuted in Lean. The axiom of determinacy contradicts the axiom of choice and does not hold in Lean (Chapter 24), and the same is true of "$\mathbb{R}$ is not well-orderable" (Chapter 21). Every theorem with one of them as a hypothesis can be proved by refuting the hypothesis. The rows of this kind that have proofs in Chapters 21, 24, and 38 use the hypothesis as the text does and do not refute it. When no proof that uses the hypothesis as the text does can be written, only the proposition is recorded, and the table reads "no Lean proof yet". A proof that does not use the hypothesis can always be written in Lean, and it shows nothing (Chapters 6 and 24).

The tables have two other kinds of entry. A declaration marked "no Lean proof yet" is a `def … : Prop` that writes out only the statement without asserting that it holds (Chapter 1). The text says in one sentence what is missing. A row marked "no Lean statement" has no Lean declaration, and the text explains why. In most of these rows, the statement needs definitions that the existing libraries lack. Examples are the encoding of formulas inside ZF and the satisfaction relation (Chapters 15 and 16), and the translation of the sentences of arithmetic into the language of set theory (Chapter 27). For a few rows, a Lean statement would show nothing, for example because the premise or the conclusion is already a theorem of Foundation (Chapters 15 and 39).

## The scale of the formalization

The table below counts, part by part, the declarations in the tables of the sections and chapters. "Declarations with a proof" are the `theorem`s that have a proof. "Of these, without `Classical.choice`" are those among them whose report lacks this axiom. "Declarations with a statement only" are the `def`s marked "no Lean proof yet". These three columns count declarations, not theorems: a theorem can have several declarations, and the rows of the tables for definitions and exercises are counted too. A declaration listed by several units is counted only once, in the part of the unit that lists it first in reading order. The last column is the number of rows marked "no Lean statement". Each such row is a theorem or a part of a theorem (for example an item, a sentence, or a direction).

| Part | Declarations with a proof | Of these, without `Classical.choice` | Declarations with a statement only | Rows with no Lean statement |
|---|---|---|---|---|
| Part 0 | 87 | 9 | 0 | 0 |
| Part 1 | 49 | 6 | 0 | 0 |
| Part 2 | 93 | 5 | 5 | 0 |
| Part 3 | 147 | 1 | 6 | 0 |
| Part 4 | 139 | 1 | 37 | 21 |
| Part 5 | 131 | 3 | 41 | 2 |
| Part 6 | 43 | 1 | 11 | 33 |
| Part 7 | 102 | 48 | 7 | 2 |
| Part 8 | 53 | 1 | 4 | 9 |
| Part 9 | 95 | 6 | 21 | 4 |
| Total | 939 | 81 | 132 | 71 |

Almost all theorems of Parts 0 to 3 have proofs. The proofs without `Classical.choice` are concentrated in Part 7. The proofs of Chapters 30 and 31 do not cite Mathlib, and most of the arguments of Chapter 34 that take comprehension instances as hypotheses also use none of Lean's axioms. The theorems without a proof in the library of this book are concentrated in Parts 4 to 6. Their topics are the constructible universe, forcing, large cardinals, the axiom of determinacy, descriptive set theory, absoluteness, and reverse mathematics. For some of them the statement can be written, but the proof requires a very long argument. For example, the proof of the Borel determinacy theorem (Chapter 24) uses Martin's unraveling and a transfinite induction on the complexity of Borel sets. The library of this book has neither. Such theorems have only a statement. For others the statement needs definitions that the existing libraries lack, for example the translation of arithmetical sentences into the language of set theory (Chapter 27), or the conditional comprehension scheme of second-order arithmetic (Chapter 28). Such theorems have only a mathematical statement.
