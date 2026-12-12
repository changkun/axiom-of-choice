# The English edition: style

The book 《选择公理：等价命题、推论与独立性》 is written in Chinese (`book/`). Its English edition,
*The Axiom of Choice: Equivalents, Consequences, and Independence* (`en/`), is the same book,
page for page, for a reader who reads English and no Chinese. This file says how the English is
written, and section 12 how a page is checked. The house rules of the
Chinese book (`AGENTS.md`, in Chinese) bind the English wherever they are not about the Chinese
language; this file says how they read in English.

## 1. What a translated page is

- **The same page.** Same file name (`en/ch06.md` for `book/ch06.md`), the same headings in the
  same order, the same blocks (definitions, theorems, examples, proofs, exercises), the same
  paragraphs, list items, table rows, figures, formulas, Lean code, cross-references and named
  works, paragraph for paragraph. A reader who holds the two pages side by side finds the same
  thought in the same paragraph.
- **The English follows the Chinese.** A sentence never gains a claim, a qualification, an
  example, a name, a date or a reference the Chinese does not have, and never loses one. A
  hedge keeps its strength: 可能 is "may", 一般 "in general", 通常 "usually", 大致 "roughly";
  a condition stays in the sentence it limits. Where the Chinese says 不必 ("need not"), the
  English does not say "cannot".
- **Written, not transposed.** The sentences are those of a careful English textbook of
  mathematics. Inside a paragraph, sentences may be split, merged or reordered when English
  needs it; the paragraph is the unit that corresponds.
- **Not a second check of the mathematics.** The English translates the Chinese as it stands.
  A passage of the Chinese that looks wrong is corrected on the Chinese page, and the English
  page follows the correction.

## 2. Voice and register

- The reader is the Chinese book's reader: someone meeting the subject for the first time, who
  is told what each definition and theorem is for. Keep the openings concrete, as the Chinese
  has them.
- Plain declarative sentences. Present tense for mathematics, past tense for history ("Gödel
  proved the completeness theorem in his dissertation of 1929").
- **Impersonal, as the Chinese is.** No "we" or "our" where the Chinese has no 我们; write
  "By (O2), $x<x$", "The proof uses no choice", "It follows that". "This book" for 本书; "the
  reader" for 读者. `tools/en/check_text.py` lists every "we", to be held against the Chinese.
- No words of emphasis or verdict the Chinese lacks: no "clearly", "obviously", "of course",
  "interestingly", "notably", "simply", "indeed", "elegant", "powerful". Where the Chinese has
  显然 or 当然, the English may say "clearly" or "of course".
- American spelling (behavior, generalize, modeling, labeled, center).
- A sentence over about 35 words is split, unless it is a statement whose conditions belong
  together. A sentence may start with a formula where the Chinese does; where that reads badly,
  name the object first ("The theory $T$ proves ...").
- A sentence whose word order is still Chinese is rebuilt: a long subject before a late verb, a
  condition hung at the end, an opening "What ... is ...".
- "It", "this" or "they" whose noun is two sentences back, or could be either of two nouns,
  gives way to the noun.
- Modal words keep their strength: "can" for 可以, "must" only for 必须, "need not" for 不必,
  "in general" for 一般.
- The vocabulary of statements and proofs:

  | Chinese | English |
  | --- | --- |
  | 设 ……，则 …… | Let ... . Then ... (in a hypothesis: "Suppose that") |
  | 如果 ……，那么 …… | If ..., then ... |
  | 当且仅当 | if and only if (never "iff") |
  | 存在 / 有 | there is, there exists |
  | 对每个 / 对任意 | for every / for each (choose by rhythm, the same in one statement) |
  | 恰有一个 | exactly one |
  | 称为 / 叫作 | is called (with the term in bold where the Chinese bolds it) |
  | 记作 | is written, is denoted |
  | 特别地 | In particular |
  | 即 / 也就是 | that is |
  | 所以 / 因此 / 于是 | so, therefore, hence (not "thus" three times in a paragraph) |
  | 由定理 0.1.1 | by Theorem 0.1.1 |
  | 不妨设 | we may assume (the one place "we" is idiomatic; only where the Chinese has it) |
  | 矛盾 | a contradiction |
  | 成立 / 不成立 (of a sentence in a structure) | holds / does not hold |
  | 可证 | provable |
  | 选取 | selection, choice (选择 in the name of a principle is "choice") |

## 3. Terms

- The English of a term is the register's (`book/terms.toml`, through `docs/en/GLOSSARY.en.md`):
  look it up with `grep -n "| 术语 |" docs/en/GLOSSARY.en.md`. Use it every time, changing only
  number and inflection. Where the glossary's third column gives a prose form, use that.
- **A term's definition.** The Chinese writes `**一阶逻辑**（first-order logic）`. The English
  writes `**first-order logic**`: the bold term, no parenthesis. Bold only where the Chinese
  bolds. A term the Chinese bolds as a verb or an adjective while the register names the noun
  (满足, satisfaction) is bolded in the form the sentence needs (**satisfies**).
- A term the register lacks: take, in this order, the English the Chinese gives in parentheses,
  the term of the source the bibliographic note names, the standard textbook word (Jech, Kunen,
  Halbeisen, Herrlich). Use it the same way on the whole page.
- One name for one thing on a page. English has synonyms where the Chinese used one word; do
  not alternate them ("selection" and "choice", "set" and "collection") for the same thing.
- Names of people stay in Latin letters as the Chinese writes them (Mal'cev, Gödel, Cantor–
  Bernstein); a possessive is "Gödel's".
- The two schemas of ZF: the register names them "axiom schema of separation" and "axiom
  schema of replacement". A unit uses that name where it states or first names the schema;
  running text after that may say "the separation schema" and "the replacement schema". Both
  forms are the same term.

## 4. The fixed words

`docs/en/FORMS.en.tsv` fixes them; `tools/en/parity.py` holds the page to it.

- **Block labels** keep their number: `label="定理 0.1.1"` is `label="Theorem 0.1.1"`; likewise
  Lemma, Proposition, Corollary, Definition, Example, Exercise. The two axiom blocks are
  `label="Axiom of choice"` and `label="Axiom of determinacy"`.
- **Choice labels.** Every theorem, lemma, proposition and corollary has exactly one at the end
  of its title, after a space: [ZF], [countable choice], [dependent choice], [ultrafilter lemma],
  [axiom of choice], and [axiom of choice · equivalent] for a statement equivalent to the
  axiom of choice. `title="可靠性定理〔ZF〕"` is `title="Soundness theorem [ZF]"`. In running
  text the labels are written the same way ("the label [ZF] means ...").
- **Titles of blocks** are in sentence case: "Soundness theorem", "Completeness theorem,
  countable language", "Zorn's lemma". Inside `title="..."` a quotation takes single marks.
- **Exercises** are titled Conceptual, Proof, or Lean.
- **Run-in labels** open their paragraph in bold with the period inside: **Proof idea.**,
  **Converse.**, **Proof.**, and the labels of the sections on formalization and of the
  appendices that FORMS lists. A run-in label FORMS lacks is translated in the words of its
  passage; `parity.py` notes it.
- **Headings.** The first line is `# Chapter 6: <title>`, `# Section 0.1: <title>`,
  `# Part 0: <title>`, `# Appendix 8: <title>`, with the number the Chinese first line has and the
  title of `docs/en/TITLES.en.tsv`, in title case. The level-2 headings of a chapter are fixed:
  Introduction, Main text, Lean formalization, Historical notes, Summary, Exercises,
  Bibliographic notes (also the last heading of the sections of Part 0). Every other heading is
  in sentence case and keeps its number: `### 6.1 Three tools brought from Chapter 5`.

## 5. Cross-references and numbers

This book writes its references by hand; there is no `@` syntax. Write the English form at the
same place, in the same paragraph:

| Chinese | English |
| --- | --- |
| 第 6 章 | Chapter 6 |
| 第 0.3 节 (a section of Part 0) | Section 0.3 |
| 6.3 节 (a section of a chapter) | Section 6.3 |
| 第 2 章 2.4 节 | Chapter 2, Section 2.4 |
| 第四部分, 第零部分 | Part 4, Part 0 (Arabic numerals: there is a Part 0) |
| 定理 6.2, 引理, 命题, 推论, 定义, 例, 习题, 图 0.1.1 | Theorem 6.2, Lemma, Proposition, Corollary, Definition, Example, Exercise, Figure 0.1.1 |
| 第 2、6、7 章 | Chapters 2, 6, and 7 |
| 第 0.1 节至第 0.6 节, 第三部分至第九部分 | Sections 0.1 to 0.6, Parts 3 to 9 |
| 定理 20.6 至定理 20.9 | Theorems 20.6 to 20.9 |
| 定理 0.1.6 第 2 条 | item 2 of Theorem 0.1.6 (in a table cell: Theorem 0.1.6(2)) |
| 附录"记号表" | the appendix "Table of Notation" (the English title, from TITLES) |
| 第 1 章的"Lean 形式化"一节 | the section "Lean formalization" of Chapter 1 |

- Capitals mark this book's own chapters, sections, parts, theorems and figures. A cited work's
  chapter or section that the Chinese writes as 第 6 章 or 第 2.6 节 is written in lower case:
  "chapter 6 of Zach's book", "section 2.6 of the lecture notes". What the Chinese already gives
  in the work's own words (Theorem 5.15, Lemma 11.3, Chapter II §1) is copied as printed. A cited
  work's chapter in Chinese numerals (第十二章) has Arabic numerals in English ("chapter 12");
  第一部分 of a cited work or of a table is "the first part". 第 516 页 is "p. 516".
- A reference the Chinese has is never dropped, and none is added.
- **Numbers.** Arabic numerals where the Chinese writes them, with the same precision. A small
  count the Chinese writes in Chinese numerals (三条, 两个) is a word ("three rules"). Years: 1929
  年 is "1929"; 20 世纪 60 年代 is "the 1960s"; 1874 至 1902 is "1874 to 1902". A range the
  Chinese writes with an en dash keeps it (323–336).
- **Links.** A link keeps its target. A link to a page of the book's own site that both
  editions have (the animated explainer page) points to the English edition's copy, under
  `en/`.

## 6. Formulas and code

- **Formulas are copied byte for byte**, inline and displayed, with the punctuation inside them.
  Only Chinese words inside `\text{...}` are translated. A formula may move inside its paragraph,
  never to another one, and is never added or dropped.
- Punctuation after an inline formula goes outside it, as in the Chinese: `$x\in y$.`
- **Lean code is copied byte for byte.** A comment or a doc comment written in Chinese becomes
  an English comment in the same place (`/-- 定理 0.1.1：…… -/` becomes `/-- Theorem 0.1.1: ... -/`);
  a comment without Chinese, `#guard_msgs` output included, stays as it is. Lean names in
  backticks are copied, also inside prose.
- **Links** keep their targets (`../lean/AC/Sec01.lean`); their text is translated where it is
  prose.

## 7. The sections on formalization

- The heading is "Lean formalization". The axiom report (公理报告) is "the axiom report"; Lean's
  command is `#print axioms`.
- The table keeps its rows. Its header is `| Text | Lean declaration | File | Axiom report |`;
  the fixed cells are "no axioms" (不依赖任何公理), "has `Classical.choice`"
  (含 `Classical.choice`), "no Lean proof yet" (尚无 Lean 形式化证明), "no Lean statement"
  (只有数学陈述), "none" (无). A list of axiom names in backticks is copied, with ", " between
  the names. The first column names the theorem as in §5, an item as `Theorem 0.1.6(2)`, a
  converse (定理 1.3 反方向) as `Theorem 1.3, converse`, one item implying another
  (定理 2.6 第 1 条推出第 2 条) as `Theorem 2.6(1) implies (2)`, two items implying each other
  (定理 5.17 第 1、2 条互推) as `Theorem 5.17(1) and (2) are equivalent`, a sentence of a
  theorem (定理 7.17 第一句) as `Theorem 7.17, first sentence`, a half (命题 12.1 前半) as
  `Proposition 12.1, first half`, a result drawn from another (推论 19.2 后一半由定理 19.3 第 2 条推出)
  as `Corollary 19.2, second half, from Theorem 19.3(2)`, the row's own result first: words, no
  arrows. The
  first and last columns do not wrap and the table must fit the column of a wide screen, so
  the cells stay this short.
- The run-in label **证明。** of a section on formalization introduces a paragraph about which
  proofs follow the text, not a proof: it is **Proofs.** there (FORMS, kind `runin-lean`).
- "尚无 Lean 形式化证明" in prose is "no formal proof in Lean yet"; 形式化 (the activity) is
  "formalization", 形式化证明 "formal proof".

## 8. Figures and captions

- A figure is embedded as the Chinese page embeds it, with the English drawing:
  `![Figure 0.1.1 <caption>](../figures/en/svg/sec01-parse-tree.svg)`. Where no English drawing
  exists yet, the page embeds the Chinese one (`../figures/svg/...`) and `parity.py` notes it.
- The caption opens with "Figure 0.1.1 " and is plain text, at least one full sentence, without
  formulas; letters with subscripts stay as the Chinese writes them (x₀, x₁).
- **A caption or a sentence that names something drawn in the figure uses the English words of
  the drawing** (`figures/en/strings.tsv`): if the figure says "bound" and "free", so does the
  caption. Colors are named as the Chinese names them: 朱红色 vermilion, 青色 teal, 灰色 gray.

## 9. Quotations, works and the bibliographic notes

- **A part's opening quotation.** The Chinese gives its translation, then the original, then the
  author, work and year. If the original is English, the English page quotes it once and the
  block has the original and the attribution. Otherwise the English page gives an English
  translation made from the original (the Chinese is the book's own translation, so is the
  English; it credits no translator), then the original word for word. The attribution:
  `Richard Dedekind, *Was sind und was sollen die Zahlen?* (1888)`.
- The line `引文出处：` is `Source of the quotation:`; the bibliographic data are copied, the
  Chinese words around them translated ("the first sentence of the preface (Vorwort) to the first
  edition"; 据 …… 扫描本 "from the scan of ... at ...").
- A title in italics or in quotation marks is copied as the Chinese gives it (*Sets, Logic,
  Computation*, "Syntax of First-Order Logic"). A quotation the Chinese gives in Chinese from a
  source in another language is given in English: the source's own words where the source is
  English and the passage can be read, otherwise a translation from the original.
- 等 after a list of authors is "et al.", after a list of people "and others".
- Edition and date details: 2025 年秋季版 "Fall 2025 edition", 2026 年 6 月稿 "draft of June
  2026", 作者主页上 "on the author's web page".

## 10. Punctuation and type

- ASCII punctuation only: no Chinese characters, no full-width punctuation, no curly quotation
  marks. Double quotation marks, single inside double; a period or comma goes outside the closing
  mark unless it belongs to the quoted words.
- **No dashes as punctuation** (the Chinese book uses none): a comma, a colon, parentheses or two
  sentences. The en dash stays where the Chinese has one, in names (Cantor–Bernstein) and ranges.
- The Oxford comma; 、 in a list is a comma; （） are ( ); …… in prose is "..."; a title in italics and a
  quotation copied from the Chinese page keep their own typography (*One, Two, Three … Infinity*).
- One space between words, none before , ; : ? . or inside parentheses.

## 11. Passages about the Chinese wording

Where the Chinese speaks about its own words (how a term is rendered in Chinese, why two Chinese
words differ), an English reader needs what the passage says about the mathematics, not about the
Chinese. Keep the paragraph and write what the English reader needs. Decided cases:

| Where | In English |
| --- | --- |
| `site/index.md`: 与选择公理等价的命题另加"等价"二字 | "also carries the word "equivalent"" |
| `ch18`: the run-in label **"脱殊"这个词。** | **The word "generic".**; the paragraph says that the chapter's terms "generic" and "forcing" come from Cohen's two words |
| `app07`, the Chinese–English glossary | not translated: `tools/en/app07.py` writes an English glossary from the register (English name, place of definition), since the English edition shows no Chinese |

## 12. Checks

An English page is checked against its Chinese page and on its own:

```bash
python3 tools/en/parity.py ch06            # the page en/ch06.md against book/ch06.md
python3 tools/en/check_text.py en/ch06.md  # the English text
```

- `parity.py` reports no error. A note (a number on one side only, a formula used another
  number of times, a run-in label FORMS lacks) is read against the Chinese; it is answered by a
  reason, never by bending a sentence.
- `check_text.py` reports no error. A warning (a "we", a word of emphasis) is read against the
  Chinese, and the word is kept only where the Chinese says it.
- The English page changes only `en/`. The fixed words, the titles, the English of the terms
  and the words of the drawings come from their tables (`docs/en/FORMS.en.tsv`,
  `docs/en/TITLES.en.tsv`, `docs/en/TERMS.en.tsv` with `book/terms.toml`,
  `figures/en/strings.tsv`); a change to one of them is made in its table, and a passage of the
  Chinese that looks wrong is corrected on the Chinese page.
