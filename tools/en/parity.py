#!/usr/bin/env python3
"""Hold an English page to the Chinese page it translates.

  python3 tools/en/parity.py en/sec01.md [...]   the pages named (en/ may be left out)
  python3 tools/en/parity.py                      every page en/ has
  python3 tools/en/parity.py --quiet [...]        errors only

The page is cut into blocks (headings, the ::: lines of definitions, theorems, proofs and the
rest, paragraphs, list items, table rows, block quotations, code, figures) and the two
sequences must match block for block. For each pair it reports

  as errors
  - another kind of block, or another number of blocks (the first place is named);
  - a heading of another level; a first line other than the one docs/en/TITLES.en.tsv gives;
    a fixed heading other than docs/en/FORMS.en.tsv gives; a section number that changed;
  - a ::: line with another kind, id or option; a label, choice label or exercise title other
    than the fixed English of FORMS;
  - in a paragraph, list item, table row, quotation, caption or title: a formula, a
    cross-reference (Chapter 6, Section 0.3, Theorem 6.2, Part 4, appendix "..."), a code span
    or a link target that only one side has (a link to a page of the book's own site may
    point to the English edition's copy of it, under en/); a title of a work in italics, a phrase in
    quotation marks or a name in Latin letters that the Chinese has and the English lacks;
    a run-in label other than the fixed one; a term the Chinese defines in bold that is not
    bold in the English;
  - a table row with another number of cells; a fixed cell of the table of a section on
    formalization that is not the fixed English;
  - a code block whose code differs (a comment or a string may differ only where the
    Chinese one has Chinese in it);
  - a figure that is another figure, or the Chinese drawing where an English one exists, or
    a caption that does not open with its number;
  - a block quotation that does not carry the original-language paragraph word for word;

  as notes (printed, never fatal)
  - a formula or a reference used another number of times;
  - numbers that only one side has (the English may spell a small number out);
  - a figure shown in its Chinese drawing because figures/en/svg has no English one yet;
  - a bold run-in label FORMS does not fix.

The check serves the page: a note is answered with a reason, never by bending a sentence.
Exit status 1 when an error is reported.
"""
import collections, os, re, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from aoc_en import (BOOK, EN, HAN, CJK, ROOT, attrs, blocks, code_spans, en_heading_one, fmt_ref,
                    forms, formulas, links, prose, refs_en, refs_zh, terms, titles, without_refs)

F = forms()
TERMS = {t['zh']: t['en'] for t in terms()}
APP = {zh: en for f, (zh, en) in titles().items() if f.startswith('app')}
THEOREMLIKE = {'theorem', 'lemma', 'proposition', 'corollary'}
NUM = re.compile(r'(?<![\w.])\d+(?:\.\d+)*(?![\w])')
SITE = 'https://changkun.de/axiom-of-choice/'


def same_page(target):
    """A link to a page of the book's site as the Chinese edition writes it: the
    English edition's pages are under en/ there."""
    return SITE + target[len(SITE) + 3:] if target.startswith(SITE + 'en/') else target


def snippet(b):
    return re.sub(r'\s+', ' ', b.text)[:60] if b else '(nothing)'


def group(bs):
    """Consecutive paragraphs of a block quotation become one item."""
    out = []
    for b in bs:
        if b.kind == 'q' and out and out[-1][0] == 'quote':
            out[-1][1].append(b)
        elif b.kind == 'q':
            out.append(('quote', [b]))
        else:
            out.append((b.kind, b))
    return out


def lean_units(code):
    """A code block as code chunks and comment or string units; comments that follow one
    another with only white space between them form one unit."""
    out, buf, i, n = [], [], 0, len(code)

    def push(kind, text):
        if buf:
            out.append(('code', ''.join(buf)))
            buf.clear()
        if kind == 'comment' and len(out) >= 2 and out[-1][0] == 'code' and not out[-1][1].strip() and out[-2][0] == 'comment':
            out.pop()
            out[-1] = ('comment', out[-1][1] + '\n' + text)
        elif kind == 'comment' and out and out[-1][0] == 'comment':
            out[-1] = ('comment', out[-1][1] + '\n' + text)
        else:
            out.append((kind, text))
    while i < n:
        if code.startswith('--', i):
            j = code.find('\n', i)
            j = n if j < 0 else j
            push('comment', code[i:j])
            i = j
        elif code.startswith('/-', i):
            depth, j = 0, i
            while j < n:
                if code.startswith('/-', j):
                    depth, j = depth + 1, j + 2
                elif code.startswith('-/', j):
                    depth, j = depth - 1, j + 2
                    if depth == 0:
                        break
                else:
                    j += 1
            push('comment', code[i:j])
            i = j
        elif code[i] == '"':
            j = i + 1
            while j < n and code[j] != '"':
                j += 2 if code[j] == '\\' else 1
            push('string', code[i:j + 1])
            i = j + 1
        else:
            buf.append(code[i])
            i += 1
    if buf:
        out.append(('code', ''.join(buf)))
    return [(k, re.sub(r'\s+', ' ', t).strip() if k == 'code' else t) for k, t in out if k != 'code' or t.strip()]


class Page:
    def __init__(self, rel):
        self.rel = rel
        self.errors, self.notes = [], []

    def err(self, where, msg):
        self.errors.append(f'{where}: {msg}')

    def note(self, where, msg):
        self.notes.append(f'{where}: {msg}')


def latin_words(s):
    L = r'A-Za-z0-9_À-ÖØ-öø-ɏ'  # Latin letters only: \w would also take in the Chinese after G-
    return set(re.findall(r'(?<![\w$\\])[A-ZÀ-ÖØ-Þ][' + L + r'\'’.-]*[' + L + r']', prose(s)))


def inline(pg, where, zh, en):
    """What a paragraph, list item, table row, quotation, caption or title must carry over."""
    zf, ef = collections.Counter(formulas(zh)), collections.Counter(formulas(en))
    for k in zf.keys() - ef.keys():
        pg.err(where, f'formula only in the Chinese: ${k}$')
    for k in ef.keys() - zf.keys():
        pg.err(where, f'formula only in the English: ${k}$')
    moved = [f'${k}$ {ef[k]}/{zf[k]}' for k in zf.keys() & ef.keys() if zf[k] != ef[k]]
    if moved:
        pg.note(where, 'formulas used another number of times (English/Chinese): ' + ', '.join(moved[:6]))
    zr, er = refs_zh(zh, APP), refs_en(en)
    for k in sorted(zr.keys() - er.keys()):
        pg.err(where, f'reference only in the Chinese: {fmt_ref(k)}')
    for k in sorted(er.keys() - zr.keys()):
        pg.err(where, f'reference only in the English: {fmt_ref(k)}')
    moved = [f'{fmt_ref(k)} {er[k]}/{zr[k]}' for k in sorted(zr.keys() & er.keys()) if zr[k] != er[k]]
    if moved:
        pg.note(where, 'references used another number of times (English/Chinese): ' + ', '.join(moved))
    zc = {c for c in code_spans(zh) if not CJK.search(c)}
    ec = set(code_spans(en))
    for c in sorted(zc - ec):
        pg.err(where, f'code span only in the Chinese: `{c}`')
    for c in sorted(ec - zc - {c for c in code_spans(zh)}):
        if not any(CJK.search(z) for z in code_spans(zh)):
            pg.err(where, f'code span only in the English: `{c}`')
    zl, el = set(links(zh)), {same_page(t) for t in links(en)}
    for t in sorted(zl ^ el):
        pg.err(where, f'link target only in the {"Chinese" if t in zl else "English"}: {t}')
    ep = prose(en)
    for t in re.findall(r'(?<!\*)\*([^*\n]+)\*(?!\*)', prose(zh)):
        if not CJK.search(t) and t not in ep:
            pg.err(where, f'the italic *{t[:50]}* of the Chinese is not in the English')
    for t in re.findall(r'"([^"\n]+)"', prose(zh)):
        if not CJK.search(t) and re.search(r'[A-Za-z]', t) and t not in ep:
            pg.err(where, f'the quoted "{t[:50]}" of the Chinese is not in the English')
    for w in sorted(latin_words(zh)):
        stem = w[:-2] if len(w) >= 7 else w  # Diophantus, Diophantine
        if not re.search(r'(?<![\w])' + re.escape(stem), ep):
            pg.err(where, f'the name or word "{w}" of the Chinese is not in the English')
    m = re.match(r'\s*(?:[-*+]\s+|\d+\.\s+)?\*\*([^*\n]+)。\*\*', zh)
    if m:
        want = F['runin'].get(m.group(1))
        alt = [w for w in (want, F['runin-lean'].get(m.group(1))) if w]
        if want and not any(re.match(r'\s*(?:[-*+]\s+|\d+\.\s+)?\*\*' + re.escape(w) + r'\.\*\*', en) for w in alt):
            pg.err(where, f'the run-in label is **{want}.** (FORMS)')
        elif not want and not re.match(r'\s*(?:[-*+]\s+|\d+\.\s+)?\*\*[^*]+\*\*', en):
            pg.err(where, f'the Chinese opens with the run-in label **{m.group(1)}。**; the English opens with none')
        elif not want:
            pg.note(where, f'run-in label **{m.group(1)}。** is not in FORMS')
    bold = [b.lower() for b in re.findall(r'\*\*([^*\n]+)\*\*', en)]
    for zt, gloss in re.findall(r'\*\*([^*\n]+)\*\*（([A-Za-zÀ-ɏα-ωΑ-Ω][^）]*)）', zh):
        name = TERMS.get(zt, re.split(r'[，,；]', gloss)[0]).lower()
        words = [w for w in re.findall(r'[\w-]+', name) if w not in ('a', 'an', 'the', 'of')]
        stem = (words[0] if words else name)[:5]
        if not any(stem in b for b in bold):
            pg.err(where, f'{zt} is defined in bold in the Chinese; the English has no bold "{TERMS.get(zt, gloss)}"')
    zn = collections.Counter(NUM.findall(without_refs(zh, True)))
    en_n = collections.Counter(NUM.findall(without_refs(en, False)))
    a, b = sorted(zn.keys() - en_n.keys()), sorted(en_n.keys() - zn.keys())
    if a or b:
        pg.note(where, 'numbers only in the Chinese: ' + (', '.join(a) or 'none') + '; only in the English: ' + (', '.join(b) or 'none'))


def heading(pg, where, zb, eb, rel):
    zl, el = re.match(r'^(#+) ', zb.text), re.match(r'^(#+) ', eb.text)
    if len(zl.group(1)) != len(el.group(1)):
        pg.err(where, f'heading of level {len(el.group(1))}, the Chinese has level {len(zl.group(1))}')
        return
    zt, et = zb.text[len(zl.group(0)):].strip(), eb.text[len(el.group(0)):].strip()
    if len(zl.group(1)) == 1:
        want = en_heading_one(zb.text, rel[:-3])
        if want and eb.text.strip() != want:
            pg.err(where, f'the first line is "{want}" (docs/en/TITLES.en.tsv)')
        return
    fixed = F['heading'].get(zt)
    if fixed and et != fixed:
        pg.err(where, f'the heading is "{fixed}" (FORMS)')
    num = re.match(r'^(\d+(?:\.\d+)+)\s', zt)
    if num and not et.startswith(num.group(1) + ' '):
        pg.err(where, f'the heading starts with its number {num.group(1)}')
    if not fixed:
        inline(pg, where, re.sub(r'^\d+(?:\.\d+)+\s', '', zt), re.sub(r'^\d+(?:\.\d+)+\s', '', et))


def opener(pg, where, zb, eb):
    zc, zi, zk = attrs(zb.text)
    ec, ei, ek = attrs(eb.text)
    if zc != ec or zi != ei:
        pg.err(where, f'block {{.{" .".join(ec)}}}, the Chinese has {{.{" .".join(zc)}}}' + (f' #{zi}' if zi != ei else ''))
        return
    if set(zk) != set(ek):
        pg.err(where, f'options {sorted(ek)}, the Chinese has {sorted(zk)}')
    for k in zk.keys() & ek.keys():
        if k not in ('label', 'title') and zk[k] != ek[k]:
            pg.err(where, f'{k}="{ek[k]}", the Chinese has "{zk[k]}"')
    if 'label' in zk:
        m = re.match(r'^(\S+) (\S+)$', zk['label'])
        if zk['label'] in F['axiom']:
            want = F['axiom'][zk['label']]
        elif m and m.group(1) in F['label']:
            want = f"{F['label'][m.group(1)]} {m.group(2)}"
        else:
            want = None
        if want and ek.get('label') != want:
            pg.err(where, f'label="{want}"')
    if 'title' in zk and 'title' in ek:
        zt, et = zk['title'], ek['title']
        tag = re.search(r'〔[^〕]*〕$', zt)
        if tag:
            want = F['tag'].get(tag.group(0))
            if not et.endswith(' ' + want):
                pg.err(where, f'the title ends with " {want}" (FORMS)')
            zt, et = zt[:tag.start()], et[:-len(want)] if et.endswith(want) else et
        elif zc and zc[0] in THEOREMLIKE:
            pg.err(where, 'the Chinese title has no choice label')
        if zc and zc[0] == 'exercise':
            want = F['exercise'].get(zt)
            if want and et != want:
                pg.err(where, f'title="{want}" (FORMS)')
        else:
            inline(pg, where + ' title', zt, et)


def code(pg, where, zb, eb):
    zi, _, zc = zb.text.partition('\n')
    ei, _, ec = eb.text.partition('\n')
    if zi != ei:
        pg.err(where, f'code block ```{ei}, the Chinese has ```{zi}')
        return
    zu, eu = lean_units(zc), lean_units(ec)
    if [k for k, _ in zu] != [k for k, _ in eu]:
        pg.err(where, 'the code block has other code, comments or strings than the Chinese')
        return
    for i, ((k, a), (_, b)) in enumerate(zip(zu, eu)):
        if k == 'code' and a != b:
            pg.err(where, f'the code differs from the Chinese near: {a[:60]}')
            return
        if k != 'code' and a != b and not HAN.search(a):
            pg.err(where, f'a {k} without Chinese in it differs from the Chinese: {a[:60]}')
        if k != 'code' and CJK.search(b):
            pg.err(where, f'a {k} still has Chinese in it: {b[:60]}')


def figure(pg, where, zb, eb):
    zm = re.match(r'^!\[(.*)\]\(([^)]+)\)$', zb.text.strip())
    em = re.match(r'^!\[(.*)\]\(([^)]+)\)$', eb.text.strip())
    zname = re.search(r'([\w-]+)\.svg$', zm.group(2)).group(1)
    ename = re.search(r'([\w-]+)\.svg$', em.group(2))
    if not ename or ename.group(1) != zname:
        pg.err(where, f'the figure is {em.group(2)}, the Chinese shows {zname}')
        return
    english = os.path.exists(os.path.join(ROOT, 'figures', 'en', 'svg', zname + '.svg'))
    if em.group(2) == f'../figures/en/svg/{zname}.svg':
        if not english:
            pg.err(where, f'figures/en/svg/{zname}.svg does not exist: compile it (tools/en/figures.py) or show the Chinese drawing')
    elif em.group(2) == zm.group(2):
        if english:
            pg.err(where, f'figures/en/svg/{zname}.svg exists: embed ../figures/en/svg/{zname}.svg')
        else:
            pg.note(where, f'{zname} has no English drawing yet; the page shows the Chinese one')
    else:
        pg.err(where, f'the figure path is ../figures/en/svg/{zname}.svg (or the Chinese path while no English drawing exists)')
    num = re.match(r'^图 (\S+) ', zm.group(1))
    if num and not em.group(1).startswith(f'Figure {num.group(1)} '):
        pg.err(where, f'the caption opens with "Figure {num.group(1)} "')
    inline(pg, where + ' caption', re.sub(r'^图 \S+ ', '', zm.group(1)), re.sub(r'^Figure \S+ ', '', em.group(1)))


def quote(pg, where, zq, eq):
    zt, et = [b.text for b in zq], [b.text for b in eq]
    if len(et) not in (len(zt), len(zt) - 1):
        pg.err(where, f'the quotation has {len(et)} paragraphs, the Chinese {len(zt)} (an English original is given once, any other with its translation first)')
        return
    for o in zt[:-1]:
        if not HAN.search(o) and o not in et:
            pg.err(where, f'the original-language paragraph is not copied word for word: {o[:50]}')
    inline(pg, where + ' attribution', zt[-1], et[-1])
    if len(et) == len(zt):
        for a, b in zip(zt[:-1], et[:-1]):
            if HAN.search(a):
                inline(pg, where, a, b)


def table_row(pg, where, zb, eb, lean):
    zc = [c.strip() for c in zb.text.strip().strip('|').split('|')]
    ec = [c.strip() for c in eb.text.strip().strip('|').split('|')]
    if len(zc) != len(ec):
        pg.err(where, f'{len(ec)} cells, the Chinese row has {len(zc)}')
        return
    if zb.text.strip() in F['leanhead']:
        want = F['leanhead'][zb.text.strip()]
        if re.sub(r'\s+', ' ', eb.text.strip()) != want:
            pg.err(where, f'the header row is {want} (FORMS)')
        return
    for i, (a, b) in enumerate(zip(zc, ec), 1):
        if a in F['report'] and b != F['report'][a]:
            pg.err(where, f'cell {i} is "{F["report"][a]}" (FORMS)')
    inline(pg, where, zb.text, eb.text)


def check(rel):
    pg = Page(rel)
    zh = open(os.path.join(BOOK, rel), encoding='utf8').read()
    en = open(os.path.join(EN, rel), encoding='utf8').read()
    zs, es = group(blocks(zh)), group(blocks(en))
    n = min(len(zs), len(es))
    for i in range(n):
        if zs[i][0] != es[i][0]:
            n = i
            break
    if n < len(zs) or n < len(es):
        z = zs[n] if n < len(zs) else None
        e = es[n] if n < len(es) else None
        zb = z[1][0] if z and z[0] == 'quote' else (z[1] if z else None)
        eb = e[1][0] if e and e[0] == 'quote' else (e[1] if e else None)
        pg.err(f'en:{eb.line if eb else "end"}', f'the blocks part here: the English has {e[0] if e else "nothing"} «{snippet(eb)}», '
               f'the Chinese (book:{zb.line if zb else "end"}) has {z[0] if z else "nothing"} «{snippet(zb)}». Nothing after this is compared.')
    in_lean = False
    for (kind, z), (_, e) in zip(zs[:n], es[:n]):
        if kind == 'quote':
            quote(pg, f'en:{e[0].line}', z, e)
            continue
        where = f'en:{e.line}'
        if kind == 'h':
            heading(pg, where, z, e, rel)
        elif kind == 'open':
            opener(pg, where, z, e)
        elif kind == 'code':
            code(pg, where, z, e)
        elif kind == 'fig':
            figure(pg, where, z, e)
        elif kind == 'tr':
            table_row(pg, where, z, e, in_lean)
        elif kind in ('p', 'li'):
            inline(pg, where, z.text, e.text)
    return pg


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    quiet = '--quiet' in sys.argv
    rels = [re.sub(r'^(?:en|book)/', '', a if a.endswith('.md') else a + '.md') for a in args] or sorted(f for f in os.listdir(EN) if f.endswith('.md') and f != 'README.md')
    bad = 0
    for rel in rels:
        if not os.path.exists(os.path.join(EN, rel)):
            print(f'en/{rel}: not translated')
            bad += 1
            continue
        if rel == 'app07.md':
            # generated from the register by tools/en/app07.py: an English glossary, not a translation
            r = subprocess.run([sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'app07.py'), '--check'],
                               capture_output=True, text=True)
            bad += r.returncode != 0
            print(f'en/{rel}: {r.stdout.strip()}')
            continue
        pg = check(rel)
        bad += bool(pg.errors)
        print(f'en/{rel}: {len(pg.errors)} error(s), {len(pg.notes)} note(s)')
        for e in pg.errors:
            print(f'  error: {e}')
        if not quiet:
            for x in pg.notes:
                print(f'  note:  {x}')
    print(f'parity: {len(rels)} page(s), {bad} with errors')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
