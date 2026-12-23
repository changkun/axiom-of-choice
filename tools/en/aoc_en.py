"""What the tools of the English edition share: paths, the fixed words, the unit titles,
and a reader that cuts a page of the book into blocks.

The Chinese pages are book/<file>.md, the English pages en/<file>.md (docs/en/STYLE.md).
The fixed words are docs/en/FORMS.en.tsv, the unit titles docs/en/TITLES.en.tsv.
"""
import collections, os, re, tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
BOOK = os.path.join(ROOT, 'book')
EN = os.path.join(ROOT, 'en')
DOCS = os.path.join(ROOT, 'docs', 'en')

CJK = re.compile(r'[\u2e80-\u9fff\u3000-\u303f\uff00-\uffef\u3400-\u4dbf\uf900-\ufaff]')
HAN = re.compile(r'[\u4e00-\u9fff]')
CN_DIGIT = {c: i for i, c in enumerate('零一二三四五六七八九')}


def cn_number(s):
    """一 to 九十九 (and 零) as an int."""
    if s == '零':
        return 0
    if '十' in s:
        a, _, b = s.partition('十')
        return (CN_DIGIT[a] if a else 1) * 10 + (CN_DIGIT[b] if b else 0)
    return CN_DIGIT[s]


def read_tsv(name):
    rows = []
    for line in open(os.path.join(DOCS, name), encoding='utf8'):
        line = line.rstrip('\n')
        if not line or line.startswith('#'):
            continue
        rows.append(line.split('\t'))
    return rows


def forms():
    """{kind: {zh: en}} from FORMS.en.tsv."""
    out = collections.defaultdict(dict)
    for cells in read_tsv('FORMS.en.tsv'):
        out[cells[0]][cells[1]] = cells[2]
    return out


def titles():
    """{file: (zh title, en title)} from TITLES.en.tsv."""
    return {c[0]: (c[1], c[2]) for c in read_tsv('TITLES.en.tsv')}


def units():
    return tomllib.load(open(os.path.join(BOOK, 'units.toml'), 'rb'))['unit']


def terms():
    return tomllib.load(open(os.path.join(BOOK, 'terms.toml'), 'rb')).get('term', [])


def notation():
    return tomllib.load(open(os.path.join(BOOK, 'notation.toml'), 'rb')).get('notation', [])


def pages():
    """The page files in reading order, as book.config.ts lists them."""
    cfg = open(os.path.join(ROOT, 'book.config.ts'), encoding='utf8').read()
    m = re.search(r'\bpages:\s*\[(.*?)\]', cfg, re.S)
    return [p[:-3] for p in re.findall(r'"([\w-]+\.md)"', m.group(1))]


def en_heading_one(zh_line, file):
    """The English first line a page must have, from its Chinese first line and the title
    table, or None when the Chinese line has a form the tools do not know."""
    t = titles().get(file)
    m = re.match(r'^# (?:第 ([\d.]+) ([章节])|第([零一二三四五六七八九十]+)部分|附录([一二三四五六七八九十]+)) ', zh_line)
    if not t or not m:
        return None
    if m.group(1):
        prefix = ('Chapter ' if m.group(2) == '章' else 'Section ') + m.group(1)
    elif m.group(3):
        prefix = f'Part {cn_number(m.group(3))}'
    else:
        prefix = f'Appendix {cn_number(m.group(4))}'
    return f'# {prefix}: {t[1]}'


# ---- blocks -----------------------------------------------------------------------------

Block = collections.namedtuple('Block', 'kind text line head')
# kind: h (heading), open (a ::: line with a class), close (a bare :::), p (paragraph),
# li (list item), tr (table row, the separator row left out), q (one paragraph of a
# block quotation), code (fenced code, text is the info line and the lines), fig (an image
# alone on its line)


def blocks(text):
    out, buf, buf_kind, buf_line, head = [], [], None, 0, ''
    fence, code, code_line, info = None, [], 0, ''
    in_math = False

    def flush():
        nonlocal buf, buf_kind
        if buf:
            out.append(Block(buf_kind, '\n'.join(buf), buf_line, head))
        buf, buf_kind = [], None

    for i, line in enumerate(text.split('\n'), 1):
        if fence is not None:
            if line.strip() == fence:
                out.append(Block('code', info + '\n' + '\n'.join(code), code_line, head))
                fence = None
            else:
                code.append(line)
            continue
        if in_math:
            buf.append(line)
            if line.strip().endswith('$$'):
                in_math = False
            continue
        m = re.match(r'^(`{3,}|~{3,})(.*)$', line)
        if m:
            flush()
            fence, code, code_line, info = m.group(1), [], i, m.group(2).strip()
            continue
        s = line.strip()
        if not s:
            if buf_kind == 'q':
                pass
            flush()
            continue
        if re.match(r'^#{1,6} ', line):
            flush()
            head = line
            out.append(Block('h', line, i, head))
            continue
        if re.match(r'^:{3,}', s):
            flush()
            out.append(Block('open' if s.strip(':').strip() else 'close', s, i, head))
            continue
        if s.startswith('>'):
            inner = re.sub(r'^>\s?', '', s)
            if buf_kind != 'q':
                flush()
            if not inner.strip():
                flush()
                continue
            if buf_kind is None:
                buf_kind, buf_line = 'q', i
            buf.append(inner)
            continue
        if s.startswith('|'):
            flush()
            if not re.match(r'^\|[\s:|-]+\|$', s):
                out.append(Block('tr', s, i, head))
            continue
        if re.match(r'^!\[.*\]\([^)]+\)$', s):
            flush()
            out.append(Block('fig', s, i, head))
            continue
        if re.match(r'^(?:[-*+]|\d+[.)])\s+\S', s) and not line.startswith('  '):
            flush()
            buf_kind, buf_line = 'li', i
            buf.append(line)
            continue
        if buf_kind is None:
            buf_kind, buf_line = 'p', i
        buf.append(line)
        if s.startswith('$$') and not (len(s) > 2 and s.endswith('$$')):
            in_math = True
    flush()
    return out


def attrs(open_line):
    """The class and the key="value" pairs of a ::: line."""
    body = re.sub(r'^:+\s*', '', open_line).strip()
    body = body[1:-1] if body.startswith('{') and body.endswith('}') else body
    kv = dict(re.findall(r'([\w-]+)="([^"]*)"', body))
    rest = re.sub(r'[\w-]+="[^"]*"', '', body)
    classes = re.findall(r'\.([\w-]+)', rest)
    ids = re.findall(r'#([\w:.-]+)', rest)
    return classes, ids, kv


# ---- what a block says --------------------------------------------------------------------

def strip_code_spans(s):
    return re.sub(r'`[^`\n]*`', ' ', s)


def code_spans(s):
    return re.findall(r'`([^`\n]*)`', s)


def formulas(s):
    """The formulas of a block, with spaces and the words inside \\text{...} removed."""
    s = strip_code_spans(s).replace('\\$', '')
    found = []

    def norm(f):
        f = re.sub(r'\\(?:text|textrm|mbox|textit|textbf)\s*\{[^{}]*\}', r'\\text{}', f)
        f = f.replace(r'\text{}\allowbreak\text{}', r'\text{}')  # words with a place to break a line
        return re.sub(r'\s+', '', CJK.sub('', f))

    def take(m):
        found.append(norm(m.group(1)))
        return ' '
    s = re.sub(r'\$\$(.+?)\$\$', take, s, flags=re.S)
    re.sub(r'(?<![\\$])\$(?!\$)([^$\n]+?)\$(?!\$)', take, s)
    return found


def prose(s):
    """A block without its formulas, code spans and link targets: the words."""
    s = strip_code_spans(s)
    s = re.sub(r'\$\$.+?\$\$', ' ', s, flags=re.S)
    s = re.sub(r'(?<![\\$])\$(?!\$)[^$\n]+?\$(?!\$)', ' ', s)
    s = re.sub(r'\]\([^)]*\)', '] ', s)
    return s


def links(s):
    return re.findall(r'(?<!!)\[[^\]]*\]\(([^)\s]+)\)', strip_code_spans(s))


N = r'[A]?\d+(?:\.\d+)*'
ZH_LABEL = r'(定理|引理|命题|推论|定义|例|图|习题)'
KIND_OF = {'定理': 'thm', '引理': 'lem', '命题': 'prop', '推论': 'cor', '定义': 'def', '例': 'ex',
           '图': 'fig', '习题': 'exr', '章': 'ch', '节': 'sec'}
EN_KIND = {'theorem': 'thm', 'lemma': 'lem', 'proposition': 'prop', 'corollary': 'cor',
           'definition': 'def', 'example': 'ex', 'figure': 'fig', 'exercise': 'exr',
           'chapter': 'ch', 'section': 'sec', 'part': 'part', 'corollaries': 'cor'}


def _dotted(kind, num):
    # A theorem, a figure or an exercise is numbered within its unit (6.2, 0.1.1, A1.1);
    # an undotted "Theorem 2" is a cited work's and is left out on both sides.
    return kind in ('ch', 'sec', 'part') or '.' in num


ZH_CHSEC = re.compile(r'第\s*(' + N + r'(?:\s*[、和与及或至到]\s*(?:第\s*)?' + N + r')*)\s*(章|节)')
ZH_SUBSEC = re.compile(r'(?<![\d.])(\d+\.\d+(?:\.\d+)*(?:\s*[、和与及或至到]\s*\d+\.\d+(?:\.\d+)*)*)\s*节')
ZH_PART = re.compile(r'第([零一二三四五六七八九十]+(?:[、和与及或至到]第?[零一二三四五六七八九十]+)*)部分')
ZH_ITEM = re.compile(ZH_LABEL + r'\s*(' + N + r'(?:\s*第[^条，。]{0,12}条)?(?:\s*[、和与及或至到]\s*' + N + r'(?![\d.]*\s*[节章])(?:\s*第[^条，。]{0,12}条)?)*)(?![\d.])')
# 566 节 of a cited work (Fremlin's sections have three digits; no 第, no dot)
ZH_BIGSEC = re.compile(r'(?<![\d.、至到和与及或第])(?<!第 )(\d{3,})\s*节')
ZH_APP = re.compile(r'附录\s*"([^"\n]+)"')
# A cited work's chapter or section in Chinese numerals (《...》第十二章); the English writes it
# with Arabic numerals in lower case (chapter 12).
ZH_CNCHSEC = re.compile(r'第([一二三四五六七八九十]+)\s*(章|节)')
ORDINAL = ['zeroth', 'first', 'second', 'third', 'fourth', 'fifth', 'sixth', 'seventh', 'eighth', 'ninth', 'tenth']
# "the first part" of a table or of a cited work, where the Chinese has 第一部分.
EN_ORDPART = re.compile(r'\b(' + '|'.join(ORDINAL) + r')\s+part\b', re.I)
# "Chapters 2, 6, and 7", "Sections 0.1 to 0.6"; a comma alone does not continue a list
# ("in Chapter 6, 10 statements" names one chapter).
NI = N + r'(?:\(\d+\))?'  # an item: 16.5(2)
IT = NI + r'(?:\s+to\s+' + NI + r')?'  # an item or a range: 23.5 to 23.8
EN_ITEM = re.compile(r'\b(' + '|'.join(EN_KIND) + r')s?\s+(' + IT + r'(?:(?:\s*,\s*' + IT + r')*,?\s+(?:and|or|to)\s+' + IT + r'|(?:\s*[、和与及或至到]\s*' + N + r'(?![\d.]*\s*[节章]))+|(?:\s*,\s*\d+\.\d+(?:\.\d+)*)+)?)(?![A-Za-z0-9_]|\.[\dA-Za-z])', re.I)
EN_APP = re.compile(r'\bappendix\s+"([^"\n]+)"', re.I)


def refs_zh(s, app_titles):
    """The cross-references of a Chinese block: (kind, number) pairs, ('app', English title)
    for an appendix named by its title, and the items of cited works the Chinese already
    writes in English (Theorem 5.15), which the English page copies."""
    p = prose(s)
    out = collections.Counter()
    for m in ZH_CHSEC.finditer(p):
        for n in re.findall(N, m.group(1)):
            out[(KIND_OF[m.group(2)], n)] += 1
    # an item list read above (命题 36.1、36.2 和 36.3 节) is blanked first, so only 36.3 is a section
    q = p
    for rx in (ZH_ITEM, EN_ITEM):  # 定理 36.1、36.2 和 36.3 节; a cited work's Theorem 1.2、1.1 节
        q = rx.sub(lambda t: ' ' * len(t.group(0)) if re.search(r'[节章]', q[t.end():t.end() + 12]) else t.group(0), q)
    for m in ZH_SUBSEC.finditer(q):
        if re.search(r'第\s*$', q[:m.start(1)]):
            continue  # 第 0.3 节, or 第 2.6 节 of a cited work: counted above
        ns = re.findall(r'\d+\.\d+(?:\.\d+)*', m.group(1))
        if re.search(ZH_LABEL + r'\s*$', q[:m.start(1)]):
            ns = ns[1:]  # 定理 0.5.9 和 3.5 节: the first number is the theorem's
        for n in ns:
            out[('sec', n)] += 1
    for m in ZH_BIGSEC.finditer(p):
        out[('sec', m.group(1))] += 1
    for m in ZH_PART.finditer(p):
        for n in re.findall(r'[零一二三四五六七八九十]+', m.group(1)):
            out[('part', str(cn_number(n)))] += 1
    for m in ZH_CNCHSEC.finditer(p):
        out[(KIND_OF[m.group(2)], str(cn_number(m.group(1))))] += 1
    for m in ZH_ITEM.finditer(p):
        k = KIND_OF[m.group(1)]
        for n in re.findall(N, m.group(2)):  # 定理 0.5.1、0.5.2 and 定理 0.5.1 和 0.5.2 name two
            if _dotted(k, n):
                out[(k, n)] += 1
    for m in ZH_APP.finditer(p):
        t = m.group(1)  # this book's appendix by its title, or a cited work's in its own words
        out[('app', app_titles.get(t, t if not CJK.search(t) else '?' + t))] += 1
    out.update(refs_en(s, latin_only=True))
    return out


def refs_en(s, latin_only=False):
    p = prose(s)
    out = collections.Counter()
    for m in EN_ITEM.finditer(p):
        k = EN_KIND[m.group(1).lower()]
        if k == 'part' and m.group(1).islower():
            continue  # part 5 of a cited work (第 5 部分); this book's own is Part 5 (第五部分)
        for n in re.findall(N, m.group(2)):
            if _dotted(k, n):
                out[(k, n)] += 1
    if not latin_only:
        for m in EN_APP.finditer(p):
            out[('app', m.group(1))] += 1
        for m in EN_ORDPART.finditer(p):
            out[('part', str(ORDINAL.index(m.group(1).lower())))] += 1
    return out


def without_refs(s, zh):
    """The words of a block with its cross-references taken out, for counting numbers."""
    p = prose(s)
    for rx in ([ZH_CHSEC, ZH_SUBSEC, ZH_BIGSEC, ZH_PART, ZH_CNCHSEC, ZH_ITEM, ZH_APP] if zh else [EN_ORDPART]) + [EN_ITEM, EN_APP]:
        # an item inside a reference (16.5 第 2 条, 16.5(2)) is a number of the text: keep it
        p = rx.sub(lambda m: ' ' + ' '.join(re.findall(r'第[^条，。]{0,12}条|\(\d+\)', m.group(0))) + ' ', p)
    return p


def fmt_ref(k):
    kind, n = k
    names = {v: key for key, v in EN_KIND.items()}
    if kind == 'app':
        return f'appendix "{n}"'
    return f'{names.get(kind, kind).capitalize()} {n}'
