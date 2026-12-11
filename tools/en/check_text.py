#!/usr/bin/env python3
"""The English text of a page: what a reader of English would notice.

  python3 tools/en/check_text.py en/sec01.md [...]              the page sources
  python3 tools/en/check_text.py --site DIR en/sec01.md [...]   and the built pages DIR/en/*.html

Errors (each one is a fault of the page):
  - a Chinese character or full-width punctuation anywhere, code comments and captions
    included (a page in CJK_PAGES is exempt; the set is empty);
  - a dash used as punctuation (an em dash, a spaced en dash, a double hyphen in prose);
    an en dash stays in names and ranges (Cantor–Bernstein, 323–336);
  - curly quotation marks or apostrophes, the ellipsis character: the book's English is
    ASCII punctuation, "...", 's;
  - a space before , ; : ? . or inside parentheses, two spaces in prose, no space after , ;
  - an exclamation mark in prose;
  - British spelling (colour, behaviour, centre, analyse, -ise verbs, modelling, labelled);
  - a block label that is not "<Word> <number>" with a word of docs/en/FORMS.en.tsv; a title
    of a theorem, lemma, proposition or corollary that does not end in one choice label;
  - a term in bold followed by itself in parentheses, the trace of a Chinese gloss.
Warnings (read each against the Chinese; keep what the Chinese says):
  - a word of emphasis (clearly, obviously, of course, interestingly, notably, ...): keep it
    only where the Chinese has 显然, 当然 or the like;
  - "we", "our", "us": the Chinese text is impersonal and says 我们 in a few places only.
With --site, in the built English pages: Chinese characters outside the sidebar, the pager,
the language button and a page marked as not translated; a literal ** or $; a KaTeX error.
Exit status 1 when an error is reported.
"""
import html, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from aoc_en import CJK, EN, ROOT, attrs, forms

CJK_PAGES = set()  # pages that may show Chinese on purpose: none, since the English glossary (app07) has none
F = forms()
WORDS = set(F['label'].values())
TAGS = set(F['tag'].values())
THEOREMLIKE = {'theorem', 'lemma', 'proposition', 'corollary'}
# British forms, as a closed list: an open pattern on -ise would catch rising, promising, crises.
ISE = ('generali|speciali|formali|axiomati|characteri|recogni|reali|organi|minimi|maximi|optimi|summari|'
       'normali|symboli|utili|visuali|categori|parametri|randomi|standardi|ideali|internali|externali|'
       'relativi|hypothesi|emphasi|criticis|apologi|memori|theori|finali|stabili|equali|initiali|locali|'
       'totali|lineari|polari|regulari|tensori|vectori|discreti|trivi?ali|canonicali|analy|paraly|catalog')
BRITISH = re.compile(r'\b(?!(?:analy|paraly)ses\b)(?:(?:' + ISE + r')s(?:e|ed|es|ing|ation|ations)|colours?|behaviours?|favour\w*|centres?(?! de\b)|centred|'
                     r'modell(?:ed|ing)|labell(?:ed|ing)|travell\w+|whilst|amongst|programmes?|defence|grey|'
                     r'neighbour\w*|honour\w*|fibres?|metres?|licen[cs]e(?=d))\b', re.I)
EMPHASIS = re.compile(r'\b(clearly|obviously|of course|interestingly|notably|crucially|importantly|remarkably|strikingly|'
                      r'surprisingly|needless to say|it is well known|elegant(?:ly)?|beautiful(?:ly)?|powerful|deep(?:ly)? '
                      r'(?=result|theorem|fact)|simply|indeed)\b', re.I)
WE = re.compile(r'\b(we|our|us|ourselves)\b', re.I)


def scrub(line):
    """A line without code spans, formulas, link targets and HTML attributes."""
    s = re.sub(r'`[^`]*`', 'c', line)
    s = re.sub(r'\$\$.*?\$\$|\$[^$]*\$', 'x', s)
    s = re.sub(r'\]\([^)]*\)', ']', s)
    return s


def check_source(path, report):
    rel = os.path.relpath(path, ROOT)
    text = open(path, encoding='utf8').read()
    lines = text.split('\n')
    fence, in_math = False, False
    exempt = os.path.basename(path) in CJK_PAGES
    # A line the Chinese page has word for word (a quotation in its original language) keeps
    # its own typography: its ellipsis, quotation marks and dashes are the source's.
    zh = os.path.join(ROOT, 'book', os.path.basename(path))
    copied = {l.strip() for l in open(zh, encoding='utf8').read().split('\n') if l.strip()} if os.path.exists(zh) else set()
    for i, line in enumerate(lines, 1):
        where = f'{rel}:{i}'
        if CJK.search(line) and not exempt:
            report('error', where, 'Chinese character or full-width punctuation', CJK.findall(line)[:6])
        if re.match(r'^\s*(```|~~~)', line):
            fence = not fence
            continue
        if fence:
            continue
        st = line.strip()
        if in_math:
            in_math = not st.endswith('$$')
            continue
        if st.startswith('$$'):
            in_math = st == '$$' or not st[2:].endswith('$$')
            continue
        m = re.match(r'^:{3,}\s*(\{.*\})\s*$', line)
        if m:
            classes, _, kv = attrs(line)
            if 'label' in kv:
                w = re.match(r'^(.+) (A?\d+(?:\.\d+)+)$', kv['label'])
                if kv['label'] not in F['axiom'].values() and not (w and w.group(1) in WORDS):
                    report('error', where, 'label is "<Word> <number>" with a word of FORMS', kv['label'])
            if classes and classes[0] in THEOREMLIKE:
                t = kv.get('title', '')
                if sum(t.endswith(' ' + x) for x in TAGS) != 1 or sum(x in t for x in TAGS) != 1:
                    report('error', where, 'a theorem title ends with exactly one choice label of FORMS', t)
            text_part = kv.get('title', '')
        else:
            text_part = line
        s = scrub(text_part)
        if re.match(r'^\s*\|?\s*-{3}', s):
            continue
        if line.strip() in copied and not CJK.search(line):
            continue  # the source's own typography
        u = re.sub(r'(?<!\*)\*[^*\n]+\*(?!\*)', ' ', s)  # a title in italics keeps its own dashes
        if '—' in u or '―' in u or re.search(r'\s–\s', u) or re.search(r'(?<![-!<])\s--\s|\w--\w', u):
            report('error', where, 'dash used as punctuation', s.strip())
        if re.search(r'[“”‘’]', s):
            report('error', where, 'curly quotation mark or apostrophe: use " and \'', s.strip())
        if '…' in re.sub(r'(?<!\*)\*[^*\n]+\*(?!\*)', ' ', s):  # a title in italics keeps its own
            report('error', where, 'ellipsis character: write "..." (or \\dots in a formula)', s.strip())
        body = re.sub(r'^\s*(?:#+|[-*+]|\d+\.|>|\|)\s*', '', s)
        if re.search(r'\S {2,}\S', body.replace('|', ' ').strip()) and not s.lstrip().startswith('|'):
            report('error', where, 'two spaces in a row', s.strip())
        if re.search(r'\w\s+[,;:?](?=\s|$)|\w\s+\.(?=\s|$)|\(\s|\s\)', s):
            report('error', where, 'space before punctuation or inside parentheses', s.strip())
        if re.search(r'[a-z][,;][A-Za-z]', s):
            report('error', where, 'no space after a comma or semicolon', s.strip())
        if re.search(r'[A-Za-z]!(?:\s|$)', s):
            report('error', where, 'exclamation mark in prose', s.strip())
        # Not inside a title in italics or a quotation: a quoted source keeps its own spelling.
        for m in BRITISH.finditer(re.sub(r'\*[^*\n]+\*|"[^"\n]+"', lambda t: ' ' * len(t.group(0)), s)):
            report('error', where, 'British spelling: the book writes American English', m.group(0))
        m = re.search(r'\*\*([^*]+)\*\*\s*\(\s*\1\s*\)', s, re.I)
        if m:
            report('error', where, 'a bold term followed by itself in parentheses: drop the gloss', m.group(0))
        m = EMPHASIS.search(re.sub(r'"[^"]*"|\*[^*]+\*', '', s))
        if m:
            report('warning', where, 'word of emphasis: keep it only where the Chinese says as much', m.group(0))
        m = WE.search(re.sub(r'"[^"]*"|\*[^*]+\*', '', s))
        if m:
            report('warning', where, '"we" or "our": keep it only where the Chinese has 我们', m.group(0))


def check_site(site, rel, report):
    p = os.path.join(site, 'en', re.sub(r'\.md$', '.html', os.path.basename(rel)))
    if not os.path.exists(p):
        report('error', p, 'no built page')
        return
    s = open(p, encoding='utf8').read()
    where = os.path.relpath(p, site)
    if 'status-untranslated' in s:
        report('error', where, 'the built page is marked as not translated')
    if 'katex-error' in s:
        report('error', where, 'KaTeX error', re.findall(r'katex-error[^>]*title="([^"]*)"', s)[:2])
    s = re.sub(r'<(script|style|svg|math|annotation)\b.*?</\1>', ' ', s, flags=re.S)
    s = re.sub(r'<nav id="sidebar".*?</nav>|<nav class="pager".*?</nav>|<a class="lang-btn".*?</a>', ' ', s, flags=re.S)
    s = re.sub(r'<span class="katex.*?</span></span></span>', ' ', s, flags=re.S)
    text = html.unescape(re.sub(r'<[^>]+>', ' ', s))
    if CJK.search(text):
        report('error', where, 'Chinese in the built page', sorted(set(re.findall(r'.{0,12}' + CJK.pattern + r'.{0,12}', text)))[:4])
    if '**' in text:
        report('error', where, 'literal ** in the page (a bold that did not close)', re.findall(r'.{0,15}\*\*.{0,15}', text)[:3])
    if re.search(r'\$[^$\s][^$]*\$', text):
        report('error', where, 'literal $ in the page (a formula that did not render)', re.findall(r'.{0,10}\$[^$]{0,20}', text)[:3])


def main():
    args = sys.argv[1:]
    site = None
    if '--site' in args:
        i = args.index('--site')
        site = args[i + 1]
        args = args[:i] + args[i + 2:]
    files = [a if os.path.isabs(a) else os.path.join(ROOT, a if a.startswith('en/') else 'en/' + a) for a in args]
    if not files:
        files = [os.path.join(EN, f) for f in sorted(os.listdir(EN)) if f.endswith('.md') and f != 'README.md']
    counts = {'error': 0, 'warning': 0}

    def report(level, where, msg, what=''):
        counts[level] += 1
        print(f'{level}: {where}: {msg}' + (f'  «{str(what)[:80]}»' if what else ''))
    for f in files:
        check_source(f, report)
        if site:
            check_site(site, f, report)
    print(f'text: {counts["error"]} error(s), {counts["warning"]} warning(s)')
    sys.exit(1 if counts['error'] else 0)


if __name__ == '__main__':
    main()
