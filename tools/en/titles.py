#!/usr/bin/env python3
"""The English table of contents, from the title table.

  python3 tools/en/titles.py           write en/README.md
  python3 tools/en/titles.py --check   exit 1 if en/README.md is out of date, a unit has no
                                       row in docs/en/TITLES.en.tsv, or a row's Chinese title
                                       is no longer the unit's title

en/README.md has the form of book/README.md, in English: book.config.ts reads it for the
names of the parts in the sidebar and on the landing page of the English edition. The page
titles in it follow the first lines of the Chinese pages (the number of an appendix comes
from its Chinese page, so a renumbering carries over when this is run again).
"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from aoc_en import BOOK, EN, cn_number, en_heading_one, titles, units

APPENDICES = 'Appendices'


def build():
    problems, rows = [], titles()
    for u in units():
        zh = rows.get(u['file'])
        if not zh:
            problems.append(f"{u['file']}: no row in docs/en/TITLES.en.tsv")
        elif zh[0] != u['title']:
            problems.append(f"{u['file']}: docs/en/TITLES.en.tsv has the Chinese title {zh[0]}, book/units.toml has {u['title']}")
    out = ['# The Axiom of Choice: Equivalents, Consequences, and Independence', '',
           'Contents. Written by tools/en/titles.py from book/README.md and docs/en/TITLES.en.tsv; do not edit.']
    for line in open(os.path.join(BOOK, 'README.md'), encoding='utf8'):
        line = line.rstrip('\n')
        head = re.match(r'^## (?:\[第([零一二三四五六七八九十]+)部分：.*\]\((\w+)\.md\)|(附录))$', line)
        item = re.match(r'^- \[.*\]\((\w+)\.md\)$', line)
        if head and head.group(2):
            f = head.group(2)
            out += ['', f'## [Part {cn_number(head.group(1))}: {rows.get(f, ("", "?"))[1]}]({f}.md)', '']
        elif head:
            out += ['', f'## {APPENDICES}', '']
        elif item:
            f = item.group(1)
            first = open(os.path.join(BOOK, f + '.md'), encoding='utf8').readline().rstrip('\n')
            en = en_heading_one(first, f)
            if not en:
                problems.append(f'book/{f}.md: its first line has a form the tools do not know: {first}')
                continue
            out.append(f'- [{en[2:]}]({f}.md)')
        elif line.startswith('## '):
            problems.append(f'book/README.md: a heading the tools do not know: {line}')
    return '\n'.join(out) + '\n', problems


def main():
    text, problems = build()
    path = os.path.join(EN, 'README.md')
    for p in problems:
        print(p)
    if '--check' in sys.argv:
        now = open(path, encoding='utf8').read() if os.path.exists(path) else ''
        if now != text:
            print('en/README.md is out of date: run python3 tools/en/titles.py')
            problems.append('stale')
        print('titles: ok' if not problems else f'titles: {len(problems)} problem(s)')
        sys.exit(1 if problems else 0)
    os.makedirs(EN, exist_ok=True)
    open(path, 'w', encoding='utf8').write(text)
    print(f'wrote en/README.md' + (f' ({len(problems)} problem(s))' if problems else ''))
    sys.exit(1 if problems else 0)


if __name__ == '__main__':
    main()
