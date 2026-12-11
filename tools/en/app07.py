#!/usr/bin/env python3
"""Write en/app07.md, the glossary of terms of the English edition, from book/terms.toml.

The Chinese appendix 7 is a two-way table of Chinese terms and English names. The English
edition carries no Chinese, so its appendix 7 lists the English name of every term the book
defines in bold, with the unit that defines it, sorted by the English name.

  python3 tools/en/app07.py           write en/app07.md
  python3 tools/en/app07.py --check   exit 1 if en/app07.md is not what the register gives
"""
import os
import re
import sys
import unicodedata

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from aoc_en import EN, terms, titles

INTRO = """Every term of this book is defined in one place: it is printed in bold where it is defined.
This glossary lists all {n} of them by their English names, each with the place of its
definition. "Section 0.3" means Section 0.3 of Part 0; "Chapter 7" means Chapter 7. The
definition is there, and every earlier mention of the term points to that place.

The names are sorted word by word, with no difference between capital and small letters, and
with diacritics and apostrophes left out of the order: Kőnig's lemma is under K, Łoś's theorem
under L. The parts of a name joined by a hyphen or a dash count as separate words. The few names
that begin with a Greek letter come first. Symbols such as $\\aleph_0$ and $\\mathbf{{L}}$ are not
listed here; see the appendix "{notation}".
"""


def place(unit):
    return f'Section {unit}' if '.' in unit else f'Chapter {unit}'


def fold(s):
    s = unicodedata.normalize('NFKD', s.replace('Ł', 'L').replace('ł', 'l'))
    return ''.join(c for c in s if not unicodedata.combining(c)).lower()


def key(name):
    greek = unicodedata.name(name[0], '').startswith('GREEK')
    words = [w for w in re.split(r'[\s\-–]+', fold(name).replace("'", '').replace('’', '')) if w]
    return (0 if greek else 1, words)


def section(name):
    if unicodedata.name(name[0], '').startswith('GREEK'):
        return 'Greek letters'
    return fold(name)[0].upper()


def build():
    rows = sorted(terms(), key=lambda t: key(t['en']))
    title = titles()['app07'][1]
    notation = titles()['app08'][1]
    out = [f'# Appendix 7: {title}', '', INTRO.format(n=len(rows), notation=notation).rstrip(), '']
    current = None
    for t in rows:
        s = section(t['en'])
        if s != current:
            out += ['', f'## {s}', '', '| Term | Defined in |', '| --- | --- |']
            current = s
        out.append(f"| {t['en'].replace('|', chr(92) + '|')} | {place(t['unit'])} |")
    return '\n'.join(out).replace('\n\n\n', '\n\n') + '\n'


def main():
    path = os.path.join(EN, 'app07.md')
    text = build()
    if '--check' in sys.argv:
        ok = os.path.exists(path) and open(path, encoding='utf8').read() == text
        print('app07: ' + ('up to date' if ok else 'differs from the register; run tools/en/app07.py'))
        sys.exit(0 if ok else 1)
    open(path, 'w', encoding='utf8').write(text)
    print(f'wrote {os.path.relpath(path)}')


if __name__ == '__main__':
    main()
