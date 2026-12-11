#!/usr/bin/env python3
"""English figures, compiled from the Chinese TikZ sources with a table of strings.

  python3 tools/en/figures.py strings NAME... | --all   put the Chinese strings of the figures
                                                       into figures/en/strings.tsv (a new string
                                                       gets an empty English cell)
  python3 tools/en/figures.py build NAME... | --ready  write the English source and compile it
                                                       into figures/en/pdf and figures/en/svg
                                                       (--ready: every figure whose strings all
                                                       have English; `make figures-en`)
  python3 tools/en/figures.py png NAME...              render figures/en/svg/NAME.svg to
                                                       .cache/en/figures/NAME.png, to look at
  python3 tools/en/figures.py status [NAME...]         strings still without English, figures
                                                       not yet compiled, stale rows

figures/en/strings.tsv has one row per string: the figure, the Chinese string as it stands in
the source, the English. A string is the whole content of the innermost group {...} of the
TikZ source that holds Chinese text itself (so `{$\\sigma_{\\min}$ 成立}` is one string with its
formula), or a string value of a data file (figures/data/NAME.toml: relation graphs and
timelines), or a legend line of tools/relgraph.py under the figure name `relgraph`. The
English replaces the Chinese string exactly, TeX included: keep the formulas, the commands
and the line breaks (\\\\) that the figure needs, and nothing Chinese.

The Chinese figures are never touched. `build` writes figures/en/src/NAME.tex (or
figures/en/data/NAME.toml and figures/en/gen/NAME.tex) and compiles it with the book's own
pipeline, `figures/build.sh --one`, which reads figures/src/preamble.tex, runs tectonic,
pdftocairo and tools/svgpost.py, and fails on a missing glyph.
"""
import os, re, subprocess, sys, tomllib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from aoc_en import CJK, ROOT

FIG = os.path.join(ROOT, 'figures')
OUT = os.path.join(FIG, 'en')
TABLE = os.path.join(OUT, 'strings.tsv')
HEADER = ('# The strings of the English figures: figure, Chinese string as in the source, English.\n'
          '# Written by tools/en/figures.py strings; the English column is filled by hand.\n'
          '# docs/en/FIGURES.md explains the table. Tab-separated; a backslash is TeX, not an escape;\n'
          '# ⏎ stands for a line break of the source, inside a string that spans several lines.\n')
NL = '⏎'


def source(name):
    tex = os.path.join(FIG, 'src', name + '.tex')
    toml = os.path.join(FIG, 'data', name + '.toml')
    if os.path.exists(tex):
        return 'tex', tex
    if os.path.exists(toml):
        return 'toml', toml
    return None, None


def all_names():
    names = [f[:-4] for f in os.listdir(os.path.join(FIG, 'src')) if f.endswith('.tex') and f != 'preamble.tex']
    names += [f[:-5] for f in os.listdir(os.path.join(FIG, 'data')) if f.endswith('.toml')]
    return sorted(names)


def blank_comments(text):
    return re.sub(r'(?<!\\)%.*', lambda m: ' ' * len(m.group(0)), text)


def tex_strings(text):
    """The Chinese strings of a TikZ source, in order."""
    scan = blank_comments(text)
    stack, groups = [], []
    for i, ch in enumerate(scan):
        if ch == '{' and (i == 0 or scan[i - 1] != '\\'):
            stack.append(i)
        elif ch == '}' and (i == 0 or scan[i - 1] != '\\') and stack:
            groups.append((stack.pop() + 1, i))
    keys = []
    for a, b in sorted(groups):
        inner = [(c, d) for c, d in groups if a <= c - 1 and d < b and (c, d) != (a, b)]
        direct = list(scan[a:b])
        for c, d in inner:
            direct[c - 1 - a:d + 1 - a] = ' ' * (d + 2 - c)
        if CJK.search(''.join(direct)):
            keys.append((a, b))
    keys = [(a, b) for a, b in keys if not any(c < a and b < d for c, d in keys)]
    found = [text[a:b] for a, b in keys]
    # Chinese outside every group: the stretch of the line from its first to its last
    # Chinese character.
    covered = [False] * len(text)
    for a, b in keys:
        covered[a:b] = [True] * (b - a)
    for m in CJK.finditer(scan):
        if not covered[m.start()]:
            line_start = scan.rfind('\n', 0, m.start()) + 1
            line_end = scan.find('\n', m.start())
            line = scan[line_start:line_end]
            idx = [line_start + k.start() for k in CJK.finditer(line)]
            found.append(text[idx[0]:idx[-1] + 1])
            for k in range(idx[0], idx[-1] + 1):
                covered[k] = True
    return list(dict.fromkeys(found))


def relgraph_legend():
    text = open(os.path.join(FIG, 'tools', 'relgraph.py'), encoding='utf8').read()
    return dict(re.findall(r'^\s+"(main|full|idea)": "([^"]*)",', text, re.M))


def toml_strings(path):
    data = tomllib.load(open(path, 'rb'))
    found = []

    def walk(v):
        if isinstance(v, str) and CJK.search(v):
            found.append(v)
        elif isinstance(v, dict):
            for x in v.values():
                walk(x)
        elif isinstance(v, list):
            for x in v:
                walk(x)
    walk(data)
    return list(dict.fromkeys(found))


def strings_of(name):
    kind, path = source(name)
    if kind == 'tex':
        return tex_strings(open(path, encoding='utf8').read())
    if kind == 'toml':
        return toml_strings(path)
    return []


def read_table():
    rows = []
    if os.path.exists(TABLE):
        for line in open(TABLE, encoding='utf8'):
            line = line.rstrip('\n')
            if line and not line.startswith('#'):
                cells = [c.replace(NL, '\n') for c in line.split('\t')] + ['']
                rows.append([cells[0], cells[1], cells[2]])
    return rows


def write_table(rows):
    with open(TABLE, 'w', encoding='utf8') as f:
        f.write(HEADER)
        for r in rows:
            f.write('\t'.join(c.replace('\n', NL) for c in r) + '\n')


def cmd_strings(names):
    rows = read_table()
    have = {(r[0], r[1]) for r in rows}
    added = 0
    for name in names:
        new = [s for s in strings_of(name) if (name, s) not in have]
        if source(name)[0] == 'toml' and tomllib.load(open(source(name)[1], 'rb')).get('kind') == 'relgraph':
            new += [s for s in relgraph_legend().values() if ('relgraph', s) not in have and s not in new]
            new_rows = [[('relgraph' if s in relgraph_legend().values() else name), s, ''] for s in new]
        else:
            new_rows = [[name, s, ''] for s in new]
        for r in new_rows:
            if (r[0], r[1]) not in have:
                rows.append(r)
                have.add((r[0], r[1]))
                added += 1
    order = {n: i for i, n in enumerate(all_names())}
    rows.sort(key=lambda r: (order.get(r[0], -1), ))
    write_table(rows)
    print(f'figures/en/strings.tsv: {added} new string(s), {len(rows)} in all')


def english_for(name):
    table = {}
    for fig, zh, en in read_table():
        if fig in (name, 'relgraph'):
            table[zh] = en
    return table


def apply(name):
    """The English source of a figure, or a list of problems."""
    kind, path = source(name)
    if not kind:
        return None, [f'{name}: no figures/src/{name}.tex or figures/data/{name}.toml']
    text = open(path, encoding='utf8').read()
    table = english_for(name)
    need = strings_of(name)
    problems = [f'{name}: no English for «{s}» (run strings, then fill the table)' for s in need if not table.get(s)]
    if problems:
        return None, problems
    # The longest strings first, so that a string inside another is not replaced inside it.
    for s in sorted(need, key=len, reverse=True):
        text = text.replace(s, table[s])
    if kind == 'toml' and tomllib.loads(text).get('kind') == 'relgraph':
        data = tomllib.loads(text)
        missing = {k: v for k, v in relgraph_legend().items() if k not in data.get('legend', {})}
        if missing:
            lines = [f"{k} = '{table[v]}'" for k, v in missing.items()]
            if 'legend' in data:
                text = re.sub(r'^\[legend\]\s*$', '[legend]\n' + '\n'.join(lines), text, count=1, flags=re.M)
            else:
                text += '\n[legend]\n' + '\n'.join(lines) + '\n'
    body = blank_comments(text) if kind == 'tex' else '\n'.join(l for l in text.split('\n') if not l.lstrip().startswith('#'))
    left = sorted(set(CJK.findall(body)))
    if left:
        problems.append(f'{name}: Chinese left after the table was applied: {"".join(left)[:30]}')
    return (kind, text), problems


def cmd_build(names):
    status = 0
    for name in names:
        res, problems = apply(name)
        for p in problems:
            print('FAIL ' + p)
        if problems:
            status = 1
            continue
        kind, text = res
        if kind == 'tex':
            os.makedirs(os.path.join(OUT, 'src'), exist_ok=True)
            tex = os.path.join(OUT, 'src', name + '.tex')
            open(tex, 'w', encoding='utf8').write(text)
        else:
            os.makedirs(os.path.join(OUT, 'data'), exist_ok=True)
            os.makedirs(os.path.join(OUT, 'gen'), exist_ok=True)
            toml = os.path.join(OUT, 'data', name + '.toml')
            open(toml, 'w', encoding='utf8').write(text)
            gen = tomllib.loads(text)['kind']
            tex = os.path.join(OUT, 'gen', name + '.tex')
            r = subprocess.run(['python3', os.path.join(FIG, 'tools', gen + '.py'), toml, tex, '--preamble', os.path.join(FIG, 'src')])
            if r.returncode:
                print(f'FAIL {name}: generator tools/{gen}.py')
                status = 1
                continue
        r = subprocess.run([os.path.join(FIG, 'build.sh'), '--one', tex, OUT])
        status |= r.returncode
    sys.exit(status)


def cmd_png(names):
    out = os.path.join(ROOT, '.cache', 'en', 'figures')
    os.makedirs(out, exist_ok=True)
    for name in names:
        svg = os.path.join(OUT, 'svg', name + '.svg')
        png = os.path.join(out, name + '.png')
        subprocess.run(['rsvg-convert', '-z', '3', '-b', 'white', svg, '-o', png], check=True)
        print(png)


def cmd_status(names):
    rows = read_table()
    names = names or all_names()
    stale = [r for r in rows if r[0] != 'relgraph' and r[0] in names and r[1] not in strings_of(r[0])]
    todo, ready, built = [], [], []
    for n in names:
        need = strings_of(n)
        table = english_for(n)
        if any(not table.get(s) for s in need):
            todo.append(n)
        elif os.path.exists(os.path.join(OUT, 'svg', n + '.svg')):
            built.append(n)
        else:
            ready.append(n)
    print(f'{len(built)} compiled in English, {len(ready)} with every string in English but not compiled, {len(todo)} with strings missing')
    if ready:
        print('not compiled: ' + ' '.join(ready))
    for r in stale:
        print(f'stale row (the source no longer has it): {r[0]}\t{r[1]}')
    sys.exit(1 if stale else 0)


def main():
    if len(sys.argv) < 2:
        print(__doc__)
        sys.exit(2)
    cmd, names = sys.argv[1], sys.argv[2:]
    if names == ['--all']:
        names = all_names()
    elif names == ['--ready']:  # every figure whose strings all have English
        names = [n for n in all_names() if strings_of(n) and all(english_for(n).get(s) for s in strings_of(n))]
    {'strings': cmd_strings, 'build': cmd_build, 'png': cmd_png, 'status': cmd_status}[cmd](names)


if __name__ == '__main__':
    main()
