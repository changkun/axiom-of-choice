#!/usr/bin/env python3
"""The check of the book and the reports built on the same data.

  book.py check [units] [theorems] [figures] [refs] [terms] [text] [toc] [lean]
                        exit 1 with one line per violation
  book.py try ID        the checks on one unit as if it were marked done; with
                        a section Lean 形式化 in the unit, the Lean check too
  book.py brief ID      what to reread before working on a unit: the figures
                        planned for it and what the other units say about it
  book.py theorems ID   the theorems of a unit with their statements
  book.py sheet ID      contact sheets of the unit's figures, to look at
  book.py skim ID       the opening of a unit and the order of its blocks and figures
  book.py toc           write book/README.md, the table of contents
  book.py done ID       mark a unit done in PROGRESS.md and list it among the website's pages
  book.py lean ID       mark the formalization of a unit done in PROGRESS.md
  book.py leantable     the counts of the formalization by part; brings the
                        table of the appendix on Lean up to date
  book.py pages         write the finished units into `pages` of book.config.ts

The units are listed in book/units.toml, in reading order. PROGRESS.md has one
line per unit, in the same order. A rule about a unit applies once its line is
marked done; a rule about its formalization once the line's `Lean [x]` is set.

The outline of the book is kept outside this repository. When the folder named
by the environment variable BIB (default ../bib/axiom-of-choice, taken from the
repository root) holds it as OUTLINE.md, together with a book/units.toml that
gives each unit's lines in it, `brief` also prints the unit's entry there and
the corrections to that entry. Without the folder these two parts are left out.
"""
import os, pathlib, re, subprocess, sys, tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent
BOOK = ROOT / "book"
CN = ["", "一", "二", "三", "四", "五", "六", "七", "八", "九", "十", "十一", "十二"]
CN0 = "零一二三四五六七八九"
SIX = ["引入", "正文", "历史注记", "小结", "习题", "文献注记"]
SEVEN = ["引入", "正文", "Lean 形式化", "历史注记", "小结", "习题", "文献注记"]
LEANHEAD = "Lean 形式化"
LEAN = {}  # unit id -> the formalization of the unit is marked done (PROGRESS.md)
UNIT_ID = r"0\.\d|A\d+|\d+"
LABEL = re.compile(r"〔(ZF|可数选择|依赖选择|超滤子引理|选择公理)( · 等价)?〕")
THEOREMLIKE = ("theorem", "lemma", "proposition", "corollary")
KINDWORD = {"theorem": "定理", "lemma": "引理", "proposition": "命题", "corollary": "推论",
            "definition": "定义", "example": "例", "exercise": "习题"}
BLOCK = re.compile(r":::\s*\{\.(\w+)(.*)\}\s*$")
FIGSRC = re.compile(r"\.\./figures/svg/([A-Za-z0-9_-]+)\.svg")
IDEA = "**证明思路**。"
FORBIDDEN = ("待核实", "TODO", "FIXME", "TBD", "待画", "待填", "待补", "待写", "（待", "<!--")


# ---- data ------------------------------------------------------------------

def load_units():
    units = tomllib.loads((BOOK / "units.toml").read_text())["unit"]
    for i, u in enumerate(units):
        u["order"] = i
    return units


def load_progress():
    text = (ROOT / "PROGRESS.md").read_text()
    done, order = {}, []
    for m in re.finditer(r"^- \[( |x)\] (\S+) (.*)$", text, flags=re.M):
        done[m.group(2)] = m.group(1) == "x"
        order.append(m.group(2))
        lean = re.search(r"Lean \[( |x)\]", m.group(3))
        if lean:
            LEAN[m.group(2)] = lean.group(1) == "x"
    return done, order


def name_of(u):
    if u["kind"] == "chapter":
        return f"第 {u['id']} 章 {u['title']}"
    if u["kind"] == "section":
        return f"第 {u['id']} 节 {u['title']}"
    if u["kind"] == "part":
        return f"第{CN0[u['part']]}部分 {u['title']}"
    return f"附录{CN[int(u['id'][1:])]} {u['title']}"


def pointer(u):
    """How the text points to a unit: a regular expression."""
    if u["kind"] == "chapter":
        return rf"第 {u['id']} 章"
    if u["kind"] == "section":
        return rf"第 {re.escape(u['id'])} 节"
    if u["kind"] == "part":
        return f"第{CN0[u['part']]}部分"
    return '附录"' + re.escape(u["title"]) + '"'


def read(u):
    p = BOOK / f"{u['file']}.md"
    return p.read_text() if p.exists() else None


def strip_code(t):
    return re.sub(r"```.*?```", "", t, flags=re.S)


def prose(t):
    """The text without code, formulas and link targets."""
    t = strip_code(t)
    t = re.sub(r"\$\$.*?\$\$", " ", t, flags=re.S)
    t = re.sub(r"\$[^$\n]*\$", " ", t)
    t = re.sub(r"`[^`\n]*`", " ", t)
    return re.sub(r"\]\([^)]*\)", "]", t)


def blocks(t):
    """(line, kind, label, title) of every `::: {.kind …}` block outside code."""
    out, fence = [], False
    for i, line in enumerate(t.split("\n")):
        if line.startswith("```"):
            fence = not fence
            continue
        m = None if fence else BLOCK.match(line)
        if m:
            attr = lambda k: (re.search(rf'{k}="([^"]*)"', m.group(2)) or [None, ""])[1]
            out.append((i + 1, m.group(1), attr("label"), attr("title")))
    return out


def images(t):
    return re.findall(r"^!\[([^\]]*)\]\(([^)\s]+)\)", strip_code(t), flags=re.M)


def labels_of(t):
    labels = {x[2] for x in blocks(t) if x[2]}
    for alt, _ in images(t):
        m = re.match(r"图 [\w.]+(?= )", alt)
        if m:
            labels.add(m.group(0))
    return labels


def paragraphs(t):
    """(level-two heading, paragraph) pairs of the text outside code."""
    head, out = "", []
    for chunk in re.split(r"\n\s*\n", strip_code(t)):
        for line in chunk.split("\n"):
            if line.startswith("## "):
                head = line[3:].strip()
        out.append((head, chunk))
    return out


def theorems(t):
    """Every theorem-like block with its statement and the text that follows it,
    up to the next theorem-like block or level-two heading."""
    out, fence, cur, inside = [], False, None, False
    for i, line in enumerate(t.split("\n")):
        if line.startswith("```"):
            fence = not fence
        m = None if fence else BLOCK.match(line)
        if m and m.group(1) in THEOREMLIKE:
            attr = lambda k: (re.search(rf'{k}="([^"]*)"', m.group(2)) or [None, ""])[1]
            cur = dict(line=i + 1, kind=m.group(1), label=attr("label"), title=attr("title"), statement=[], after=[])
            out.append(cur)
            inside = True
        elif not fence and line.startswith("## "):
            cur = None
        elif cur is not None and inside:
            if line.strip() == ":::":
                inside = False
            else:
                cur["statement"].append(line)
        elif cur is not None:
            cur["after"].append(line)
    for th in out:
        th["statement"] = "\n".join(th["statement"]).strip()
        th["after"] = "\n".join(th["after"])
    for th, nxt in reversed(list(zip(out, out[1:]))):
        if not th["after"].strip():  # theorems stated one after the other share what follows the last
            th["after"] = nxt["after"]
    for th in out:
        th["proof"] = bool(re.search(r"^:::\s*\{\.proof\}", th["after"], flags=re.M))
        th["idea"] = IDEA in th["after"]
    return out


# ---- checks ----------------------------------------------------------------

def check_units(units, done, order):
    errs = []
    if order != [u["id"] for u in units]:
        return ["PROGRESS.md: the lines must be the units of book/units.toml, one line each, in that file's order"]
    for u in units:
        if not done[u["id"]]:
            continue
        name, t = f"book/{u['file']}.md", read(u)
        if t is None:
            errs.append(f"PROGRESS.md: {u['id']} is done but {name} does not exist")
            continue
        if not t.startswith(f"# {name_of(u)}\n"):
            errs.append(f"{name}: the first line must be `# {name_of(u)}`")
        heads = [l[3:].strip() for l in strip_code(t).split("\n") if l.startswith("## ")]
        formal = LEAN.get(u["id"])
        if u["kind"] == "chapter":
            # A chapter gains its seventh section when it is formalized.
            if heads != SEVEN and (formal or heads != SIX):
                want = SEVEN if formal or LEANHEAD in heads else SIX
                errs.append(f"{name}: the level-two headings must be {'、'.join(want)}, in this order; found {'、'.join(heads)}")
            ex = [x for x in blocks(t) if x[1] == "exercise"]
            if len(ex) < 6:
                errs.append(f"{name}: {len(ex)} exercises, at least 6 are required")
            for x in ex:
                if x[3] not in ("概念题", "证明题", "Lean 题"):
                    errs.append(f"{name}: {x[2]} must be titled 概念题, 证明题 or Lean 题")
            for kind in ("概念题", "证明题") + (("Lean 题",) if formal else ()):
                if not any(x[3] == kind for x in ex):
                    errs.append(f"{name}: no exercise of kind {kind}")
        elif u["kind"] == "section":
            if not heads or heads[-1] != "文献注记":
                errs.append(f"{name}: the last section must be 文献注记")
            if (formal or LEANHEAD in heads) and heads[-2:] != [LEANHEAD, "文献注记"]:
                errs.append(f"{name}: the section {LEANHEAD} must stand directly before 文献注记")
        elif u["kind"] == "part":
            body = [l for l in t.split("\n")[1:] if l.strip()]
            if heads:
                errs.append(f"{name}: the opening page of a part has no headings below its title")
            if not body or not body[0].startswith("> "):
                errs.append(f"{name}: the page must open with its quotation, a block of lines starting with `> `")
            if sum(l.startswith("引文出处：") for l in body) != 1:
                errs.append(f"{name}: one line must start with `引文出处：` and say where the quotation was read")
        if len(prose(t)) < 400:
            errs.append(f"{name}: the unit has almost no text")
    print(f"{len(units)} units, {sum(done.values())} done")
    return errs


def check_theorems(units, done):
    errs, n, full = [], 0, 0
    for u in units:
        if not done[u["id"]]:
            continue
        t, name = read(u) or "", f"book/{u['file']}.md"
        seen = set()
        for line, kind, label, title in blocks(t):
            if kind not in KINDWORD:
                continue
            if not re.fullmatch(rf"{KINDWORD[kind]} {re.escape(u['id'])}\.\d+", label or ""):
                errs.append(f"{name}:{line}: a {kind} block must be labelled {KINDWORD[kind]} {u['id']}.N, found `{label}`")
            elif label in seen:
                errs.append(f"{name}:{line}: {label} is used twice")
            seen.add(label)
        for th in theorems(t):
            n += 1
            full += th["proof"]
            lab = th["label"] or f"the block at line {th['line']}"
            if len(LABEL.findall(th["title"])) != 1 or not LABEL.search(th["title"][-12:]):
                errs.append(f"{name}: {lab} must carry exactly one choice label at the end of its title")
            if not th["statement"]:
                errs.append(f"{name}: {lab} has no statement")
            if not (th["proof"] or th["idea"]):
                errs.append(f"{name}: {lab} has neither a proof block nor a paragraph starting {IDEA}")
    print(f"{n} theorems, {full} with a written proof")
    return errs


def check_figures(units, done):
    errs, n, used = [], 0, set()
    for u in units:
        t, name = read(u) or "", f"book/{u['file']}.md"
        used |= {m.group(1) for _, src in images(t) if (m := FIGSRC.fullmatch(src))}
        if not done[u["id"]]:
            continue
        have = set()
        for alt, src in images(t):
            n += 1
            m, num = FIGSRC.fullmatch(src), re.match(rf"图 {re.escape(u['id'])}\.\d+(?= )", alt)
            if not num:
                errs.append(f"{name}: the caption of {src} must start with its number, 图 {u['id']}.N, and a space")
            else:
                have.add(num.group(0))
                rest = alt[num.end():].strip()
                if "$" in alt or "\\" in alt:
                    errs.append(f"{name}: the caption of {num.group(0)} must be plain text")
                if "[" in alt:
                    errs.append(f"{name}: the caption of {num.group(0)} must not contain a square bracket, which ends the image syntax early")
                if len(rest) < 12 or "。" not in rest:
                    errs.append(f"{name}: the caption of {num.group(0)} must say in a full sentence what the reader should see")
            if not m:
                errs.append(f"{name}: {src} must point to ../figures/svg/NAME.svg")
                continue
            fig = m.group(1)
            if not fig.startswith(u["file"] + "-"):
                errs.append(f"{name}: the figure {fig} must be named {u['file']}-…")
            for ext in ("svg", "pdf"):
                if not (ROOT / "figures" / ext / f"{fig}.{ext}").is_file():
                    errs.append(f"{name}: figures/{ext}/{fig}.{ext} does not exist")
            if not ((ROOT / "figures" / "src" / f"{fig}.tex").is_file() or (ROOT / "figures" / "data" / f"{fig}.toml").is_file()):
                errs.append(f"{name}: figures/svg/{fig}.svg has no source")
        for ref in sorted(set(re.findall(r"图 " + re.escape(u["id"]) + r"\.\d+", prose(t)))):
            if ref not in have:
                errs.append(f"{name}: {ref} is referred to but the unit has no such figure")
        if len(have) < len(u["planned"]):
            errs.append(f"{name}: book/units.toml plans {len(u['planned'])} figures for it, it has {len(have)}")
    for p in sorted((ROOT / "figures" / "svg").glob("*.svg")):
        if p.stem not in used:
            errs.append(f"figures/svg/{p.name} is used by no unit")
    print(f"{n} figures in the units that are done")
    return errs


def check_refs(units, done):
    errs, byid, n = [], {u["id"]: u for u in units}, 0
    texts = {u["id"]: read(u) for u in units}
    labels = {k: labels_of(t) for k, t in texts.items() if t is not None}
    heads = {k: set(re.findall(r"^### (\d+\.\d+) ", t, flags=re.M)) for k, t in texts.items() if t is not None}
    titles = {u["title"] for u in units if u["kind"] == "appendix"}
    chapters = [int(u["id"]) for u in units if u["kind"] == "chapter"]
    for u in units:
        if not done[u["id"]] or texts[u["id"]] is None:
            continue
        name, t = f"book/{u['file']}.md", texts[u["id"]]
        p = prose(t.split("\n", 1)[1] if "\n" in t else "")
        for m in re.finditer(r"第 (\d+) 章", p):
            n += 1
            if int(m.group(1)) not in chapters:
                errs.append(f"{name}: {m.group(0)} is not a chapter of the book")
        for m in re.finditer(r"第 (0\.\d+) 节", p):
            n += 1
            if m.group(1) not in byid:
                errs.append(f"{name}: {m.group(0)} is not a section of part zero")
        for m in re.finditer(r"附录([一二三四五六七八九十]+)", p):
            errs.append(f"{name}: {m.group(0)}: an appendix is cited by its title, as in 附录\"记号表\"")
        for m in re.finditer(r'附录"([^"\n]+)"', p):
            n += 1
            if m.group(1) not in titles:
                errs.append(f"{name}: {m.group(0)} is not an appendix of the book")
        for m in re.finditer(r"(?<![\d.])(?<!第 )([1-9]\d*)\.(\d+) 节", p):  # "第 2.6 节" is a section of a cited work
            n += 1
            tgt = m.group(1)
            if tgt not in byid:
                errs.append(f"{name}: {m.group(0)} names no chapter of the book")
            elif tgt in heads and f"{tgt}.{m.group(2)}" not in heads[tgt]:
                errs.append(f"{name}: {m.group(0)} does not exist")
            elif tgt not in heads:
                errs.append(f"{name}: {m.group(0)}: chapter {tgt} is not written yet; point to the chapter instead")
        for m in re.finditer(rf"(定理|引理|命题|推论|定义|例|图|习题) (({UNIT_ID})\.(\d+))(?![\d.])", p):
            n += 1
            tgt, lab = m.group(3), f"{m.group(1)} {m.group(2)}"
            if tgt not in byid:
                errs.append(f"{name}: {lab} names no unit of the book")
            elif tgt not in labels:
                errs.append(f"{name}: {lab} is a label of {tgt}, which is not written yet; point to the unit instead")
            elif lab not in labels[tgt]:
                errs.append(f"{name}: {lab} does not exist")
    print(f"{n} cross-references")
    return errs


def check_terms(units, done):
    errs, byid = [], {u["id"]: u for u in units}
    terms = tomllib.loads((BOOK / "terms.toml").read_text()).get("term", [])
    notation = tomllib.loads((BOOK / "notation.toml").read_text()).get("notation", [])
    byzh, byen = {}, {}
    for t in terms:
        if not all(isinstance(t.get(k), str) and t.get(k) for k in ("zh", "en", "unit")) or t["unit"] not in byid:
            errs.append(f"book/terms.toml: an entry lacks zh, en or a known unit: {t}")
            continue
        if t["zh"] in byzh:
            errs.append(f"book/terms.toml: {t['zh']} is listed twice")
        if t["en"] in byen and byen[t["en"]]["zh"] != t["zh"]:
            errs.append(f"book/terms.toml: {t['en']} translates both {byen[t['en']]['zh']} and {t['zh']}")
        byzh[t["zh"]], byen[t["en"]] = t, t
    seen = set()
    for x in notation:
        if not all(isinstance(x.get(k), str) and x.get(k) for k in ("tex", "meaning", "unit")) or x["unit"] not in byid:
            errs.append(f"book/notation.toml: an entry lacks tex, meaning or a known unit: {x}")
            continue
        if x["tex"] in seen:
            errs.append(f"book/notation.toml: {x['tex']} is listed twice")
        seen.add(x["tex"])
        t = read(byid[x["unit"]])
        if done[x["unit"]] and t is not None and x["tex"] not in t:
            errs.append(f"book/notation.toml: {x['tex']} does not occur in book/{byid[x['unit']]['file']}.md, the unit it names")
    for u in units:
        if not done[u["id"]]:
            continue
        name, t = f"book/{u['file']}.md", read(u) or ""
        for zh, en in re.findall(r"\*\*([^*\n]+)\*\*（([A-Za-zÀ-ɏα-ωΑ-Ω][^）]*)）", strip_code(t)):
            en = re.split(r"[，,；]", en)[0].strip()
            r = byzh.get(zh)
            if not r:
                errs.append(f"{name}: defines {zh}（{en}）, which is not in book/terms.toml")
            elif r["en"] != en:
                errs.append(f"{name}: gives {zh} as {en}, book/terms.toml says {r['en']}")
            elif r["unit"] != u["id"]:
                errs.append(f"{name}: defines {zh}, which book/terms.toml places in {r['unit']}")
        # The first mention of a term of a later unit stands beside a pointer to that unit.
        # A term that this unit or an earlier one defines and that contains the later
        # term is not a mention of it (关系符号 is not a use of 关系).
        known = [r["zh"] for r in byzh.values() if byid[r["unit"]]["order"] <= u["order"]]
        paras = [(head, prose(para), para) for head, para in paragraphs(t) if head not in ("历史注记", "文献注记")]
        if u["kind"] == "part":
            # The title of a part, its quotation and the line on the quotation's source
            # are fixed wording: no pointer can stand in them.
            paras = [x for x in paras if not x[2].lstrip().startswith(("# ", ">", "引文出处："))]
        for r in byzh.values():
            later = byid[r["unit"]]
            if later["order"] <= u["order"] or r.get("check") is False or len(r["zh"]) < 2:
                continue
            hide = [k for k in known if r["zh"] in k] + list(r.get("not", ()))
            for head, text, para in paras:
                for k in hide:
                    text = text.replace(k, "\0" * len(k))
                if r["zh"] in text:
                    if not re.search(pointer(later), para):
                        errs.append(f"{name}: first uses {r['zh']} under {head or 'the opening'} with no pointer to {name_of(later)}, which defines it")
                    break
    # The glossary and the table of notation are written from the two registries:
    # once they are finished, every registered term and notation must be in them.
    bar = lambda x: re.sub(r"\\(lvert|rvert|vert|mid)(?![A-Za-z])", "|", re.sub(r"\\(lVert|rVert|Vert)(?![A-Za-z])", r"\\|", x)).replace(" ", "")
    for uid, rows, pick in (("A7", terms, lambda r: (r.get("zh"), r.get("en"))),
                            ("A8", notation, lambda r: (r.get("tex"),))):
        u = byid.get(uid)
        t = read(u) if u and done.get(uid) else None
        if t is None:
            continue
        flat = bar(t)
        for r in rows:
            for item in pick(r):
                if isinstance(item, str) and item not in t and bar(item) not in flat:
                    errs.append(f"book/{u['file']}.md: {item} is registered and not in the table")
    print(f"{len(terms)} terms, {len(notation)} notations")
    return errs


def check_text(units, done):
    errs = []
    for u in units:
        t = read(u)
        if not done[u["id"]] or t is None:
            continue
        for i, line in enumerate(t.split("\n")):
            for w in FORBIDDEN:
                if w in line:
                    errs.append(f"book/{u['file']}.md:{i + 1}: `{w}` must not remain in the text")
            if "—" in line or "―" in line:
                errs.append(f"book/{u['file']}.md:{i + 1}: em dash")
            # CommonMark leaves `**` in the text when it closes after a full-width
            # mark and a character follows: write **标签**。正文
            seg = re.sub(r"`[^`]*`|\$[^$]*\$", "x", line).split("**")
            if any(re.search(r"[。：；，！？、）”]$", s) and re.match(r"\w", after) for s, after in zip(seg[1::2], seg[2::2])):
                errs.append(f"book/{u['file']}.md:{i + 1}: a bold that does not close; put the mark after the `**`")
    print("no placeholder, no note to self, no unverified mark" if not errs else f"{len(errs)} lines to clean")
    return errs


# ---- the formalization -------------------------------------------------------

LEANROW = re.compile(r"^\|(.*)\|(.*)\|(.*)\|(.*)\|\s*$")
NOLEAN, STATED, NOAXIOM, MATHONLY = "无", "尚无 Lean 形式化证明", "不依赖任何公理", "只有数学陈述"
LEANTABLE = "| 部分 | 有证明的声明 | 其中不含 `Classical.choice` | 只有陈述的声明 | 只有数学陈述的行 |"
LEANAPP = "A9"  # the appendix on Lean, which shows the table of counts
LAST = {}  # what the last run of check_lean found: rows_of, facts


def lean_section(t):
    """The text of the section Lean 形式化, or None."""
    m = re.search(rf"^## {LEANHEAD}\n(.*?)(?=^## |\Z)", t, flags=re.M | re.S)
    return m.group(1) if m else None


def lean_rows(t):
    """(what, names, modules, report) for every row of the tables headed
    `| 正文 | Lean 声明 | 文件 | 公理报告 |` in the section Lean 形式化."""
    rows, inside = [], False
    for line in (lean_section(t) or "").split("\n"):
        m = LEANROW.match(line)
        if not m:
            inside = False
            continue
        cells = [c.strip() for c in m.groups()]
        if cells == ["正文", "Lean 声明", "文件", "公理报告"]:
            inside = True
        elif inside and not set(cells[0]) <= set("-: "):
            names = re.findall(r"`([^`]+)`", cells[1])
            mods = [f.removesuffix(".lean").replace("/", ".") for f in re.findall(r"\]\(\.\./lean/([\w/]+\.lean)\)", cells[2])]
            rows.append((cells[0], names, mods, cells[3], cells[1], cells[2]))
    return rows


def lean_facts(rows):
    """Ask Lean about the declarations the rows name: {name: (kind, is a
    statement of type Prop, axioms)}, or an error text."""
    names = sorted({n for r in rows for n in r[1]})
    mods = sorted({m for r in rows for m in r[2]})
    if not names:
        return {}, None
    out = ROOT / ".cache" / "check"
    out.mkdir(parents=True, exist_ok=True)
    # `import Lean` for the query itself: a unit may have only modules that
    # import Lean core alone, which does not bring the command elaborator in.
    src = "import Lean\n" + "".join(f"import {m}\n" for m in mods) + (
        "open Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n  for n in ["
        + ", ".join("`" + n for n in names) + "] do\n"
        "    match env.find? n with\n"
        "    | none => IO.println s!\"DECL {n} missing\"\n"
        "    | some ci =>\n"
        "      let kind := match ci with\n"
        "        | .thmInfo _ => \"theorem\" | .defnInfo _ => \"def\" | .axiomInfo _ => \"axiom\" | _ => \"other\"\n"
        "      let axs ← Lean.collectAxioms n\n"
        "      IO.println s!\"DECL {n} {kind} {ci.type.isProp} {axs.toList}\"\n")
    # One file per run: several units may be checked at the same time.
    query = out / f"Decls-{os.getpid()}.lean"
    query.write_text(src)
    try:
        run = subprocess.run(["lake", "env", "lean", str(query)], cwd=ROOT / "lean", capture_output=True, text=True)
    finally:
        query.unlink(missing_ok=True)
    facts = {}
    for line in run.stdout.split("\n"):
        m = re.match(r"DECL (\S+) (\w+)(?: (true|false) \[(.*)\])?$", line)
        if m:
            facts[m.group(1)] = (m.group(2), m.group(3) == "true", {a.strip() for a in (m.group(4) or "").split(",") if a.strip()})
    if run.returncode != 0 or set(facts) != set(names):
        return facts, (run.stdout + run.stderr)[-1500:]
    return facts, None


def lean_table(units, rows_of, facts):
    """The counts of the formalization by part, as the Markdown table the
    appendix on Lean shows. A declaration that several units name is counted
    once, with the first of them in reading order."""
    part_of, count, seen = {u["id"]: u["part"] for u in units}, {}, set()
    for u in units:
        c = count.setdefault(part_of[u["id"]], [0, 0, 0, 0]) if u["id"] in rows_of else None
        for what, names, mods, report, _, _ in rows_of.get(u["id"], []):
            c[3] += report == MATHONLY
            for decl in names:
                if decl in seen:
                    continue
                seen.add(decl)
                if report == STATED:
                    c[2] += 1
                else:
                    c[0] += 1
                    c[1] += decl in facts and "Classical.choice" not in facts[decl][2]
    lines = [LEANTABLE, "|---|---|---|---|---|"]
    lines += [f"| 第{CN0[part]}部分 | " + " | ".join(map(str, count[part])) + " |" for part in sorted(count)]
    lines.append("| 合计 | " + " | ".join(str(sum(c[i] for c in count.values())) for i in range(4)) + " |")
    return "\n".join(lines)


def shown_lean_table(t):
    """The table of counts as a text shows it, or None."""
    m = re.search(rf"^{re.escape(LEANTABLE)}\n(?:\|.*\n?)*", t, flags=re.M)
    return m.group(0).rstrip("\n") if m else None


def check_lean(units, done, only=None):
    """Every theorem of a formalized unit has a row in the table of its section
    Lean 形式化; every declaration a row names exists, in the module the row
    links to, and Lean's report of its axioms is the one the row gives."""
    errs, rows_of = [], {}
    for u in units:
        if not (done[u["id"]] and LEAN.get(u["id"])) or (only and u["id"] != only):
            continue
        t, name = read(u) or "", f"book/{u['file']}.md"
        if lean_section(t) is None:
            errs.append(f"{name}: no section {LEANHEAD}")
            continue
        rows = rows_of[u["id"]] = lean_rows(t)
        if not rows:
            errs.append(f"{name}: the section {LEANHEAD} has no table headed | 正文 | Lean 声明 | 文件 | 公理报告 |")
        covered = " ".join(r[0] for r in rows) + " "
        for th in theorems(t):
            if not re.search(rf"{re.escape(th['label'])}(?!\d)", covered):
                errs.append(f"{name}: {th['label']} has no row in the table of the section {LEANHEAD}")
        labels = {th["label"] for th in theorems(t)}
        for what, names, mods, report, c2, c3 in rows:
            m = re.match(r"(定理|引理|命题|推论|定义|习题) [\d.]+", what)
            if not m or (m.group(1) in ("定理", "引理", "命题", "推论") and m.group(0) not in labels):
                errs.append(f"{name}: the row `{what}` does not begin with a numbered block of this unit")
            if report == MATHONLY:
                if c2 != NOLEAN or c3 != NOLEAN:
                    errs.append(f"{name}: the row `{what}` has {MATHONLY}, so its other two cells must be {NOLEAN}")
            elif not names or not mods:
                errs.append(f"{name}: the row `{what}` names no declaration or links to no file under ../lean/")
            for mod in mods:
                if not (ROOT / "lean" / (mod.replace(".", "/") + ".lean")).exists():
                    errs.append(f"{name}: the row `{what}` links to lean/{mod.replace('.', '/')}.lean, which does not exist")
    if errs:
        return errs
    facts, trouble = lean_facts([r for rows in rows_of.values() for r in rows])
    if trouble:
        errs.append("Lean could not report on the declarations the units name (are their modules built? run `lake build` in lean/):\n" + trouble)
    n = proved = stated = 0
    for uid, rows in rows_of.items():
        name = f"book/{ {u['id']: u for u in units}[uid]['file'] }.md"
        for what, names, mods, report, _, _ in rows:
            for decl in names:
                n += 1
                if decl not in facts or facts[decl][0] == "missing":
                    errs.append(f"{name}: `{decl}` (row `{what}`) is not declared in {', '.join(mods)}")
                    continue
                kind, prop, axioms = facts[decl]
                said = set(re.findall(r"`([^`]+)`", report))
                if "sorryAx" in axioms:
                    errs.append(f"{name}: `{decl}` (row `{what}`) depends on sorryAx: an unfinished proof lies below it")
                if not decl.startswith(("AC.", "ACStrict.")):
                    errs.append(f"{name}: `{decl}` (row `{what}`) is not a declaration of this book's libraries AC and ACStrict")
                if report == STATED:
                    stated += 1
                    if not (kind == "def" and prop):
                        errs.append(f"{name}: `{decl}` is given as {STATED}, so it must be a `def … : Prop`; Lean says {kind}")
                    continue
                proved += 1
                if kind != "theorem":
                    errs.append(f"{name}: `{decl}` (row `{what}`) must be a theorem, or its report must be {STATED}; Lean says {kind}")
                elif report == NOAXIOM:
                    if axioms:
                        errs.append(f"{name}: `{decl}` is given as {NOAXIOM}; Lean reports {sorted(axioms)}")
                elif report.startswith("含 "):
                    if not said <= axioms:
                        errs.append(f"{name}: `{decl}` is given as {report}; Lean reports {sorted(axioms)}")
                elif said != axioms or not said:
                    errs.append(f"{name}: `{decl}` has the report `{report}`; Lean reports {sorted(axioms) or 'no axioms'} (write {NOAXIOM}, the exact list in backticks, or 含 `Classical.choice`)")
                if decl.startswith("ACStrict.") and "Classical.choice" in axioms:
                    errs.append(f"{name}: `{decl}` is in ACStrict and depends on Classical.choice")
    LAST.update(rows_of=rows_of, facts=facts)
    app = next((u for u in units if u["id"] == LEANAPP), None)
    if only is None and app and done[app["id"]] and shown_lean_table(read(app) or "") != lean_table(units, rows_of, facts):
        errs.append(f"book/{app['file']}.md: the table of counts is not the current one; run python3 scripts/book.py leantable")
    mathonly = sum(r[3] == MATHONLY for rows in rows_of.values() for r in rows)
    print(f"{len(rows_of)} units formalized: {n} declarations, {proved} proved, {stated} stated only; {mathonly} theorems with a mathematical statement only")
    return errs



def toc_text(units):
    out, part = ["# 选择公理：等价命题、推论与独立性", "", "目录。"], None
    for u in units:
        if u["part"] != part:
            part = u["part"]
            # A part is headed by its title, which its opening page carries, and the
            # heading links to that page. The appendices have no opening page.
            opener = next((v for v in units if v["kind"] == "part" and v["part"] == part), None)
            if opener is None:
                out += ["", "## 附录", ""]
            else:
                head = f"第{CN0[part]}部分：{opener['title']}"
                linked = (BOOK / f"{opener['file']}.md").exists()
                out += ["", f"## [{head}]({opener['file']}.md)" if linked else f"## {head}", ""]
        if u["kind"] == "part":
            continue
        exists = (BOOK / f"{u['file']}.md").exists()
        out.append(f"- [{name_of(u)}]({u['file']}.md)" if exists else f"- {name_of(u)}")
    return "\n".join(out) + "\n"


def write_pages(units, done):
    """The website publishes the finished units: write them, in reading order,
    into the `pages` key of book.config.ts. The changelog, which is not a unit,
    comes last."""
    cfg = ROOT / "book.config.ts"
    files = ", ".join([f'"{u["file"]}.md"' for u in units if done.get(u["id"])] + ['"changelog.md"'])
    text, n = re.subn(r"^  pages: \[.*\],$", f"  pages: [{files}],", cfg.read_text(), flags=re.M)
    if n != 1:
        sys.exit("book.config.ts has no single `pages: [...]` line")
    cfg.write_text(text)


def check_toc(units, done):
    p = BOOK / "README.md"
    print("book/README.md lists the units in reading order")
    return [] if p.exists() and p.read_text() == toc_text(units) else ["book/README.md is not the current table of contents; run python3 scripts/book.py toc"]


# ---- reports ---------------------------------------------------------------

def outline_folder():
    """The folder outside the repository that holds the outline (OUTLINE.md) and a
    book/units.toml giving each unit's lines in it, or None if there is none."""
    p = pathlib.Path(os.environ.get("BIB") or "../bib/axiom-of-choice")
    p = (p if p.is_absolute() else ROOT / p).resolve()
    return p if (p / "OUTLINE.md").is_file() and (p / "book" / "units.toml").is_file() else None


def brief(units, done, uid):
    byid = {u["id"]: u for u in units}
    u = byid[uid]
    print(f"== {name_of(u)} (book/{u['file']}.md, {u['kind']}, part {u['part']}): {'done' if done[uid] else 'not done'}")
    folder = outline_folder()
    if folder:
        entry = {v["id"]: v for v in tomllib.loads((folder / "book" / "units.toml").read_text())["unit"]}.get(uid, {})
        outline = (folder / "OUTLINE.md").read_text().split("\n")
        if entry.get("outline"):
            first, last = entry["outline"]
            print(f"\n== the unit's entry in the outline: {folder / 'OUTLINE.md'}, lines {first} to {last}")
            print("\n".join(outline[first - 1:last]))
        if entry.get("errata") and "## 勘误" in outline:
            print("\n== 勘误 (corrections to the entry; they take precedence)")
            for line in outline[outline.index("## 勘误"):]:
                m = re.match(r"(\d+)\. ", line)
                if m and int(m.group(1)) in entry["errata"]:
                    print(line)
    print("\n== figures planned for the unit (book/units.toml)")
    for p in u["planned"] or [{"desc": "none"}]:
        print(f"- {p['desc']}")
    print("\n== what written units already say about this unit")
    ptr, found = pointer(u), False
    for v in units:
        t = read(v)
        if v["id"] == uid or t is None:
            continue
        for _, para in paragraphs(t):
            for s in re.split(r"(?<=。)", para.replace("\n", " ")):
                if re.search(ptr, s) or re.search(rf"(定理|引理|命题|推论|定义|例|图|习题) {re.escape(uid)}\.\d", s):
                    print(f"- {v['id']}: {s.strip()[:220]}")
                    found = True
    if not found:
        print("- nothing yet")
    print("\n== units that are written (numbered references may point only to these)")
    print(" ".join(v["id"] for v in units if read(v) is not None))


def show_theorems(units, uid):
    u = {v["id"]: v for v in units}[uid]
    for th in theorems(read(u) or ""):
        how = "完整证明" if th["proof"] else ("证明思路" if th["idea"] else "没有证明也没有思路")
        print(f"### {th['label']} {th['title']}  [{how}]\n{th['statement']}\n")


def sheet(units, uid):
    """Contact sheets of a unit's figures, six a sheet."""
    u = {v["id"]: v for v in units}[uid]
    figs = [(alt.split(" ")[1] if alt.startswith("图 ") else "", m.group(1)) for alt, src in images(read(u) or "") if (m := FIGSRC.fullmatch(src))]
    out = ROOT / ".cache" / "sheets"
    out.mkdir(parents=True, exist_ok=True)
    for old in out.glob(f"{u['file']}-*"):
        old.unlink()
    for k in range(0, len(figs), 6):
        cells = [f"\\includegraphics[width=180mm,height=105mm,keepaspectratio]{{{fig}.pdf}}\\par\\smallskip\\texttt{{{num} {fig}}}" for num, fig in figs[k:k + 6]]
        body = ""
        for i in range(0, len(cells), 2):
            pair = cells[i:i + 2] + [""] * (2 - len(cells[i:i + 2]))
            body += " &\n".join(f"\\parbox[c]{{182mm}}{{\\centering {c}}}" for c in pair) + " \\\\[6mm]\n"
        name = f"{u['file']}-{k // 6 + 1}"
        (out / f"{name}.tex").write_text("\\documentclass[border=3mm]{standalone}\n\\usepackage{graphicx}\n\\begin{document}\n"
                                         "\\begin{tabular}{@{}c@{\\hspace{6mm}}c@{}}\n" + body + "\\end{tabular}\n\\end{document}\n")
        run = subprocess.run(["tectonic", "-X", "compile", "-Z", f"search-path={ROOT / 'figures' / 'pdf'}", "--outdir", str(out), str(out / f"{name}.tex")], capture_output=True, text=True)
        if run.returncode != 0:
            sys.exit(run.stderr[-800:])
        subprocess.run(["pdftocairo", "-png", "-r", "100", "-singlefile", str(out / f"{name}.pdf"), str(out / name)], check=True)
        print(out / f"{name}.png")
    if not figs:
        print(f"{uid} has no figures")


CHECKS = {"units": None, "theorems": check_theorems, "figures": check_figures, "refs": check_refs,
          "terms": check_terms, "text": check_text, "toc": check_toc, "lean": check_lean}


def skim(units, uid):
    """The opening of a unit and the order of its blocks and figures, to judge by eye
    whether it starts from something a newcomer can picture and whether an example
    or figure stands before each core definition and main theorem."""
    u = {v["id"]: v for v in units}[uid]
    t = read(u) or ""
    paras = [p for p in re.split(r"\n\s*\n", strip_code(t)) if p.strip() and not p.startswith("#")]
    print("== opening")
    for para in paras[:3]:
        print(para.strip()[:700], "\n")
    print("== order of headings, blocks and figures")
    fence = False
    for i, line in enumerate(t.split("\n")):
        if line.startswith("```"):
            fence = not fence
        if fence:
            continue
        m = BLOCK.match(line)
        if line.startswith("## ") or line.startswith("### "):
            print(f"{i + 1:5} {line[:60]}")
        elif m and m.group(1) in KINDWORD and m.group(1) != "exercise":
            lab = re.search(r'label="([^"]*)"', m.group(2))
            tit = re.search(r'title="([^"]*)"', m.group(2))
            print(f"{i + 1:5}     {lab.group(1) if lab else '?'}  {(tit.group(1) if tit else '')[:40]}")
        elif line.startswith("![图 "):
            print(f"{i + 1:5}     {line[2:line.index(' ', 4)] if ' ' in line[4:] else line[2:12]}  (figure)")
    ex = [x for x in blocks(t) if x[1] == "exercise"]
    han = len(re.findall("[\u4e00-\u9fff]", t))  # outside the f-string: no backslash in one before Python 3.12
    print(f"exercises: {len(ex)}; Han characters: {han}")


def run_checks(names, units, done, order):
    errs = []
    for name in names:
        if name not in CHECKS:
            sys.exit(f"unknown check {name} (known: {' '.join(CHECKS)})")
        errs += check_units(units, done, order) if name == "units" else CHECKS[name](units, done)
    return errs


def main(argv):
    if len(argv) < 2:
        sys.exit(__doc__)
    cmd, units = argv[1], load_units()
    p = ROOT / "PROGRESS.md"
    if cmd == "toc":
        (BOOK / "README.md").write_text(toc_text(units))
        return
    if cmd == "done":
        s, n = re.subn(rf"^- \[ \] {re.escape(argv[2])} ", f"- [x] {argv[2]} ", p.read_text(), flags=re.M)
        if n != 1:
            sys.exit(f"PROGRESS.md has no open line for {argv[2]}")
        p.write_text(s)
        write_pages(units, load_progress()[0])
        return
    if cmd == "lean":
        s, n = re.subn(rf"^(- \[x\] {re.escape(argv[2])} .*)Lean \[ \]", r"\1Lean [x]", p.read_text(), flags=re.M)
        if n != 1:
            sys.exit(f"PROGRESS.md has no finished unit {argv[2]} with an open `Lean [ ]`")
        p.write_text(s)
        return
    done, order = load_progress()
    if cmd == "pages":
        write_pages(units, done)
        return
    if cmd == "leantable":
        app = next(u for u in units if u["id"] == LEANAPP)
        done[app["id"]] = False  # the table itself is not checked in this run
        errs = check_lean(units, done)
        if errs or not LAST:
            sys.exit("\n".join(errs) or "nothing is formalized")
        table, f = lean_table(units, LAST["rows_of"], LAST["facts"]), BOOK / f"{app['file']}.md"
        old = shown_lean_table(f.read_text()) if f.exists() else None
        if old is not None and old != table:
            f.write_text(f.read_text().replace(old, table))
        print(table)
        return
    if cmd == "check":
        errs = run_checks(argv[2:] or list(CHECKS), units, done, order)
        if errs:
            print("\n".join(errs))
            sys.exit(1)
    elif cmd == "try":
        u = {v["id"]: v for v in units}[argv[2]]
        done[u["id"]] = True
        formal = lean_section(read(u) or "") is not None
        if formal:
            LEAN[u["id"]] = True
        errs = [e for e in run_checks([c for c in CHECKS if c not in ("toc", "lean")], units, done, order) if f"book/{u['file']}.md" in e or f" {u['id']} " in e]
        if formal:
            errs += check_lean(units, done, only=u["id"])
        print("\n".join(errs) if errs else f"{u['id']}: nothing to report")
        sys.exit(1 if errs else 0)
    elif cmd == "brief":
        brief(units, done, argv[2])
    elif cmd == "theorems":
        show_theorems(units, argv[2])
    elif cmd == "skim":
        skim(units, argv[2])
    elif cmd == "sheet":
        sheet(units, argv[2])
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv)
