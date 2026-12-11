#!/usr/bin/env python3
"""Relation graph: a data file to a TikZ figure laid out by Graphviz.

    python3 relgraph.py DATA.toml OUT.tex --preamble SRC_DIR [--dot OUT.dot]

The data file (format in figures/README.md) lists nodes and edges. The
script

  1. typesets every node label and edge note once with the book's preamble
     (tectonic) and reads off their sizes, so that the layout knows the boxes
     the figure will draw;
  2. hands nodes of exactly those sizes to `dot`, which returns the node
     centres and the edge splines (-Tjson);
  3. writes a TikZ picture that draws the nodes, the splines and a legend
     with the styles of figures/src/preamble.tex (relnode, relmain, relfull,
     relidea, relnote).

dot is used for the layout only; nothing it renders reaches the figure.
Every length is in big points (bp, 1/72 in), the unit of dot.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import tomllib

PROOFS = ("full", "idea")
LEGEND = {
    "main": "本章完整证明的主循环",
    "full": "本章给出完整证明",
    "idea": "只给证明思路，完整证明见文献",
}
CM = 72 / 2.54  # bp per cm
PT = 72 / 72.27  # bp per TeX pt


def die(msg):
    raise SystemExit(f"relgraph: {msg}")


def load(path):
    try:
        with open(path, "rb") as f:
            data = tomllib.load(f)
    except tomllib.TOMLDecodeError as e:
        die(f"{path}: {e}")
    if data.get("kind") != "relgraph":
        die(f"{path}: kind must be \"relgraph\"")
    nodes, edges = data.get("node", []), data.get("edge", [])
    if not nodes:
        die(f"{path}: no [[node]]")
    ids = set()
    for n in nodes:
        nid = n.get("id")
        if not isinstance(nid, str) or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", nid):
            die(f"{path}: node id {nid!r} must be a letter followed by letters, digits or _")
        if nid in ids:
            die(f"{path}: node id {nid} appears twice")
        ids.add(nid)
        if not isinstance(n.get("label"), str) or not n["label"].strip():
            die(f"{path}: node {nid} has no label")
        if "theorem" in n and not isinstance(n["theorem"], str):
            die(f"{path}: node {nid}: theorem must be a string such as \"6.1\"")
        if "rank" in n and not isinstance(n["rank"], int):
            die(f"{path}: node {nid}: rank must be an integer")
    seen = set()
    for e in edges:
        a, b = e.get("from"), e.get("to")
        for end in (a, b):
            if end not in ids:
                die(f"{path}: edge {a} -> {b}: unknown node {end!r}")
        if (a, b) in seen:
            die(f"{path}: edge {a} -> {b} appears twice")
        seen.add((a, b))
        if e.get("proof") not in PROOFS:
            die(f"{path}: edge {a} -> {b}: proof must be \"full\" or \"idea\", not {e.get('proof')!r}")
        if e.get("main") and e["proof"] != "full":
            die(f"{path}: edge {a} -> {b}: a main edge has a full proof")
    return data, nodes, edges


def style(e):
    return "main" if e.get("main") else e["proof"]


def merge(edges):
    """One double-headed edge for a pair proved both ways in the same style."""
    out, used = [], set()
    index = {(e["from"], e["to"]): e for e in edges}
    for e in edges:
        key = (e["from"], e["to"])
        if key in used:
            continue
        back = index.get((e["to"], e["from"]))
        if back and style(back) == style(e) and not e.get("note") and not back.get("note"):
            used.add((e["to"], e["from"]))
            out.append(dict(e, both=True))
        else:
            out.append(dict(e, both=False))
        used.add(key)
    return out


def node_text(n):
    text = n["label"]
    if n.get("theorem"):
        text += r"\\{\footnotesize (" + n["theorem"] + ")}"
    return text


def measure(items, preamble):
    """Sizes in bp of TikZ nodes: items is a list of (key, style, text)."""
    lines = [r"\input{preamble.tex}", r"\begin{document}", r"\begin{tikzpicture}", r"\makeatletter",
             r"\newwrite\dimout\immediate\openout\dimout=\jobname.dims\relax"]
    for i, (_, sty, text) in enumerate(items):
        lines += [
            rf"\node[{sty}] (m{i}) at (0,{-2 * i}) {{{text}}};",
            rf"\pgfpointanchor{{m{i}}}{{north east}}\pgf@xa=\pgf@x\pgf@ya=\pgf@y",
            rf"\pgfpointanchor{{m{i}}}{{south west}}\advance\pgf@xa by-\pgf@x\advance\pgf@ya by-\pgf@y",
            rf"\immediate\write\dimout{{m{i} \the\pgf@xa\space\the\pgf@ya}}",
        ]
    lines += [r"\immediate\closeout\dimout", r"\makeatother", r"\end{tikzpicture}", r"\end{document}", ""]
    with tempfile.TemporaryDirectory(prefix="relgraph.") as tmp:
        tex = os.path.join(tmp, "measure.tex")
        with open(tex, "w", encoding="utf-8") as f:
            f.write("\n".join(lines))
        r = subprocess.run(["tectonic", "-X", "compile", "-Z", f"search-path={preamble}",
                            "--keep-intermediates", "--outdir", tmp, tex],
                           cwd=preamble, capture_output=True, text=True)
        if r.returncode != 0:
            errors = [l for l in r.stderr.splitlines() if l.startswith("error")]
            die("typesetting the labels failed:\n  " + "\n  ".join(errors or r.stderr.splitlines()[-10:]))
        if "Missing character" in r.stderr:
            die("a label has a character the fonts do not have:\n" + r.stderr)
        with open(os.path.join(tmp, "measure.dims"), encoding="utf-8") as f:
            dims = {}
            for line in f:
                key, w, h = line.split()
                dims[key] = (float(w.rstrip("pt")) * PT, float(h.rstrip("pt")) * PT)
    return {key: dims[f"m{i}"] for i, (key, _, _) in enumerate(items)}


def html_box(w, h, pad=6):
    """An empty edge label of the given size plus `pad` bp on every side:
    dot keeps the room free, and the edges keep that distance from the note."""
    return (f'<<table border="0" cellborder="0" cellpadding="0" cellspacing="0" fixedsize="true" '
            f'width="{round(w + 2 * pad)}" height="{round(h + 2 * pad)}"><tr><td></td></tr></table>>')


def dot_source(graph, nodes, edges, sizes):
    g = {
        "rankdir": graph.get("rankdir", "TB"),
        "nodesep": graph.get("nodesep", 0.4) / 2.54,
        "ranksep": graph.get("ranksep", 0.7) / 2.54,
        "splines": "spline",
    }
    out = ["digraph G {",
           "  graph [" + ", ".join(f'{k}="{v}"' for k, v in g.items()) + "];",
           '  node [shape=box, style=rounded, fixedsize=true, label=""];',
           "  edge [dir=none];"]
    for n in nodes:
        w, h = sizes["n:" + n["id"]]
        out.append(f'  {n["id"]} [width={w / 72:.4f}, height={h / 72:.4f}];')
    ranked = [n for n in nodes if "rank" in n]
    every = len(ranked) == len(nodes)
    ranks = sorted({n["rank"] for n in ranked})
    for r in ranks:
        members = [n["id"] for n in ranked if n["rank"] == r]
        out.append("  { rank=same; " + "; ".join(members) + "; }")
    if every:
        # Every node has a rank: the rows and the order within a row follow
        # the data alone. Invisible edges fix the order of the rows and, within
        # a row, the left-to-right order of the data file; the drawn edges
        # then do not constrain the layout.
        rows = [[n["id"] for n in nodes if n["rank"] == r] for r in ranks]
        for row0, row1 in zip(rows, rows[1:]):
            out.append(f"  {row0[0]} -> {row1[0]} [style=invis, weight=0];")
        for row in rows:
            for a, b in zip(row, row[1:]):
                out.append(f"  {a} -> {b} [style=invis, weight=0];")
    # With ranks given, dot gets every edge pointing down, or to the right
    # within a row, so that no edge contradicts the rows; the drawing turns
    # the reversed ones back (tikz below).
    key = {n["id"]: (n.get("rank", 0), i) for i, n in enumerate(nodes)}
    for i, e in enumerate(edges):
        a, b = e["from"], e["to"]
        e["reversed"] = every and key[a] > key[b]
        if e["reversed"]:
            a, b = b, a
        attrs = [f'id="e{i}"']
        if e.get("main"):
            attrs.append("weight=4")
        if e.get("note"):
            attrs.append("label=" + html_box(*sizes[f"e:{i}"]))
        out.append(f'  {a} -> {b} [{", ".join(attrs)}];')
    out.append("}")
    return "\n".join(out) + "\n"


def layout(src):
    r = subprocess.run(["dot", "-Tjson"], input=src, capture_output=True, text=True)
    if r.returncode != 0:
        die("dot failed:\n" + r.stderr)
    return json.loads(r.stdout)


def points(pos):
    """The spline control points of an edge's pos attribute."""
    pts = []
    for tok in pos.split():
        if tok.startswith(("e,", "s,")):
            continue
        x, y = tok.split(",")
        pts.append((float(x), float(y)))
    return pts


def f(v):
    s = f"{v:.2f}".rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def tikz(data, nodes, edges, sizes, g, name):
    graph = data.get("graph", {})
    legend = dict(LEGEND, **data.get("legend", {}))
    objs = {o["_gvid"]: o for o in g.get("objects", [])}
    pos = {o["name"]: tuple(map(float, o["pos"].split(","))) for o in objs.values() if "pos" in o}
    edge_pos = {}
    for e in g.get("edges", []):
        if "id" in e:
            edge_pos[e["id"]] = (points(e["pos"]), e.get("lp"))

    out = [f"% Generated by tools/relgraph.py from data/{name}.toml. Do not edit: change the data.",
           r"\input{preamble.tex}", r"\begin{document}", r"\begin{tikzpicture}[x=1bp, y=1bp]"]
    for n in nodes:
        x, y = pos[n["id"]]
        w, h = sizes["n:" + n["id"]]
        out.append(rf"\node[relnode, minimum width={f(w)}bp, minimum height={f(h)}bp] ({n['id']}) "
                   rf"at ({f(x)},{f(y)}) {{{node_text(n)}}};")
    # Lighter styles first, so that a heavier line lies on top where two cross.
    order = {"idea": 0, "full": 1, "main": 2}
    for i, e in sorted(enumerate(edges), key=lambda ie: (order[style(ie[1])], ie[0])):
        pts, lp = edge_pos[f"e{i}"]
        if e["reversed"]:
            pts = pts[::-1]
        if len(pts) < 4 or (len(pts) - 1) % 3:
            die(f"unexpected spline for {e['from']} -> {e['to']}: {pts}")
        path = f"({f(pts[0][0])},{f(pts[0][1])})"
        for k in range(1, len(pts), 3):
            (x1, y1), (x2, y2), (x3, y3) = pts[k:k + 3]
            path += f" .. controls ({f(x1)},{f(y1)}) and ({f(x2)},{f(y2)}) .. ({f(x3)},{f(y3)})"
        arrow = "<->" if e["both"] else "->"
        out.append(rf"\draw[rel{style(e)}, {arrow}] {path};")
        if e.get("note"):
            x, y = map(float, lp.split(","))
            out.append(rf"\node[relnote] at ({f(x)},{f(y)}) {{{e['note']}}};")
    # The legend: one row per line style the figure uses, below the graph.
    if graph.get("legend", True):
        x0, y0 = (float(v) for v in g["bb"].split(",")[:2])
        used = [s for s in ("main", "full", "idea") if any(style(e) == s for e in edges)]
        y = y0 - 22
        for s in used:
            out.append(rf"\draw[rel{s}, ->] ({f(x0)},{f(y)}) -- ++(30,0);")
            out.append(rf"\node[anchor=west, font=\footnotesize] at ({f(x0 + 36)},{f(y)}) {{{legend[s]}}};")
            y -= 15
    out += [r"\end{tikzpicture}", r"\end{document}", ""]
    return "\n".join(out)


def main():
    ap = argparse.ArgumentParser(description="Relation graph from a data file.")
    ap.add_argument("data")
    ap.add_argument("out")
    ap.add_argument("--preamble", required=True, help="the directory of preamble.tex")
    ap.add_argument("--dot", help="also write the dot source here")
    a = ap.parse_args()
    name = os.path.splitext(os.path.basename(a.data))[0]
    data, nodes, edges = load(a.data)
    edges = merge(edges)
    items = [("n:" + n["id"], "relnode", node_text(n)) for n in nodes]
    items += [(f"e:{i}", "relnote", e["note"]) for i, e in enumerate(edges) if e.get("note")]
    sizes = measure(items, os.path.abspath(a.preamble))
    src = dot_source(data.get("graph", {}), nodes, edges, sizes)
    if a.dot:
        with open(a.dot, "w", encoding="utf-8") as fh:
            fh.write(src)
    g = layout(src)
    with open(a.out, "w", encoding="utf-8") as fh:
        fh.write(tikz(data, nodes, edges, sizes, g, name))


if __name__ == "__main__":
    main()
