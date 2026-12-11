// The cover art, computed rather than drawn.
//
//   one from each   A row of sets runs to the right and never ends: each set is
//                   a capsule with a few elements in it, and the capsules shrink
//                   toward a point at the edge, as far-off things do. In every
//                   set one element is marked with a vermilion square, and a
//                   dashed vermilion line joins the marked elements. The line has
//                   no pattern, since no rule says which element to take. That
//                   line is a choice function, drawn in the color and the shapes
//                   the figures of the book use for a choice made without a rule.
//
// The title, subtitle and author are HTML laid over the art (site/index.md), so
// they use the book's fonts and stay text. The art is drawn on light paper and
// the stylesheet turns it for the dark theme.

import { rng } from "bookkit/figures/lib/random.ts";

const W = 400, H = 600;
const PAPER = "#f4f4f4", INK = "#1f2328";
export const CHOICE = "#d9412b"; // the vermilion of figures/src/preamble.tex

const f = (n: number) => n.toFixed(2);

export function coverArt(seed = 1904): string {
  const r = rng(seed);
  // Each set is `ratio` times the one before it, so the row has a limit: the
  // point (endX, midY), which no set reaches.
  const ratio = 0.865, x0 = 30, endX = 374, midY = 432;
  const step0 = (endX - x0) * (1 - ratio), w0 = step0 * 0.74, h0 = 262;
  const sets: string[] = [], rest: string[] = [], marks: string[] = [];
  const path: string[] = [];
  let x = x0, last = 0;
  for (let i = 0, s = 1; s * w0 > 0.5; i++, s *= ratio) {
    const w = w0 * s, h = h0 * s, top = midY - h / 2, cx = x + w / 2;
    sets.push(`<rect x="${f(x)}" y="${f(top)}" width="${f(w)}" height="${f(h)}" rx="${f(w / 2)}" fill="${PAPER}" stroke="${INK}" stroke-opacity="${f(Math.max(0.3, 0.72 * Math.sqrt(s)))}" stroke-width="${f(Math.max(0.45, 1.35 * s))}"/>`);
    // The elements stand at even heights with a little disorder, and the marked
    // one is drawn at random, but never at the height marked in the set before,
    // so the line through the marks keeps turning.
    const n = i < 10 ? 4 + Math.floor(r() * 3) : 3;
    const pad = w * 0.62, room = h - 2 * pad;
    const ys = Array.from({ length: n }, (_, k) => top + pad + ((k + 0.5 + (r() - 0.5) * 0.5) / n) * room);
    let pick = Math.floor(r() * n);
    if (Math.abs(ys[pick] - last) < h * 0.16) pick = (pick + 1 + Math.floor(r() * (n - 1))) % n;
    last = ys[pick];
    ys.forEach((y, k) => {
      if (k !== pick) rest.push(`<circle cx="${f(cx)}" cy="${f(y)}" r="${f(Math.max(0.5, 2.5 * s))}" fill="${INK}" fill-opacity="0.34"/>`);
    });
    const q = Math.max(1.1, 9.4 * s);
    marks.push(`<rect x="${f(cx - q / 2)}" y="${f(ys[pick] - q / 2)}" width="${f(q)}" height="${f(q)}" rx="${f(q * 0.14)}" fill="${CHOICE}"/>`);
    path.push(`${f(cx)} ${f(ys[pick])}`);
    x += step0 * s;
  }
  return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${W} ${H}" preserveAspectRatio="xMidYMid slice">
<rect width="${W}" height="${H}" fill="${PAPER}"/>
<g>${sets.join("")}</g>
<g>${rest.join("")}</g>
<path d="M${path.join(" L")} L${endX} ${midY}" fill="none" stroke="${CHOICE}" stroke-width="1.5" stroke-dasharray="5 3.5" stroke-linejoin="round" stroke-linecap="round"/>
<g>${marks.join("")}</g>
</svg>
`;
}
