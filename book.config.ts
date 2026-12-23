// The website of the book, built by bookkit: the engine in a checkout beside
// this repository (../bookkit), whose README documents every key below.
//
//   make site      build _site/ from the last commit
//   make dev       build the working tree and serve it

import { cpSync, existsSync, readFileSync } from "node:fs";
import { defineBook } from "bookkit/config.ts";

// The parts of the book with their pages, read from a table of contents: each
// `## ` heading there, which links to the part's opening page, and the pages
// linked under it. The Chinese edition reads
// book/README.md. The English edition, whose pages are under en/ in the site,
// reads en/README.md, the same list with English names (tools/en/titles.py
// writes it); "：" and ": " part a part's number from its name.
interface Part { name: string; title: string; opener?: string; pages: Set<string> }
interface Toc { parts: Part[]; sep: string; dir: string }
function readToc(file: string, sep: string, dir: string): Toc {
  const parts: Part[] = [];
  for (const line of readFileSync(new URL(file, import.meta.url), "utf8").split("\n")) {
    const head = /^## (?:\[(.+)\]\((\w+)\.md\)|(.+))$/.exec(line), link = /^- \[.*\]\((\w+)\.md\)$/.exec(line);
    if (head) {
      const [name, title = ""] = (head[1] ?? head[3]).split(sep);
      parts.push({ name, title, opener: head[2] && `${head[2]}.html`, pages: new Set() });
    } else if (link) parts.at(-1)?.pages.add(`${link[1]}.html`);
  }
  return { parts, sep, dir };
}
// The animated explainer pages, which the introductions of chapters 1 and 6
// link to: one page for each edition, written beside the edition's pages as
// animation/index.html, with the fonts the two share.
const here = (path: string) => new URL(path, import.meta.url).pathname;
function animation(ctx: { out: string }): void {
  cpSync(here("./site/animation/zh.html"), `${ctx.out}/animation/index.html`);
  cpSync(here("./site/animation/en.html"), `${ctx.out}/en/animation/index.html`);
  cpSync(here("./site/animation/fonts"), `${ctx.out}/animation/fonts`, { recursive: true });
}
const EN_AUTHOR = "Changkun Ou";
const tocs: Record<string, Toc> = {
  zh: readToc("./book/README.md", "：", ""),
  en: existsSync(new URL("./en/README.md", import.meta.url)) ? readToc("./en/README.md", ": ", "en/") : readToc("./book/README.md", "：", "en/"),
};
const items = (list: string) => list.match(/<li>.*?<\/li>/gs) ?? [];
const hrefOf = (li: string, toc: Toc) => {
  const href = /href="(?:@@ROOT@@)?([^"#]+)"/.exec(li)?.[1] ?? "";
  return toc.dir && href.startsWith(toc.dir) ? href.slice(toc.dir.length) : href;
};
const partOf = (li: string, toc: Toc) => toc.parts.find((p) => p.pages.has(hrefOf(li, toc)));
const openerOf = (li: string, toc: Toc) => toc.parts.find((p) => p.opener === hrefOf(li, toc));
// The pages of a list by part: the chapters, and the opening page if the list has it.
const byPart = (lis: string[], toc: Toc) => toc.parts
  .map((part) => ({ part, lis: lis.filter((li) => partOf(li, toc) === part), opener: lis.find((li) => openerOf(li, toc) === part) }))
  .filter((g) => g.lis.length || g.opener);
const current = (li?: string) => !!li?.includes("aria-current");

// The engine lists the pages of a book of plain notes in one run. This book
// has parts, so the sidebar and the contents on the landing page group the
// pages under them, in the markup the engine writes for a book with parts:
// in the sidebar a part opens when the reader is on one of its pages, and a
// part's name links to its opening page.
function withParts(html: string, _page: unknown, ed: { lang: string }): string {
  const toc = tocs[ed.lang] ?? tocs.zh;
  const out = html
    // The table of a unit's section on formalization gets a class of its own, so
    // that its first and last columns can stay on one line (site/book.css).
    .replace(/<table>(?=\s*<thead>\s*<tr>\s*<th[^>]*>(?:正文|Text)<\/th>\s*<th[^>]*>(?:Lean 声明|Lean declaration)<\/th>)/g, '<table class="lean-decls">')
    // The engine closes up the space between two Chinese characters, which in
    // a page's heading is the space between a unit's number and its title.
    .replace(/(<h1 id="top">(?:第 [\d.]+ [章节]|第[零一二三四五六七八九]部分|附录[一二三四五六七八九十]+))(?=[^ <])/, "$1 ")
    .replace(/<ol class="nav-list nav-front">(.*?)<\/ol>/s, (_, list: string) => {
      const lis = items(list);
      // Outside the parts: the landing page opens the sidebar, the changelog closes it.
      const outside = lis.filter((li) => !partOf(li, toc) && !openerOf(li, toc)), last = outside.filter((li) => hrefOf(li, toc) === "changelog.html");
      return `<ol class="nav-list nav-front">${outside.filter((li) => !last.includes(li)).join("")}</ol>` + byPart(lis, toc).map(({ part, lis, opener }) => {
        const name = `${part.name}${part.title && `${toc.sep}${part.title}`}`;
        const head = opener
          ? `<a class="nav-part-link" href="@@ROOT@@${toc.dir}${part.opener}"${current(opener) ? ` aria-current="page"` : ""}>${name}</a>`
          : `<span class="nav-part-link">${name}</span>`;
        return `<details class="nav-part"${current(opener) || lis.some(current) ? " open" : ""}><summary>${head}</summary><ol class="nav-list">${lis.join("")}</ol></details>`;
      }).join("") + (last.length ? `<ol class="nav-list nav-back">${last.join("")}</ol>` : "");
    })
    .replace(/(<nav class="book-toc"[^>]*>)<section class="bt-part"><ol>(.*?)<\/ol><\/section>/s, (_, open: string, list: string) =>
      open + byPart(items(list), toc).map(({ part, lis, opener }) => {
        const head = `<span class="bt-num">${part.name}</span>${part.title}`;
        return `<section class="bt-part"><h3>${opener ? `<a href="@@ROOT@@${toc.dir}${part.opener}">${head}</a>` : head}</h3><ol>${lis.join("")}</ol></section>`;
      }).join("\n"));
  // The footer names the author as footer.author has it; the English edition
  // names him in English.
  return ed.lang === "en" ? out.replace(/(<a class="foot-author"[^>]*>)欧长坤(<\/a>)/, `$1${EN_AUTHOR}$2`) : out;
}

export default defineBook({
  bookkit: "716ef7d1ad06ba473e1a6e6ace50d7f9c2fdae01",
  lang: "zh",
  title: "选择公理",
  subtitle: "等价命题、推论与独立性",
  author: "欧长坤",
  url: "https://changkun.de/axiom-of-choice/",
  // The finished units in reading order, as they are in book/ (written by
  // scripts/book.py when a unit is marked done). The landing page is site/index.md.
  content: "book",
  // The English edition: the same pages read from en/, written under en/ in
  // the site (docs/en/STYLE.md says how a page is translated). A page en/ lacks
  // is the Chinese page, marked as not translated.
  translations: {
    en: { content: "en", home: "site/index.en.md", title: "The Axiom of Choice", subtitle: "Equivalents, Consequences, and Independence", author: EN_AUTHOR },
  },
  checks: { translated: false },
  pages: ["part0.md", "sec01.md", "sec02.md", "sec03.md", "sec04.md", "sec05.md", "sec06.md", "part1.md", "ch01.md", "ch02.md", "ch03.md", "ch04.md", "part2.md", "ch05.md", "ch06.md", "ch07.md", "part3.md", "ch08.md", "ch09.md", "ch10.md", "ch11.md", "ch12.md", "ch13.md", "ch14.md", "part4.md", "ch15.md", "ch16.md", "ch17.md", "ch18.md", "ch19.md", "part5.md", "ch20.md", "ch21.md", "ch22.md", "ch23.md", "ch24.md", "ch25.md", "ch26.md", "part6.md", "ch27.md", "ch28.md", "ch29.md", "part7.md", "ch30.md", "ch31.md", "ch32.md", "ch33.md", "ch34.md", "part8.md", "ch35.md", "ch36.md", "ch37.md", "ch38.md", "ch39.md", "part9.md", "ch40.md", "ch41.md", "ch42.md", "ch43.md", "ch44.md", "ch45.md", "ch46.md", "app01.md", "app02.md", "app03.md", "app04.md", "app05.md", "app06.md", "app07.md", "app08.md", "app09.md", "app10.md", "app11.md", "changelog.md"],
  home: "site/index.md",
  // The cover art (assets/cover-art.svg), which the landing page shows with the
  // title laid over it, and the directory of the link-preview image.
  cover: "site/cover.ts",
  assets: "site",
  hooks: { html: withParts, write: animation },
  // The book's own styles: the quotation that opens a part.
  css: ["site/book.css"],
  // A link from a chapter to a file of this repository (the Lean sources under
  // lean/) becomes a page of the site showing the file.
  sources: true,
  // The figures are placed into the page as markup, so the theme reaches them,
  // and each opens large with pan and zoom.
  images: { inline: true, captions: true, zoom: true },
  // A comma, a full stop or a parenthesis stays on the line of the formula it touches.
  math: { mark: 24 },
  // The book states one axiom in a block of its own.
  callouts: { axiom: { label: "Axiom" } },
  i18n: { zh: { callout: { axiom: "公理" } } },
  header: { logo: "site/logo.svg", repo: false },
  // The accent is the teal that marks what a rule or a formula determines.
  theme: { accent: "#0b7a82", "accent-ink": "#095e65", "accent-soft": "#e6f3f4", dark: { accent: "#5cc8d1", "accent-ink": "#8adbe2", "accent-soft": "#15292b" } },
  footer: {
    license: false,
    stats: false,
    source: false,
    author: { name: "欧长坤", url: "https://changkun.de" },
    org: { name: "Latere AI", url: "https://latere.ai", mark: "site/latere-mark.svg" },
  },
});
