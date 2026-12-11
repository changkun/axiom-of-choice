# The book: its checks, its figures, and its website. The website is built by
# bookkit, the engine in a checkout beside this repository (see book.config.ts),
# and published at changkun.de/axiom-of-choice. A published build reads the last
# commit, never the working tree.
#
#   make check     the repository check (scripts/check.sh)
#   make figures   rebuild figures/svg and figures/pdf from their sources
#   make figures-en  compile the English figures into figures/en (docs/en/FIGURES.md)
#   make dev      build the working tree, serve http://localhost:4400, rebuild on change
#   make site      build _site/ from the last commit
#   make sitecheck load every page in a browser, sweep the widths, test the fixed header
#   make deploy    check the last commit, build from it, check the site, push
#                  that commit to main on GitHub, publish

HOST ?= changkunde
DEST ?= /www/changkun.de/axiom-of-choice/
BASE ?= /axiom-of-choice/
SNAPSHOT ?= .cache/snapshot
BOOKKIT = node node_modules/bookkit/bin/bookkit.ts

check:
	./scripts/check.sh

figures:
	./figures/build.sh

# Every figure whose strings all have English in figures/en/strings.tsv, compiled
# from the Chinese source into figures/en/pdf and figures/en/svg.
figures-en:
	python3 tools/en/figures.py build --ready

node_modules: package.json
	npm install

dev: node_modules
	npm run dev

# A copy of the last commit, with the installed engine linked in. The commit
# is written down, so that what is pushed is what was checked and built even
# if another commit lands meanwhile.
snapshot: node_modules
	/bin/rm -rf $(SNAPSHOT) && mkdir -p $(SNAPSHOT)
	git rev-parse HEAD > $(SNAPSHOT).commit
	git archive $$(cat $(SNAPSHOT).commit) | tar -x -C $(SNAPSHOT)
	ln -s $(CURDIR)/node_modules $(SNAPSHOT)/node_modules

# The check of what is published. The text checks run on the copy of the last
# commit, so a unit still being worked on in the working tree does not stand
# in the way. The Lean libraries are built where their cache is, in the
# working tree; that check reads only the units marked as formalized.
snapshotcheck: snapshot
	$(SNAPSHOT)/scripts/check.sh units theorems figures build refs terms text toc
	./scripts/check.sh lean

site: snapshot
	cd $(SNAPSHOT) && $(BOOKKIT) build --out $(CURDIR)/_site

sitecheck: site
	$(BOOKKIT) shots --all
	$(BOOKKIT) sweep index.html part1.html sec04.html ch01.html ch06.html ch18.html --base $(BASE)
	$(BOOKKIT) bounce ch06.html --base $(BASE)

# What is published is on GitHub first: the push refuses a commit that main
# on GitHub does not lead to, and then nothing is published.
deploy: snapshotcheck sitecheck
	git push origin $$(cat $(SNAPSHOT).commit):main
	rsync -az --delete _site/ $(HOST):$(DEST)
	@echo "published to https://changkun.de/axiom-of-choice/"

.PHONY: check figures figures-en dev snapshot snapshotcheck site sitecheck deploy
