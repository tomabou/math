LATEXMK ?= latexmk
FLAGS = -interaction=nonstopmode -halt-on-error -file-line-error
SHARED = layout.tex article.tex references.tex $(wildcard figures/*.tex)

.PHONY: all japanese english clean
all: japanese english

japanese: main-ja.pdf
english: main.pdf

main-ja.pdf: main-ja.tex $(SHARED) $(wildcard ja/*.tex)
	$(LATEXMK) -xelatex $(FLAGS) -outdir=build/ja main-ja.tex
	cp build/ja/main-ja.pdf "$@"

main.pdf: main.tex $(SHARED) $(wildcard en/*.tex)
	$(LATEXMK) -pdf $(FLAGS) -outdir=build/en main.tex
	cp build/en/main.pdf "$@"

clean:
	$(LATEXMK) -C -outdir=build/ja main-ja.tex
	$(LATEXMK) -C -pdf -outdir=build/en main.tex
