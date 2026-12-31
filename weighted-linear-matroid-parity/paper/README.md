# Paper / 論文

**Kazuki Matoya** · [Hexagon 2612.13268](https://hexagonmath.org/2612.13268) · [Abstract](abstract.txt) · [Citation](citation.bib) · [Theorems and revision history](RECORD.md)

| Language | PDF | Standalone source | Engine |
|---|---|---|---|
| English | [Read the paper](main.pdf) | [main.tex](main.tex) | pdfLaTeX |
| 日本語 | [日本語の全文](main-ja.pdf) | [main-ja.tex](main-ja.tex) | LuaLaTeX |

Both sources include all figures and bibliographic entries. No external graphics, bibliography files, shell escape or network calls are needed for typesetting with the packages installed. Start with Figure 1 in Section 2 to see why the cheapest pair leaves the basis. The detailed proof begins in Section 3. Sections 8 and 9 explain the two time bounds. Section 10 compares the algorithms with the [formal machine statements](../docs/LEAN-MAP.md).

Use a recent TeX Live installation with the AMS and standard LaTeX packages, TikZ, Latin Modern, `enumitem`, `titlesec`, `needspace`, `xurl`, `caption` and `bookmark`. The Japanese version also uses LuaTeX-ja, `luatexja-fontspec` and Harano Aji fonts. From the project directory run

```sh
bash scripts/build-paper.sh en
bash scripts/build-paper.sh ja
```

The script runs each engine three times in a separate directory below `build/paper/`, leaving the published PDFs untouched. Alternatively, copy one TeX file to a new directory, then run `pdflatex -no-shell-escape main.tex` or `lualatex -no-shell-escape main-ja.tex` three times there.

## 日本語

両版とも図と参考文献を TeX ファイルに埋め込んでおり、各版を単独で組版できる。第2節の図1で、最も安いペアを一度選んでから外す例を追える。詳細な証明は第3節、二つの計算量評価は第8・9節、Lean の機械との対応は第10節で扱う。日本語版には LuaTeX-ja と原ノ味フォントを用いる。

プロジェクトのルートで上のコマンドを実行すると、各版を3回組版し、結果を `build/paper/` 以下に書き出す。配布している PDF はそのまま残る。TeX ファイルを一つ取り出して、英語版は pdfLaTeX、日本語版は LuaLaTeX で3回組版してもよい。
