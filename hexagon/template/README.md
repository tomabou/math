# Shared preprint layout

[Japanese instructions](README.ja.md) · [Example source](main.tex) · [Common style](matoya-series.tex)

Compile the example with `pdflatex -no-shell-escape -halt-on-error main.tex` until all references settle. The example is an elementary counting argument. Replace its metadata, text, links and preparation statement before use.

Set the manuscript-specific `\MS…` commands before `\input{matoya-series}`. The style supplies A4 geometry, a running title, an author line, ORCID and profile links, section headings and an abstract with a reading guide. The template defaults to Kazuki Matoya's profile. Verify the contributor and identifier before reuse. Use `\MSPaperTitle` for a plain-text PDF title when the printed title includes mathematics. Keep the document class, packages and mathematical macros local to each manuscript.

Use the stable article URL for `\MSRecordLink` and the previous published version for `\MSBeforeDate`. The date refers to manuscript preparation. Set `\MSMain` and `\MSProofSection` to valid labels. For a formalized result, use a full commit URL for `\MSProofURL` and a permanent file and line link for `\MSProofFile`. Leave the proof fields unset when no such artifact exists. State which outputs and costs are formalized and which claims require independent assessment.

The single-file submission editions embed the common block from `% BEGIN MATOYA SERIES` through `% END MATOYA SERIES`. A modular project may load the style directly. The bilingual matching manuscript localizes the same labels. After an edit, rebuild the PDF, refresh page and source maps, and compare the abstract and citation with the intended deposit.
