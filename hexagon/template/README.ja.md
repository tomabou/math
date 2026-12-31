# 13本の共通 LaTeX テンプレート

`main.tex` は小さなマッチングの例を使った組版見本です。新しい投稿原稿のひな型としてコピーし、題名、本文、著者、利用開示、日付、主定理のラベルを置き換えてください。`matoya-series.tex` は13本の英語版と共通のスタイルです。既存の論文を編集するときは、その論文の `paper/` にある原稿を使います。

## コンパイル

TeX Live で次のコマンドを実行します。リンクや相互参照が確定するまで通常は3回です。

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

用紙は A4。タイトル、著者行、ORCID、日付、節見出し、ヘッダー、ノンブル、内部リンクの色を共通にしています。本文の数式用フォントと行幅は論文ごとの図表・長い式に合わせています。見本の本文に加え、共通部では geometry、xcolor、fancyhdr、titlesec、hyperref、etoolbox、Latin Modern を使います。

## 設定

`\input{matoya-series}` の前に `\newcommand` で指定します。

| 設定 | 用途 |
|---|---|
| `\MSTitle` | 正式題名。数式のある題名には PDF 用の平文 `\MSPaperTitle` も指定します。 |
| `\MSDisplayTitle` / `\MSShortTitle` | 表紙での任意改行とランニングヘッド。題名の内容は揃えます。 |
| `\MSAuthor` / `\MSOrcid` / `\MSAuthorPage` | 既定値は Kazuki Matoya、本人の ORCID、GitHub のプロフィールです。 |
| `\MSRecord` / `\MSRecordLink` | 公開済みの論文番号と版に依存しない URL。未公開時は空のリンクを使います。 |
| `\MSBeforeDate` / `\MSDate` | 例として「Revision of v2」と改訂準備日。未発行の版を公開済みとは表示しません。 |
| `\MSMain` / `\MSProofSection` | 本文中の主定理と検証節の `\label`。要旨の後に `\MSGuide{...}` を置きます。 |
| `\MSProofHeading` | 検証節へのリンク名。既定値は Formal verification です。 |
| `\MSProofURL` / `\MSProofID` | 実在するコミットへの固定リンクと表示用短縮ハッシュ。省略可能です。 |
| `\MSProofFile` / `\MSDeclaration` | 同じコミットの Lean ファイルと宣言名。アンダースコアを `\_` とします。 |
| `\MSTextWidth` | 既定値は 158 mm。長い数式や表の幅に応じて個別調整します。 |

## 版の管理

- 13本の投稿用ファイルは共通部分を直接含む単一の `main.tex` です。リポジトリで分割した原稿は、共通部分を同じフォルダの `matoya-series.tex` から読み込むか、プリアンブル内に保持します。
- 共通部分の開始と終了は `% BEGIN MATOYA SERIES` と `% END MATOYA SERIES` です。差し替えるときは両方の行を含めて更新し、固有のマクロ、本文、ラベルを残します。行番号を使う対応表は再生成してください。
- 表紙、PDF の文書情報、README、CITATION.cff、BibTeX、投稿フォームを同じ版で揃えます。正式な投稿番号や DOI は採番後にのみ使います。
- 要旨に入力、仮定、出力、計算モデル、乱択の保証を含めます。検証節では宣言とその適用範囲、別途の主張、固定版と実行手順を明記します。AI の担当作業と人が確認したことはそれぞれ事実に沿って記載します。

[Hexagon の投稿条件](https://hexagonmath.org/about)と、アップロード後のプレビューで実際の組版を確認してください。
