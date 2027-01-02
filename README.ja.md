# 組合せ最適化と記号行列

[Kazuki Matoya](https://orcid.org/0009-0003-6714-827X) · [English](README.md) · [論文の読み方](hexagon/README.ja.md) · [仮定と計算量の比較](hexagon/bounds.md) · [BibTeX](hexagon/matoya.bib) · [LaTeX テンプレート](hexagon/template/README.ja.md)

![長さ6の閉路の二つの完全マッチングが、行列式の項 acf と bde に対応する。](hexagon/assets/matching.svg)

**グラフの問題は、どう行列の問題につながるのでしょうか。** 図の二部グラフで、すべての頂点をちょうど一度ずつ使う辺の選び方は2通りあります。行列では、各行・各列から一つずつ非零成分を選ぶことに対応します。その積 $acf$ と $bde$ が、この行列式に現れる二つの項です。

グラフから入るなら[重み付き二部マッチング](weighted-bipartite-matching/paper/main.pdf)、行列から入るなら[記号行列のランク](edmonds-2r/paper/main.pdf)がおすすめです。[論文の読み方](hexagon/README.ja.md)では、各手法の前提と保証を比較できます。

[Kazuki Matoya](https://hexagonmath.org/users/user_e73cc5d0-fd2b-4a93-9838-c080080ac94e) の論文20本を、それぞれの Lean 4 による形式証明とともに収録しています。プロジェクト名から概要を、論文番号から Hexagon の版履歴を開けます。PDF と TeX はリポジトリ内の原稿です。

## 重み付きマッチングとマトロイド交差

| 番号 | プロジェクト | 英語版 | 日本語版 | Lean 4 |
|---|---|---|---|---|
| [2612.05948](https://hexagonmath.org/2612.05948) | [重み付き二部マッチングの強多項式時間解法](weighted-bipartite-matching/README.ja.md) | [PDF](weighted-bipartite-matching/paper/main.pdf) · [TeX](weighted-bipartite-matching/paper/main.tex) · [記録](weighted-bipartite-matching/paper/RECORD.md) | — | [案内](weighted-bipartite-matching/verification/README.ja.md) |
| [2612.06996](https://hexagonmath.org/2612.06996) | [二値の費用を使う重み付き二部マッチング](weighted-bipartite-matching-near-linear/README.ja.md) | [PDF](weighted-bipartite-matching-near-linear/paper/main.pdf) · [TeX](weighted-bipartite-matching-near-linear/paper/main.tex) · [記録](weighted-bipartite-matching-near-linear/paper/RECORD.md) | — | [案内](weighted-bipartite-matching-near-linear/verification/near/README.ja.md) |
| [2612.09194](https://hexagonmath.org/2612.09194) | [一般グラフの重み付きマッチング](weighted-matching/README.ja.md) | [PDF](weighted-matching/paper/main.pdf) · [TeX](weighted-matching/paper/main.tex) · [記録](weighted-matching/paper/RECORD.md) | [PDF](weighted-matching/paper/main-ja.pdf) · [TeX](weighted-matching/paper/main-ja.tex) | [案内](weighted-matching/docs/proof-map.md) |
| [2612.04348](https://hexagonmath.org/2612.04348) | [固定有限体上の重み付き線形マトロイド交差](weighted-linear-matroid-intersection/) | [PDF](weighted-linear-matroid-intersection/paper/main.pdf) · [TeX](weighted-linear-matroid-intersection/paper/main.tex) · [記録](weighted-linear-matroid-intersection/paper/RECORD.md) | — | [案内](weighted-linear-matroid-intersection/docs/audit.md) |
| [2612.05444](https://hexagonmath.org/2612.05444) | [任意の体上の重み付き線形マトロイド交差](weighted-linear-matroid-intersection-nr32/README.ja.md) | [PDF](weighted-linear-matroid-intersection-nr32/paper/main.pdf) · [TeX](weighted-linear-matroid-intersection-nr32/paper/main.tex) · [記録](weighted-linear-matroid-intersection-nr32/paper/RECORD.md) | — | [案内](weighted-linear-matroid-intersection-nr32/docs/audit.md) |
| [2612.04675](https://hexagonmath.org/2612.04675) | [重み付き線形デルタマトロイド交差の決定的解法](weighted-linear-delta-matroid-intersection/README.ja.md) | [PDF](weighted-linear-delta-matroid-intersection/paper/paper.pdf) · [TeX](weighted-linear-delta-matroid-intersection/paper/paper.tex) · [記録](weighted-linear-delta-matroid-intersection/paper/RECORD.md) | — | [案内](weighted-linear-delta-matroid-intersection/VERIFICATION.md) |
| [2612.09200](https://hexagonmath.org/2612.09200) | [乱択法による線形デルタマトロイド交差の解の復元](deltamatroid-intersection/README.ja.md) | [PDF](deltamatroid-intersection/paper/main.pdf) · [TeX](deltamatroid-intersection/paper/main.tex) · [記録](deltamatroid-intersection/paper/RECORD.md) | — | [案内](deltamatroid-intersection/VERIFICATION.md) |
| [2701.00775](https://hexagonmath.org/2701.00775) | [整数重みの線形デルタマトロイド交差のスケーリング法](weighted-linear-delta-matroid-intersection-scaling/README.ja.md) | [PDF](weighted-linear-delta-matroid-intersection-scaling/paper/main.pdf) · [TeX](weighted-linear-delta-matroid-intersection-scaling/paper/main.tex) · [原稿案内](weighted-linear-delta-matroid-intersection-scaling/paper/README.md) | — | [案内](weighted-linear-delta-matroid-intersection-scaling/VERIFICATION.md) |
| [2701.00570](https://hexagonmath.org/2701.00570) | [Pfaffian 向きを多項式時間で求める](pfaffian-recognition/README.ja.md) | [PDF](pfaffian-recognition/paper/main.pdf) · [TeX](pfaffian-recognition/paper/main.tex) · [記録](pfaffian-recognition/paper/RECORD.md) | [PDF](pfaffian-recognition/paper/main-ja.pdf) · [TeX](pfaffian-recognition/paper/main-ja.tex) | [案内](pfaffian-recognition/docs/Verification.md) |

## 有向グラフ

| 番号 | プロジェクト | 英語版 | 日本語版 | Lean 4 |
|---|---|---|---|---|
| [2701.01213](https://hexagonmath.org/2701.01213) | [最短偶数長単純有向閉路](shortest-even-directed-cycle/README.ja.md) | [PDF](shortest-even-directed-cycle/paper/main.pdf) · [TeX](shortest-even-directed-cycle/paper/main.tex) | [PDF](shortest-even-directed-cycle/paper/main-ja.pdf) · [TeX](shortest-even-directed-cycle/paper/main-ja.tex) · [図解](shortest-even-directed-cycle/paper/guide-ja.pdf) | [案内](shortest-even-directed-cycle/docs/Verification.md) |

## マトロイドパリティ

| 番号 | プロジェクト | 英語版 | 日本語版 | Lean 4 |
|---|---|---|---|---|
| [2612.04817](https://hexagonmath.org/2612.04817) | [任意の体上の線形マトロイドパリティ](linear-matroid-parity/README.ja.md) | [PDF](linear-matroid-parity/paper/paper.pdf) · [TeX](linear-matroid-parity/paper/paper.tex) · [記録](linear-matroid-parity/paper/RECORD.md) | — | [案内](linear-matroid-parity/docs/verification-ja.md) |
| [2612.10384](https://hexagonmath.org/2612.10384) | [グラフィックマトロイドパリティ](graphic-matroid-parity/README.ja.md) | [PDF](graphic-matroid-parity/paper/paper.pdf) · [TeX](graphic-matroid-parity/paper/paper.tex) · [記録](graphic-matroid-parity/paper/RECORD.md) | — | [案内](graphic-matroid-parity/VERIFICATION.md) |
| [2612.13268](https://hexagonmath.org/2612.13268) | [列ペアからなる最小重み基底](weighted-linear-matroid-parity/README.ja.md) | [PDF](weighted-linear-matroid-parity/paper/main.pdf) · [TeX](weighted-linear-matroid-parity/paper/main.tex) · [記録](weighted-linear-matroid-parity/paper/RECORD.md) | [PDF](weighted-linear-matroid-parity/paper/main-ja.pdf) · [TeX](weighted-linear-matroid-parity/paper/main-ja.tex) | [案内](weighted-linear-matroid-parity/docs/VERIFICATION.ja.md) |
| [2701.00763](https://hexagonmath.org/2701.00763) | [線形独立な列ペア集合の総重み最大化](weighted-linear-matroid-parity-nr53/README.ja.md) | [PDF](weighted-linear-matroid-parity-nr53/paper/main.pdf) · [TeX](weighted-linear-matroid-parity-nr53/paper/main.tex) · [原稿案内](weighted-linear-matroid-parity-nr53/paper/README.md) | [PDF](weighted-linear-matroid-parity-nr53/paper/main-ja.pdf) · [TeX](weighted-linear-matroid-parity-nr53/paper/main-ja.tex) | [案内](weighted-linear-matroid-parity-nr53/VERIFICATION.md) |
| NR15 | [重み付き線形マトロイドパリティの行数指数を $3/2+\varepsilon$ に改善](weighted-linear-matroid-parity-nr15/README.ja.md) | [PDF](weighted-linear-matroid-parity-nr15/paper/main.pdf) · [TeX](weighted-linear-matroid-parity-nr15/paper/main.tex) · [原稿案内](weighted-linear-matroid-parity-nr15/paper/README.md) | [PDF](weighted-linear-matroid-parity-nr15/paper/main-ja.pdf) · [TeX](weighted-linear-matroid-parity-nr15/paper/main-ja.tex) | [案内](weighted-linear-matroid-parity-nr15/VERIFICATION.md) |

## 記号ランクと行列式

| 番号 | プロジェクト | 英語版 | 日本語版 | Lean 4 |
|---|---|---|---|---|
| [2612.09001](https://hexagonmath.org/2612.09001) | [係数ランクが2以下の行列の記号ランク](edmonds-2r/README.ja.md) | [PDF](edmonds-2r/paper/main.pdf) · [TeX](edmonds-2r/paper/main.tex) · [記録](edmonds-2r/paper/RECORD.md) | — | [案内](edmonds-2r/lean/README.ja.md) |
| [2612.09187](https://hexagonmath.org/2612.09187) | [係数ランクが有界な行列の記号ランク](edmonds-coefficient-rank/README.ja.md) | [PDF](edmonds-coefficient-rank/paper/main.pdf) · [TeX](edmonds-coefficient-rank/paper/main.tex) · [記録](edmonds-coefficient-rank/paper/RECORD.md) | [PDF・旧版 v2](edmonds-coefficient-rank/paper/main-ja.pdf) · [TeX・v2](edmonds-coefficient-rank/paper/main-ja.tex) | [案内](edmonds-coefficient-rank/docs/Verification.md) |
| [2612.10471](https://hexagonmath.org/2612.10471) | [重み付き Edmonds 問題](weighted-edmonds/README.ja.md) | [PDF](weighted-edmonds/paper/main.pdf) · [TeX](weighted-edmonds/paper/main.tex) · [記録](weighted-edmonds/paper/RECORD.md) | — | [案内](weighted-edmonds/docs/Verification.md) |
| [2612.12918](https://hexagonmath.org/2612.12918) | [ランク2以下の因子表示を使った記号ランク計算](rank2-edmonds/README.ja.md) | [PDF](rank2-edmonds/paper/main.pdf) · [TeX](rank2-edmonds/paper/main.tex) · [記録](rank2-edmonds/paper/RECORD.md) | — | [案内](rank2-edmonds/VERIFY.md) |
| [2612.13433](https://hexagonmath.org/2612.13433) | [固定個数の行列式の和の恒等性判定](determinant-sum-pit/README.ja.md) | [PDF](determinant-sum-pit/paper/main.pdf) · [TeX](determinant-sum-pit/paper/main.tex) · [記録](determinant-sum-pit/paper/RECORD.md) | [PDF](determinant-sum-pit/paper/main-ja.pdf) · [TeX](determinant-sum-pit/paper/main-ja.tex) | [案内](determinant-sum-pit/docs/Verification.md) |

## 形式証明の検証

表の「Lean 4」欄から各論文の案内を開けます。Lean と依存ライブラリのバージョンはプロジェクトごとに指定されています。リポジトリのルートから対象のディレクトリに移動して、各案内のコマンドを実行してください。09001 の Lake プロジェクトは `edmonds-2r/lean/` にあります。

たとえば 13268 には算術 RAM 版とワード RAM 版の二つの証明があります。Bash と GNU coreutils があれば、両方のファイルをオフラインで照合できます。

```sh
cd weighted-linear-matroid-parity
bash scripts/check.sh both --sources
```

この操作で確認できるのはファイルのハッシュ値です。両方の証明をビルドし、Lean のカーネルで再検査するには、[検証手順](weighted-linear-matroid-parity/docs/VERIFICATION.ja.md)に従って環境を整え、同じディレクトリで `bash scripts/check.sh both --fresh` を実行してください。初回は Lean と依存ライブラリの取得にネットワーク接続が必要な場合があります。

## 引用と旧リポジトリ

論文の版と、検証に使った証明のコミットを併記してください。[BibTeX](hexagon/matoya.bib) と各論文の改訂記録から確認できます。旧リポジトリからの移動先は[対応表](MIGRATION.md)にまとめています。ライセンスと帰属表示は各プロジェクトに従ってください。
