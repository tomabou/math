# Matoya 氏の成果の利用範囲と操作数の照合

[主定理](../FastLDMI/Main.lean) は `FastLDMI.weighted_linear_delta_matroid_intersection` です。[計時付き実行の定理](../FastLDMI/Algorithm.lean) と同じ計算を、有限の実行記録に展開しています。参照元のソフトウェア、実際に利用した定義や証明、今回の追加部分を区別して記します。

## 直接の依存元

Kazuki Matoya, [Weighted Linear Delta-Matroid Intersection in Lean](https://github.com/tomabou/WeightedLDMI/tree/4bf4af0f4c5ce31640b2c1701b77401517dd2573), version 1.0.0 を [lakefile.toml](../lakefile.toml) でコミット `4bf4af0f4c5ce31640b2c1701b77401517dd2573` に固定しています。[原論文](https://hexagonmath.org/2612.04675v2) は提供資料の参照版です。元の [LDMI.weighted_ldmi](https://github.com/tomabou/WeightedLDMI/blob/4bf4af0f4c5ce31640b2c1701b77401517dd2573/LDMI/Main.lean) はツイストと射影を許す交代行列入力、符号付き重み、任意標数を扱います。元の時間上界は $O(N^5)$、入力を含む空間上界は $O(N^3)$ です。

| 箇所 | Matoya 氏のパッケージから利用するもの | このプロジェクトの処理 |
|---|---|---|
| 入出力 | `LDMI.Instance`、`LDMI.Result`、`LDMI.inputSize`、`LDMI.ZeroOracle.equality` | [Integer.lean](../FastLDMI/Integer.lean) で整数重み、共通集合と左右の証人、不能性を定義 |
| 行列 | `LDMI.Reg`、`LDMI.Alt.pivot`、`LDMI.Reg.even`、`LDMI.Hole.reg_insert` など | [Skew.lean](../FastLDMI/Skew.lean) で標数二での非零対角成分を含む歪対称行列を扱い、[SkewCode.lean](../FastLDMI/SkewCode.lean) で変換を実行 |
| 帰着と復元 | `LDMI.Compile.transform`、`LDMI.Compile.answer`、`LDMI.Reduction.supply_spec`、`LDMI.Reduction.answer_spec` | [Reduction.lean](../FastLDMI/Reduction.lean) の `front` と `back` から中間問題を受け渡し、`front_back_bound` で費用を評価 |
| 実行意味論 | `LDMI.Axis`、`LDMI.Prog`、`LDMI.Code.Exec`、`LDMI.Sweep.pick` など | [ReductionSplice.lean](../FastLDMI/ReductionSplice.lean) と [ReductionExec.lean](../FastLDMI/ReductionExec.lean) で前処理、中間実行、復元を合成 |

高速版の証明で、Matoya 氏の五乗時間の最適化手続き `LDMI.Sweep.solve` や全体の `LDMI.program`、`LDMI.weighted_ldmi` は使っていません。主定理と `FastLDMI.Executes` からの宣言依存を調べ、この区別を確認しました。五乗時間上界から指数を引き下げる推論もありません。

## 今回の帰着と高速化

* $N=n+x+y+1$ で、$n$ は公開集合の大きさ、$x,y$ は左右の私有添字数です。各側に私有添字を一個ずつ足します。標数二では各成分を二乗し、それ以外ではそのまま用います。対角成分を並べた列を $d$ として $dd^{\mathsf T}$ を引き、$d$ で縁取りします。`Skew.regular_iff` は変換前の正則性と追加添字の採否を許した変換後の正則性との同値を与えます。
* [ReductionPrices.lean](../FastLDMI/ReductionPrices.lean) では対の費用と罰金を各要素の算術と走査で求めます。[ReductionShape.lean](../FastLDMI/ReductionShape.lean) の `dim_bound` によると新しい行列の次数に一を加えた値は $421N$ 以下です。[ReductionSigned.lean](../FastLDMI/ReductionSigned.lean) の `view_iff` は整数スロットと分母一の有理数表示の対応です。配列全体の等式は証明で使い、アルゴリズムは各スロットを個別に読みます。
* [ReductionD25.lean](../FastLDMI/ReductionD25.lean) の `Physical.transfer` が中間問題の実行定理を受け取ります。提供資料の D25W と関連する議論に基づき、[最短増加探索](../FastLDMI/HI/Code/Main.lean)、[複数始点の処理](../FastLDMI/Arms/TJ/Multiple.lean)、[価格の移動](../FastLDMI/Window/Convoy/Supply.lean)、[小さい成分の再帰処理](../FastLDMI/TS2/Plant/Supply.lean) などを構成しました。実行の合成と全体の時間上界は [MAIN.md](MAIN.md) を参照してください。

## その他の参照元

* Kazuki Matoya, [Fast Witness Recovery for Weighted Linear Delta-Matroid Intersection](https://github.com/tomabou/deltamatroid-intersection/tree/9b5e57bc60f285f3674bad76a0fd12a35676eee5), [論文](https://hexagonmath.org/2612.09200v1) は乱択法についての比較資料です。本証明はこのリポジトリの `Delta` をインポートしません。
* Kazuki Matoya, [Improved Deterministic Time Bounds for Linear Matroid Parity over Arbitrary Fields](https://github.com/tomabou/linear_matroid_parity_nr32/tree/e239aabf281d5200566e0c545d35a6824c868acb) は線形マトロイドパリティの研究です。本証明は `UMP` のアルゴリズムを呼びません。同リポジトリに収録された [OpenAI の行列指数の形式証明](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) の一部を Lean 4.28 に移植して使います。出所と変更箇所を [OAI-ORIGIN](../LICENSES/OAI-ORIGIN) に記載しました。整数係数表の存在定理を使って行列積を計算する手続きは [MM](../FastLDMI/MM/README.md) で構成しています。

## 操作数を個別に照合する補題

[FastLDMI.Audit](../FastLDMI/Audit.lean) は主定理から独立に読み込める追加の検証です。下表の等式は複合操作の短い表示を、単一要素の読み書き、比較、算術と再帰で表した実行に対応付けます。値と時間の両方を照合します。

| ファイル | 主な補題 | 確認事項 |
|---|---|---|
| [Cells](../FastLDMI/Audit/Cells.lean) | `tab_exact`、`mask_exact`、`array_at`、`mask_at` | 表を一項ずつ書く。公開された任意の番号付けに対し、配列とビット集合の読み出しがその番地の単一セル参照に一致する |
| [Population](../FastLDMI/Audit/Population.lean) | `mask_stored`、`marked_exact` | マスク作成時に要素数も更新する。重複した印は二度数えない |
| [Stable](../FastLDMI/Audit/Stable.lean) | `distribute_exact` | 累積和、配列の初期化、安定な振り分けに要した操作数が探索の課金式に一致する |
| [Sparse](../FastLDMI/Audit/Sparse.lean) | `select_exact`、`materialized`、`test_exact` | 以前の内容が任意の番地表と逆引き表から、選択した要素の列と所属判定用の表を同時に作る。未記入の番地を正しい要素と誤認しない |
| [Scan](../FastLDMI/Audit/Scan.lean) | `normalize_exact` | 行と列の走査、最初の候補の選択、分岐まで含めて照合する |
| [Flash](../FastLDMI/Audit/Flash.lean) | `flash_exact` | 始点の行は直接判定でき、全行を調べる回数が物理添字数に一致する |
| [Catalog](../FastLDMI/Audit/Catalog.lean) | `catalog_exact` | 時刻表の対象を抽出する走査も計上する |
| [Cache](../FastLDMI/Audit/Cache.lean) | `cached` | 構築時に各行の参照を一度格納し、その後は位置から直接読み出す |

```sh
lake build +FastLDMI.Audit
(cd .lake/packages/ldmi && sha256sum --check --quiet PROOF-SHA256SUMS)
```

## 高速行列積の定数と再帰の照合

[FastLDMI.MatrixAudit](../FastLDMI/MatrixAudit.lean) は、行列積、一般逆行列とピボット変換の実行をさらに展開します。移植した OAI の 82 ファイルを Matoya 氏の収録版と比較し、54 ファイルは同一、差分のある 28 ファイルは [OAI-ORIGIN](../LICENSES/OAI-ORIGIN) の一覧と一致することを確認しました。

[Coefficients.fixed_formula](../FastLDMI/Audit/Coefficients.lean) は、[Integral.witness](../OAI/LinearAlgebra/MatrixExponent/Integral/UpperBound.lean) から得られる双線形公式を三つの有限な整数ベクトル表で表します。表を決めてから体と入力を量化します。係数 $z$ の体への変換コストは $1+5|z|+5\,[z<0]$ です。長さ $l$ の固定表は各要素を作る費用の総和に $4+3l$ を加えます。`conversion` は三重に表を作る費用と参照を組にする費用を合わせ、実行が返す値と時間を同時に確定します。定数は $ε$ に依存し、具体的な小さい定数は主張していません。

[Static.existence](../FastLDMI/Audit/Static.lean) は、正方・長方形の各公式と、内側の次元に応じて使い分ける公式の一覧を有限ベクトルで固定します。どの公式を使うかは [Bank.choose](../FastLDMI/MM/Bank.lean) の整数比較で決まります。そこで使うべき乗は次元から反復乗算で求めます。行列要素や重みを巨大な整数に詰め込む処理はありません。

[Tabulate.exact](../FastLDMI/Audit/Tabulate.lean) は表の構築を一項ずつ書くループに対応付けます。[Product.run_exact](../FastLDMI/Audit/Product.lean) と [Stack.run_exact](../FastLDMI/Audit/Matrices.lean) では、型に現れる再帰の深さを [Dimensions.build](../FastLDMI/MM/Stack.lean) が作成したスタックのタグで判定する手続きに展開しています。再帰の分岐はフレームの読み出しとタグの検査の費用に含まれています。[Static.pivot_exact](../FastLDMI/Audit/Pivot.lean) は圧縮したマスクからのピボット変換についても、これらの手続きで出力と時間の両方が一致することを示します。

```sh
lake build +FastLDMI.MatrixAudit
```
