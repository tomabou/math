# 検証記録

[基本操作での主定理](Elementary15.lean) · [階数での主定理](NR15.lean) · [計算費用](docs/Cost15.ja.md)

## ビルドと証明検査

Linux x86-64 で [Lean 4.34.1](lean-toolchain) を使いました。`NR15` については、事前に作成したコンパイル済みオブジェクトを外し、主定理の依存閉包に含まれる 8,135 モジュールをソースから再ビルドしました。旧版と Mathlib には構築済みの依存物を使用しました。提供された `NR53`、`UMP`、`OAI` のライブラリの Lean ソース 4,633 件は、元のファイルとバイト単位で一致します。

初回の `lake build NR15` は正常終了しました。警告 682 件には未使用の引数、廃止予定の補題名、タクティクの簡略化の提案などが含まれます。エラーと `sorry` の警告は 0 件です。続いて `Elementary15` と二つの演算監査の対象を指定してビルドしました。このとき `NR15.Tier.RqClock` も再構築されました。再度同じビルドを実行し、`NR15` で新たにコンパイルされるファイルが 0 件であることを確認しました。

[主定理](Elementary15.lean) の量化順序は、任意の体 $F$ と正の実数 $\varepsilon$ に対し、あるプログラムと定数 $C,d$ が、すべての寸法・行列・対分け・重み・上界 $W$ で結論を満たすという形です。行数・列数が正なら、時間の上界は $C n r^{3/2+\varepsilon}(\log(n+r))^d\log(2+W)$ です。零寸法では定数時間で全要素が偽の表を返します。

[公理検査の出力](checks15/results.txt) には、二つの主定理について次の結果があります。

```text
'NR15.weighted_linear_matroid_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
'NR15.weighted_linear_matroid_parity_elementary' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[全宣言の検査](checks15/declarations.txt) は `Elementary15` が読み込む同梱 12,581 モジュール、253,253 宣言を対象としました。このうち定理種別は 131,709 件です。自動生成物とモジュールごとの重複を含めて数えています。新しい公理宣言、`sorry`、標準の三公理以外への依存は検出されませんでした。例えば [Entry/Admit.lean](NR15/Entry/Admit.lean) の `admit` は証明を持つ定理名です。未証明の項の有無はコンパイル済みの宣言で検査しています。

| 同梱モジュールの区分 | モジュール数 | 宣言数 | 定理種別 |
|---|---:|---:|---:|
| `NR15` | 8,135 | 142,556 | 62,920 |
| `NR53` | 3,269 | 79,356 | 48,347 |
| `UMP` | 978 | 23,508 | 14,849 |
| `OAI` | 189 | 7,597 | 5,508 |
| `Elementary15` | 7 | 191 | 48 |
| `Scope15`、`NaturalLog15`、`Independence15` | 3 | 45 | 37 |

最後に `lake env leanchecker --fresh -v Elementary15` で、統合定理、階数による主定理、Mathlib などの依存先を空の環境から Lean のカーネルで再検証しました。[カーネル検証の結果](checks15/kernel.txt) は終了コード 0、所要時間は 2,875.9 秒でした。検証器が対象とする宣言の範囲は後述します。

## 論文同梱版での再検査

論文を加える際に、アーカイブから展開した証明一式について既存のビルド済みファイルを利用し、検証スクリプトをカーネル再検査付きで再実行しました。整数参照表の 1,041 件が一致し、主定理の公理検査と空の環境からのカーネル再検査が正常に終了しました。上記のソースからの再ビルドと、この追加の再検査を区別しています。論文および配布用文書を追加しても、証明入力の一覧とその SHA-256 は同じです。

## 保存した記録

* [環境とビルド結果](checks15/lake.txt) と [Lake の全出力](checks15/build-output.txt) には、上記 3 回の実行結果を記録しました。後の実行で再表示された警告を含みます。
* [個別の定理](checks15/results.txt) には、演算監査、自然対数、一次独立性、入出力と小規模例を含む 25 件の `#print axioms` の出力があります。
* [到達性と照合](checks15/trace.txt) では、階数による主定理から 136,896 宣言に到達し、136 件の検査点がすべて見つかりました。二度実行して、機械処理用レコードを含めた出力のバイト列が一致することも確認しました。整数命令等への直接参照は `Code` が 79 件、`Fixed` が 962 件で、合計 1,041 件が用途表と一致しました。
* [補助整数の直接参照](checks15/ghost.txt) は 61 個の名前について 74 宣言を分類しました。定義の外部で参照する 13 宣言のうち 10 件は証明、3 件は証明を引数に取る箇所の型注記内に限られます。

## 再現方法

Lean 4.34.1、Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` が対象です。Lean と外部パッケージの版は `lean-toolchain`、`lakefile.toml`、`lake-manifest.json` に記録しています。Lake のパッケージ名は提供されたプロジェクトのものを維持し、既定のビルド対象に `NR15` と `Elementary15` を指定しました。

展開先の直下で次を実行できます。初回は依存パッケージの取得にネットワークを使います。ビルドの規模が大きいため、十分なメモリと作業ディスクを確保してください。

```sh
export LEAN_NUM_THREADS=2
bash scripts/replay15.sh --cache --kernel
```

個別の手順は次のとおりです。

```sh
sha256sum --check --quiet checks15/proof-inputs.sha256
sha256sum --check --quiet SHA256SUMS15
lake exe cache get
lake build NR15 Elementary15 NR53.OperationAudit NR53.ReadReserve
lake env lean -DautoImplicit=false Audit15.lean
lake env lean -DautoImplicit=false ElementaryAudit15.lean
lake env lean -DautoImplicit=false AllAxioms15.lean
lake env lean -DautoImplicit=false Ghost15.lean
lake env lean -DautoImplicit=false ScalarAudit15.lean
lake env lean -DautoImplicit=false Scope15.lean
lake env lean -DautoImplicit=false NaturalLog15.lean
lake env lean -DautoImplicit=false Independence15.lean
lake env lean -DautoImplicit=false Execution15.lean
lake env lean -DautoImplicit=false Worked15.lean
NR15_INTEGERS=1 NR15_PATHS=1 lake env lean -DautoImplicit=false ProofTrace15.lean > final15.trace
python3 scripts/check-integers15.py final15.trace
lake env leanchecker --fresh -v Elementary15
```

`--fresh` は `Elementary15` から読み込まれた `NR15` およびその依存先も含め、Lean 自身のカーネルに空の環境から宣言を再投入します。Lean の標準の `Kernel.Environment.replay` は `unsafe` と `partial` の宣言を除きます。例えば補助数に対して自動生成された `perturb._unsafe_rec` は `partial` です。この宣言は階数による主定理からたどった依存先には含まれません。別実装のカーネルによる検証は行いません。

## 検査で判定できること

* [AllAxioms15.lean](AllAxioms15.lean) は `Elementary15` が読み込む同梱コードについて、宣言の出身モジュールごとに公理宣言、型と値に残る `sorry`、標準の三公理以外への依存を検査します。非公開宣言を含みます。チェックサム一覧があれば、ソースの掲載範囲も検査します。旧版の互換性のために収録した未使用ファイルはこの検査の対象外です。
* [ProofTrace15.lean](ProofTrace15.lean) の出発点は `NR15.weighted_linear_matroid_parity` です。`NR15`、`NR53`、`UMP`、`OAI` の宣言の型・値・再帰規則が参照する定数を追い、検査点への到達、到達部分での `unsafe` と `partial` の不在、旧版の最終定理の不使用を検査します。到達は、当該補題がこの証明に登場することを表します。別の証明で省けるかどうかは判定しません。
* [整数演算の表](docs/IntegerUses15.tsv) は指定した命令と補題への直接参照を収録しています。照合プログラムの対象は最初の三列です。後半の用途と理由はソース調査による注記です。この検査はビット長の上界や、言語内で可能な全プログラムの符号化に関する定理を与えません。
* [Ghost15.lean](Ghost15.lean) は同点処理に関連した二種類の補助整数について、コンパイル済み宣言内の直接参照を調べます。検査範囲は [費用の解説](docs/Cost15.ja.md) に記載しました。
* [Worked15.lean](Worked15.lean) の例は、主定理と入力の性質から求まる出力についての Lean 証明です。抽出した実行ファイルによる速度測定は含めていません。
* 検索用の [proof-index15.html](proof-index15.html) はネットワークを使いません。`python3 scripts/index15.py final15.trace` で再生成できます。生成時の Python や圧縮ライブラリの版によりバイト列が変わることがあるため、配布時のチェックサムは再生成前に確認してください。Lean が記録した位置のほか、補助宣言の位置が得られないときには親宣言や推定位置を表示することがあります。索引は証明の検査には使いません。

## 配布物の同一性

[checks15/proof-inputs.sha256](checks15/proof-inputs.sha256) は Lean ソース、依存版、補助スクリプトと整数演算表を含む 12,793 ファイルを対象にします。この一覧自体の SHA-256 は次の値です。

```text
5957d057d24dfa648df1ef58b83b4f8026066931c1fb6a67bb33cfba2a43725a
```

配布アーカイブ内の `SHA256SUMS15` は自身以外の全ファイルを対象にします。両一覧はファイルの同一性を検査するためのものです。証明の正しさは Lean によって検査します。
