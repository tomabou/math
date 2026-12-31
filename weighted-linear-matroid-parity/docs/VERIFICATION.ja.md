# 二つの Lean 証明を検証する

[English](VERIFICATION.md) · [論文と形式証明の対応](LEAN-MAP.md) · [論文のビルド](../paper/README.md)

`weighted-linear-matroid-parity/` を作業ディレクトリとする。ここが算術 RAM 版のルートで、ワード RAM 版は `word-ram/` にある。両方とも Lean **4.34.1** を使い、警告はエラーとして扱う。Mathlib のリビジョンは `d13f23b723b8a846827a245b89c10fc7d3f11612` で、計9パッケージの版を固定している。同名のモジュールがあるため、二つの Lake プロジェクトのビルド先は分けておく。

## 1. ソースの照合

Bash と GNU coreutils のある Linux または WSL で次を実行する。

```sh
bash scripts/check.sh both --sources
```

この操作はオフラインで行える。各ディレクトリで `sha256sum --quiet -c sources.sha256` を実行し、Lean ソース、ビルド設定、再検査用スクリプト、モジュール表、同梱部分の出典と検証記録などを照合する。算術版の一覧は新たに同梱した依存関係の固定ファイルを含めて作り直し、ワード版の一覧は元のものを保持した。ハッシュ値から分かるのは一覧との一致であり、著者の認証には使えない。

## 2. ビルドと主定理の再検査

ソースからの再構築を確認するには、新しいチェックアウトを用意する。Git と [elan](https://github.com/leanprover/elan) が必要で、初回はツールチェーンと依存パッケージを取得する。数千のモジュールを含むので、ディスク容量と時間に余裕を見てほしい。先に Mathlib のキャッシュを取得しておくこともできる。

```sh
lean --version
lake exe cache get
(cd word-ram && lake exe cache get)
```

続けて次を実行する。

```sh
bash scripts/check.sh both
```

片方だけを調べるには `both` を `arithmetic` または `word` に置き換える。メモリが限られる場合は `LEAN_NUM_THREADS=1 bash scripts/check.sh both` で並列数を下げられる。スクリプトが各プロジェクトで行う操作を算術版の名前で示す。

```sh
lake --rehash build
lake env lean -R Lean -j1 -DwarningAsError=true Lean/PortEpochWeightedParityMain.lean
lake env leanchecker -v PortEpochWeightedParityMain
```

ワード版の入口は `WordCPUMain` である。`--rehash` はハッシュを再計算する。条件を満たす既存のビルド結果は再利用される。ソースの確認と、コンパイル済みの宣言の再検査は別の操作である。

## 3. 空のカーネル環境からの再検査

```sh
bash scripts/check.sh both --fresh
```

この指定では、各主モジュールについて `lake env leanchecker -v --fresh MODULE` も実行する。コンパイル済みの環境の宣言を空の Lean カーネル環境で順に再検査するため、メモリが相応に必要になる。

個別のモジュールごとの再検査には従来のスクリプトも使える。算術版の `bash replay.sh` は [modules.txt](../modules.txt) の全モジュールについて一つずつ検査器を起動する。ワード版は `word-ram/` に移動して `bash replay.sh --all` とする。これらは主モジュールからの再検査より大幅に時間がかかり得る。

## この配布版の確認結果

| モデル | Lean ファイル数 | 主モジュール | ビルド | 通常の再検査 | 空の環境からの再検査 |
|---|---:|---|---|---|---|
| 算術 | 3,895 | [PortEpochWeightedParityMain](../Lean/PortEpochWeightedParityMain.lean) | 成功 | 成功 | 成功 |
| ワード | 4,210 | [WordCPUMain](../word-ram/Lean/WordCPUMain.lean) | 成功 | 成功 | 成功 |

固定した外部依存を使い、各 `modules.txt` に挙げたモジュールに対応するコンパイル済みファイルを確認した。両主定理の `#print axioms` は `propext`、`Classical.choice`、`Quot.sound` の三つだけを報告した。通常の再検査と `--fresh` による再検査を行い、全モジュールの一つずつの個別起動は実施していない。

以前の検証記録も[算術版](../VERIFICATION.txt)と[ワード版](../word-ram/final-checks.txt)の両方を残した。ワード版には[当時の補足資料](../word-ram/docs/VERIFICATION.md)もある。形式検証の対象は[対応表](LEAN-MAP.md)に掲げた Lean の宣言である。論文と [Python の検算コード](../reference/README.md)はそれぞれ独立に利用できる。
