# Verification / 検証手順

[English overview](README.md) · [日本語の概要](README.ja.md) · [Reading guide](GUIDE.md) · [Selected dependencies](checks/Routes.md)

Run these commands in the `rank2-edmonds` directory. Git, Bash, GNU coreutils and [elan](https://leanprover-community.github.io/get_started.html) provide the standard Linux setup. The project pins [Lean 4.34.1](lean-toolchain), [mathlib](lakefile.toml) at `d13f23b723b8a846827a245b89c10fc7d3f11612` and the [transitive dependencies](lake-manifest.json). The integral tensor library is [included locally](vendor/ORIGIN.md).

## One command

```sh
bash verify.sh
```

This checks file digests, obtains the mathlib cache, builds the umbrella module, runs four audit and example files, and replays the kernel. To set the Lean thread count, for example, use `LEAN_NUM_THREADS=3 bash verify.sh`. When the dependencies and cache are already available, `bash verify.sh --cached` skips the cache download. A clean build and replay are substantial computations.

## Individual checks

```sh
sha256sum --quiet -c SHA256SUMS
lake exe cache get
lake build Rank2
lake env lean Audit.lean
lake env lean Integrity.lean
lake env lean Erasure.lean
lake env lean Examples.lean
lake env leanchecker --fresh -v Rank2
```

To inspect just the central theorem after obtaining the cache, run `lake build Rank2.Compiled`. Open [Compiled.lean](Rank2/Compiled.lean) in the Lean editor or run the following in a separate Lean file inside this project.

```lean
import Rank2.Compiled

#check Rank2.compiled
#check Rank2.compiled_strict
#print Rank2.UniformResult.Statement
#print Rank2.Pencil.Solution
#print axioms Rank2.compiled
#print axioms Rank2.compiled_strict
```

| Check | Purpose |
|---|---|
| [Audit.lean](Audit.lean) | Print theorem types, key definitions and selected axiom dependencies. |
| [Integrity.lean](Integrity.lean) | Traverse declarations of the local `Rank2` and `OAI` modules, including private and generated declarations. Reject dependencies outside `propext`, `Classical.choice` and `Quot.sound`, unsafe declarations and unexpected partial declarations. |
| [Erasure.lean](Erasure.lean) | Inspect names referenced by compiled bodies for specified forbidden dependencies. This supplementary diagnostic has limited scope for higher-order calls. |
| [Examples.lean](Examples.lean) | Exercise small inputs, pricing and serialization. These tests do not generate the full asymptotic tables. |
| `leanchecker --fresh` | Replay the umbrella module in a fresh kernel environment, including imports. |
| [Refs.lean](Refs.lean) | Optional reading aid. Run `lake env lean Refs.lean > refs.tsv` after building. |

The checksums cover Lean sources, pinned configuration, the vendor provenance and license, and `verify.sh`. They are meant to detect a changed or incomplete copy. When developing the proof, the individual Lake commands can be used independently of the release manifest.

## Recorded verification / 配布版の検証記録

The bundled sources were checked on Linux with Lean 4.34.1 and `LEAN_NUM_THREADS=3`. The two local libraries were built from source in a fresh project build directory, using the pinned external packages and their existing cache. All nine external packages matched the revisions in `lake-manifest.json`. The 189 vendored Lean files and the Apache license were also compared with the file identifiers at the [pinned upstream commit](vendor/ORIGIN.md). Each command below exited with status zero. Elapsed times are for this run only. The logs are the command output, with the shell timing lines removed.

| Check / 検査 | Seconds / 秒 | Result / 結果 |
|---|---:|---|
| [Build](checks/Build.txt) | 8950.15 | 7,438 Lake jobs completed, including cached dependencies. 77 warnings. |
| [Audit](checks/Audit.txt) | 8.24 | Types, definitions and selected axiom dependencies, including `Rank2.compiled`. |
| [Integrity](checks/Integrity.txt) | 8.47 | 95,399 declarations across 3,858 Rank2 and 189 OAI modules, including 515 generated recursion helpers. |
| [Examples](checks/Examples.txt) | 25.05 | Small computations and serialization checks. |
| [Erasure](checks/Erasure.txt) | 7.71 | 41,211 names visited from the three IR roots, no unresolved names. |
| [Refs](checks/Routes.md) | 140.24 | 60,656 reachable local declarations in 3,521 files. Selected paths are linked. |
| [Fresh kernel replay](checks/Kernel.txt) | 1970.28 | `lake env leanchecker --fresh -v Rank2` completed. |

The declaration check found exactly `propext`, `Classical.choice` and `Quot.sound`. The build warnings concern unused variables or tactics, deprecated names, and style suggestions. They are included in the build log. Names such as `Look.admit` in the source are ordinary local declarations. The check for unsupported axioms operates on the elaborated declarations.

この配布版では外部ライブラリの版を固定し、準備済みの依存関係とキャッシュを使って、同梱の Rank2 と OAI を新しいビルド先でソースから構築しました。外部依存 9 件のリビジョンと、同梱した OAI の 189 ファイルおよびライセンスの内容も、指定版と照合しています。表の各検査の終了コードは 0 です。検査した宣言の依存公理は上記 3 種類に限られます。ビルド時の警告 77 件には、未使用の変数やタクティク、非推奨の名前、書き方に関する提案などが含まれます。検査時の秒数は参考値です。

## 日本語での実行案内

上記のコマンドは `rank2-edmonds` の中で実行します。通常は `bash verify.sh` で、ファイルの照合、依存ライブラリのキャッシュ取得、ビルド、公理の点検、実行例、新しい環境でのカーネル再検査までを行えます。依存関係とキャッシュを準備済みなら `--cached` を加えてください。並列数は環境変数 `LEAN_NUM_THREADS` で調整できます。

`Audit.lean` は主定理や関連定理の型と公理を表示します。`Integrity.lean` は、非公開の宣言と自動生成された補助宣言を含めて、ローカルの二ライブラリの宣言が依存する公理を調べます。`Erasure.lean` はコンパイル後の参照先に関する補助診断です。`Examples.lean` の小例と、全入力についての定理の検査は別に実行します。読解用の `Refs.lean` では主定理から到達できる宣言とファイルを表にできます。

`SHA256SUMS` は配布時の Lean ソース、依存関係の設定、同梱ライブラリの出典とライセンス、検証スクリプトを対象とします。変更後に証明を試す場合には、個別の Lake コマンドを使えます。
