# 重み付き線形デルタマトロイド交差の Lean 証明

[全論文の一覧](../README.ja.md) · `weighted-linear-delta-matroid-intersection/` で以下のコマンドを実行します。

**Kazuki Matoya** · [GitHub](.) · [English](README.md) · [論文 PDF](paper/paper.pdf) · [LaTeX 原稿](paper/paper.tex) · [主定理](LDMI/Main.lean#L22) · [公理の監査](Audit.lean) · [検証記録](VERIFICATION.md)

[Hexagon 2612.04675](https://hexagonmath.org/2612.04675) · [保証範囲と改訂履歴](paper/RECORD.md) · [BibTeX](paper/citation.bib) · [全16本の比較](../hexagon/README.ja.md)

二つの交代行列にツイストと射影を施した表現を入力とし、最大重みの共通実行可能集合と左右の証人を求めます。`N = n + x + y + 1` とすると、単位コスト算術・比較モデルでの上界は基本操作数が `O(N⁵)`、入力を含む記憶語数が `O(N³)` となります。強多項式性は、重みの大きさに依存しない基本操作数についての主張です。一般のビット計算量は保証の対象外です。

[主定理 `LDMI.weighted_ldmi`](LDMI/Main.lean) が、アルゴリズムの存在、決定性、停止性、解の正しさ、基本操作数、記憶語数を一つにまとめています。
実装は [`solver`](LDMI/Interface.lean) で、`import LDMI` から利用できます。

## 検査方法

Lean と Lake は `lean-toolchain` の Lean 4.28.0、mathlib は `lake-manifest.json` の v4.28.0（`8f9d9cff6bd728b17a24e163c9402775d9e6a365`）に固定しています。Git と [elan](https://lean-lang.org/install/manual/) を用意し、プロジェクトのディレクトリで次を実行します。初回は依存パッケージの取得にネットワークが必要です。

```sh
bash scripts/verify.sh
```

[検査スクリプト](scripts/verify.sh) は、使用する mathlib のモジュールとその依存先のキャッシュを取得し、ビルド、公理の監査、例の確認、カーネルでの再検査を順に実行します。キャッシュを取得せずに実行するには `--no-cache` を付けます。

- `lake build` が主定理までを検査します。証明を読むには下の表の順にたどれます。
- [Audit.lean](Audit.lean) は定理の型と依存公理を表示し、主定理が `propext`、`Classical.choice`、`Quot.sound` 以外の公理に依存すると失敗します。
- [Checks.lean](Checks.lean) は標数 2 の対称な対角零行列、任意のツイストを持つ零行列、重みの符号で両側の証人が変わる例に主定理を適用します。さらに空入力を実行し、解、基本操作数、入力を含む確保語数を表示します。

**再検査のメモリ使用量について**　Lean 4.28 の `leanchecker` に `LDMI` を指定すると、配下のモジュールも一括で処理するため、メモリが不足することがあります。スクリプトでは、再検査時に `LEAN_NUM_THREADS=1` を設定して全 166 モジュールを次のように分けます。

1. [LDMI.lean](LDMI.lean) の内容が `import LDMI.Main` だけであることを確認し、一時ファイルから LeanChecker の `replayFromImports` を呼んでルートを単独で再検査します。
2. 大きな定義的等式を含む [LDMI.Uniform](LDMI/Uniform.lean) を `lake env leanchecker -v LDMI.Uniform` で単独で再検査します。
3. 残りの 164 モジュールは、最大 8 個ずつ名前を指定して再検査します。

検査用のファイルを主定理からインポートすることはありません。

ビルド後に `bash scripts/example.sh full` を実行すると、公開点が1個の入力で解と計算量を確認できます。[実行例の比較](VERIFICATION.md#one-public-index) には、論文の例 5.3 で扱う空集合の成功と解なしの違いも載せています。

## 論文と同じ証明であることの確認

[PROOF-SHA256SUMS](PROOF-SHA256SUMS) は、Lean ファイル 168 個とツールチェーン・Lake の設定 3 個の SHA-256 を相対パス順に記録しています。Linux では、1 行目の出力が論文に記載された値と一致すること、2 行目で各ファイルの照合が成功することを確認できます。

```sh
sha256sum PROOF-SHA256SUMS
sha256sum -c PROOF-SHA256SUMS
```

論文に対応する一覧の SHA-256 は `de9b1f38e2cff7d233f223b7fd26a077516481d123860f9a2110341f7c166604` です。論文・説明書・検査スクリプトは一覧の対象外です。照合はソースの同一性の確認に使い、証明は上の Lean コマンドで検査します。

## 入力と結論

公開点と左右の射影用の点を、それぞれ `Fin n`、`Fin x`、`Fin y` とします。行列の入力順で番号を付け、直和でタグを区別します。三つの個数は任意の自然数で、すべて 0 でも構いません。両行列に共通の表現体 `K` は標数 2 を含む任意の体です。零判定 `zero` とその正しさ `hz` を渡します。重みの体 `W` は独立な順序体で、有理数と実数を含みます。重みの符号や相異性には仮定がありません。

[入力仕様](LDMI/Input.lean) で `Good` は両行列の交代性（対角零と反対称性）です。`Feasible (X,Z₁,Z₂)` は、左右で公開集合と各証人の直和をツイストと対称差に取り、その主小行列の行列式がともに非零であることです。行列式には [mathlib の Matrix.det](LDMI/Det.lean) を使います。`Good` の下で `Spec` が次を保証します。

- `some (X,Z₁,Z₂)` なら、その三つ組は実行可能で、任意の実行可能な三つ組の公開集合の重みは `w(X)` 以下です。
- `none` なら、実行可能な三つ組は存在しません。公開集合が空の成功も `some` です。

停止性と資源上界は `Good` を仮定せずに示しています。総サイズを `N = n + x + y + 1` としたとき、同一実行について次の明示的な不等式が成り立ちます。

| 量 | 証明された上界 |
|---|---|
| 基本操作の列長 `r.trace.length` | `1,500,000 × 312⁵ × N⁵` |
| 入力語数と作業領域の和 `inputWords + r.peak` | `(1,500,000 + 28) × 312³ × N³` |
| すべての分岐を含む構文木の節点数 | `1,500,000` |
| 1 回の走査の長さ | `312 × N` |

定数は上界の合成を容易にするため余裕を持たせています。

## 同じ実行から答えとコストを得る仕組み

1. [Machine](LDMI/Machine.lean) の `Code o f` は、意味が `f` である型付きの構文です。任意の関数を基本命令にしたり、計算時間を引数に渡したりする規則はありません。[Control](LDMI/Control.lean) は型と値を除いて、命令、真偽リテラル、両分岐、走査幅の式、添字のタグ構造を取り出します。主定理の `C` は体・重み・寸法の量化より外で固定されます。[Uniform](LDMI/Uniform.lean) は代表元からこの木を一つ取り、任意のパラメーターで生成される木との定義的等式を証明します。最後の `run_tac` は証明項 `Eq.refl` を組み立てます。カーネルが二つの木を簡約してこの証明項の型を検査します。木が大きいため、この検査には特に時間がかかります。`Audit.lean` はこの補題の証明項も表示します。
2. [Events](LDMI/Events.lean) と [Execution](LDMI/Execution.lean) の `p.Exec I r` は実行の規則です。結果 `r` の三つの成分は返り値、順序付きの単位操作列、確保語数です。条件を評価して実際の分岐だけを走り、走査では前回の返り値を次の状態に渡します。体の逆元は零判定の非零の枝だけで求めます。
3. [Storage](LDMI/Storage.lean) と [LoopProof](LDMI/LoopProof.lean) では各要素の計算を一度行い、同じ計算結果から格納値と観測量を得ます。表を作るときは各要素への書込みを要求します。長さの式の評価に 9 操作、開始と最終検査に各 1 操作を数えます。各反復では本体に加えて、表の作成なら 4 操作、状態の更新なら 3 操作を数えます。
4. [Interpreter](LDMI/Interpreter.lean) の `Code.total` が各入力での有限実行の存在と一意性を、`Code.limits` が返り値の一致と資源の上界を示します。[Run](LDMI/Run.lean) の `Code.run_eq` により、操作列を保存しない評価器の結果 `p.run I` は同じ実行の `(返り値, 列長, 確保語数)` と一致します。カウンターや証明用の列はアルゴリズムから参照できません。
5. [Scale](LDMI/Scale.lean) と [Compose](LDMI/Compose.lean) の `Prog` は、構文から決まる時間・空間・節点数と、各走査長の上界をまとめます。次数や係数を緩める `fit` にも不等式の証明が必要です。配列を作る場合は各要素に別の領域を確保し、反復では新旧の状態を保持して本体の作業領域を再利用します。[Memory](LDMI/Memory.lean) に各状態の語数評価があります。

集合の表現は添字ごとの所属ビットです。`Axis.encode_bits` と `Axis.bits_encode` によりビット配列と有限集合の表現の往復を証明しています。`Atom.Fires` はビュー変更で同じビット列を保つことを要求します。[Records](LDMI/Records.lean) のレコードも決められた組と同じ欄を共有します。所属判定は一欄の読取りです。和集合や対称差、濃度、探索には [Bits](LDMI/Bits.lean) と [MaskOps](LDMI/MaskOps.lean) などで要素ごとのコードを構成します。

計測対象はこの高水準の算術・比較モデルです。配列の一欄にはスカラーまたは参照を保持します。論理上の配列を関数、集合を `Finset` として扱い、証明用に Lean が構成するリストや `Finset` の内部表現、Lean 自体の実行時間やヒープは評価対象外です。語長、有理数の中間値のビット長、ビット計算量はこの定理の対象外です。

## 主定理からたどる証明の道筋

| 役割 | 正当性・停止性の証明 | 計算量付きの構成 |
|---|---|---|
| 公開問題 | [Input](LDMI/Input.lean)・[Det](LDMI/Det.lean)・[Bank](LDMI/Bank.lean) | [Compile](LDMI/Compile.lean)・[InputCode](LDMI/InputCode.lean) |
| 必須点を持つペア問題への帰着と復元 | [Leaves](LDMI/Leaves.lean)・[Reduction](LDMI/Reduction.lean)・[Lift](LDMI/Lift.lean) | [LeavesCode](LDMI/LeavesCode.lean)・[LabelsCode](LDMI/LabelsCode.lean) |
| 外側反復と最適性 | [Solve](LDMI/Solve.lean)・[Parity](LDMI/Parity.lean) | [SolveCode](LDMI/SolveCode.lean) |
| 全体探索と内部の再構築 | [Interval](LDMI/Interval.lean)・[Rebuild](LDMI/Rebuild.lean)・[Allowance](LDMI/Allowance.lean) | [RoundsCode](LDMI/RoundsCode.lean) |
| 探索・停止・双対更新 | [Search](LDMI/Search.lean)・[Play](LDMI/Play.lean)・[Minimum](LDMI/Minimum.lean) | [SearchCode](LDMI/SearchCode.lean)・[TickCode](LDMI/TickCode.lean)・[WidthCode](LDMI/WidthCode.lean) |
| 増加、境界の分割、修復 | [Boost](LDMI/Boost.lean)・[Augment](LDMI/Augment.lean)・[Repair](LDMI/Repair.lean) | [AugmentCode](LDMI/AugmentCode.lean)・[SplitCode](LDMI/SplitCode.lean)・[RepairCode](LDMI/RepairCode.lean) |
| 交代行列の計算 | [Support](LDMI/Support.lean)・[Pivot](LDMI/Pivot.lean)・[Eliminate](LDMI/Eliminate.lean) | [MatrixCode](LDMI/MatrixCode.lean)・[PPTCode](LDMI/PPTCode.lean) |

## アルゴリズムと形式化の対応

- 正則性は、選択集合の外で零にしたベクトルを使う `Reg` で扱い、`reg_det` で行列式の仕様と同値であると証明します。台に一意の完全マッチングがある場合の正則性は `Rigid.reg` で直接証明します。標数 2 でも対角零を仮定し、2 で割る演算は重み側で使います。
- 正の重みの点を反転し、最大化を非負の損失の最小化に移します。`Input.loss` と `Input.test_iff` が目的値と実行可能性の対応を与えます。零重みも残ります。
- [Grid](LDMI/Grid.lean) は通常の補助点と一時コピーのために別の範囲を取ります。総位置数 `m = 52n + 50(x+y) + 5` です。候補は固定順に走査します。距離は探索ごとに直接総和で表を作り、補助点を追加する際は [Cache](LDMI/Cache.lean) の更新を使います。既存の花への正向き成長では、同じ位置での行・列の更新を使います。
- 経路は頂点の所属ビットと順序表で扱います。増加時には一意の相手を主ピボット変換から復元します。`Compile.partner` に復元用の追加の掃き出しを含めます。正当性の証明だけに現れるマッチングの存在証人を入力として渡す箇所はありません。
- 各探索では二次の処理を高々線形回行い、準備と双対更新を含む `play` を三次で抑えます。[Advance](LDMI/Advance.lean) の `Follows.advance` は整数の進捗量が二回連続で停滞しないことを示し、`Follows.drop` は直前の停滞を一ビットで表した順位の減少を示します。全体探索の一区間は `6m + 3` 回で足ります。内部探索は `PendingCost` を使い、旧花すべてに対して合わせて `5m + 3` 回で足りると示します。
- 以上により一区間と一回の再構築は各四次です。増加は根を二つ除くため、外側の走査を `m` 回に固定しても十分です。結果が確定した後も値を保つ反復を行い、その操作も含めて五次の上界を証明します。

## 引用

論文の著者表記は **Kazuki Matoya** です。形式化の引用には [CITATION.cff](CITATION.cff) を利用でき、検査したコミットを併記すると版を特定できます。
