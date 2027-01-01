# 任意実重みの二部マッチングの Lean 証明

[全論文の一覧](../README.ja.md) · `weighted-bipartite-matching/` で以下のコマンドを実行します。

**Kazuki Matoya** · [English](README.md) · [英語論文（PDF）](paper/main.pdf) · [LaTeX](paper/main.tex) · [論文と Lean の対応表](docs/proof-map.md) · [検証記録](verification/README.ja.md) · [引用情報](CITATION.cff)

[Hexagon 2612.05948](https://hexagonmath.org/2612.05948) · [保証範囲と改訂履歴](paper/RECORD.md) · [BibTeX](paper/citation.bib) · [全16本の比較](../hexagon/README.ja.md)

**主定理は [`WM.weighted_bipartite_matching_full`](BitBound/Main.lean) です。**
固定した一つの決定的プログラムについて、一般入力での停止、両方の最適化問題の正しさ、一様な演算数上界、有理入力の中間値の符号長上界を同時に証明します。

[証明と疑似コードのガイド](Guide.ja.md) では、主定理から実装までを日本語の研究原稿の節に対応させています。公開する英語論文との対応は[英語の対照表](docs/proof-map.md)をご覧ください。
[オフライン証明索引](ProofIndex.html) をブラウザで開くと、宣言ごとの Lean ソースと参照関係をたどれます。
索引の利用には JavaScript と gzip の展開に対応した最近のブラウザが必要です。
単位コストの主張だけを読む場合は [`WM.weighted_bipartite_matching`](WeightedMatching/Main.lean) が短い入口です。

## 定理の読み方

入力 [`Instance ℝ`](WeightedMatching/Problem.lean) は左右の頂点数と、各辺の番号・左端点・右端点・重みを持つリストです。番号は辺ごとに一意で、端点は各側の範囲内にあります。平行辺、孤立点、空入力、左右の頂点数の不一致、負の重み、同値の重みを許します。

$$
 n=G.l+G.r,\qquad m=|G.\mathrm{edges}|.
$$

正の定数 $C$ とプログラム $p$ は入力より先に選ばれます。各入力 $G$ に対し、次の条件を満たす実行結果 $r$ が一意に存在します。

| Lean の式 | 意味 |
|---|---|
| `∀ s : Work, p.observe G.input s = r` | 初期作業領域をどう選んでも、返す辺のリストと操作数が一致します。 |
| `r.val.1 = none ↔ ¬ ∃ M, Perfect G M` | 完全マッチングが存在しない場合に限り、不存在を返します。 |
| `r.val.1 = some M` | 返した $M$ は元の入力の完全マッチングで、その費用は全ての完全マッチングの中で最小です。 |
| `r.val.2` | 元の入力のマッチングで、空の解を含む全てのマッチングの中で重みが最大です。 |
| `r.time ≤ C * (1 + G.m * Nat.sqrt G.n)` | 2問を一緒に解く操作数は $O(1+m\sqrt n)$ です。$m$ は平行辺を整理する前の本数です。 |
| `(p.trace G.input s).length ≤ 3*r.time` | 数値演算の引数や結果、配列の添字、反復カウンタを記録した列の長さも同じ実行の操作数で抑えられます。 |
| `Encoded (exponent C (inputBits H)) x` | 有理入力を実数へ埋め込み、初期作業領域を `blank` としたときの数値 $x$ を、多項式桁の分子と正の分母で表せます。 |

[隣接リスト版の系](WeightedMatching/Adjacency.lean) では、左右両側の隣接リストを孤立点の空行ごと全走査します。この形式の上界は $O(1+n+m\sqrt n)$ です。

一意なのは決定的な実行結果です。最適解が複数ある入力も含みます。整数平方根 `Nat.sqrt` は切り捨てです。通常の実平方根を使う上界も同じ定数で [`WM.real_bound`](WeightedMatching/Main.lean) が与えます。

## 計算モデル

[基本命令と純粋なプログラム](WeightedMatching/Code.lean)、[配列と状態付きプログラム](WeightedMatching/RAM/Code.lean) に実行意味論があります。`Code.run` と `Cmd.run` は一回の評価で値と時間を返し、後者は作業領域も更新します。外側の [`Cmd.observe`](WeightedMatching/Driver/Spec.lean) は更新後の作業領域だけを捨てます。

- 四則演算、比較、添字演算、配列の1要素の読み書きを基本とします。除算には分母の零判定を含めて2操作を計上します。
- 固定個数の参照を持つ組、選択型、リストセル、二分木セルを使います。セルの参照を渡す操作は、その下の要素を走査しません。走査、探索、整列、更新などは構文を組み合わせて実装し、各部分の実行時間から評価します。
- プログラムには任意の関数を評価する命令、任意の時間を申告する命令、集合やベクトルを一括処理する命令はありません。全域的な配列は単一セルの読み書きの数学的モデルです。使う場所をプログラム自身が初期化します。
- 再帰は構文、リスト、自然数上の全域再帰です。上限付き反復では有効な入力に対する停止条件も証明します。例えば [`Engine.Ready.loop`](WeightedMatching/Engine/Loop.lean) は反復回数を使い切る前に成功分岐へ入ることを示します。

任意実数の厳密な算術と比較を仮定するため、`WM.program` は Lean で `noncomputable` と宣言しています。具体的な機械の浮動小数点、ビット演算時間、メモリの物理配置についての保証は含みません。この実装では、加減算と比較に加えて、実数の乗除も使います。事前検査と各分岐の費用を直接証明しているので、命令ごとの外部タイマーは使用しません。

内部の固定定数は非常に大きく、完全解のある整理後のグラフの辺数が $2^{7600}$ 以下なら必ず小規模用の増加路法が選ばれます。漸近的な保証と、現実的なサイズでの実用速度を区別する必要があります。

## 再現手順

Lean 4.24.0 と mathlib v4.24.0 を使います。依存の版は [lean-toolchain](lean-toolchain) と [lake-manifest.json](lake-manifest.json) に固定しました。Elan と Git のある環境で、このディレクトリから実行します。初回は依存パッケージ取得のためネットワーク接続が必要です。

```sh
bash scripts/cache.sh
bash verify.sh
```

前者は使用する mathlib モジュールとその依存のキャッシュを準備し、後者はビルドから最後の検査までを順に実行します。メモリ使用量の調整には `LEAN_NUM_THREADS=2 lake build` などを使えます。単位コストの本体だけをビルドする場合は `lake build WeightedMatching` です。

| 検査 | 検査内容 |
|---|---|
| [Audit.lean](Audit.lean) | 定理文と依存公理を表示します。主定理の依存公理は `propext`、`Classical.choice`、`Quot.sound` です。 |
| [Tools/Replay.lean](Tools/Replay.lean) | 外部依存だけを読み込んだ新しい Lean カーネル環境に、プロジェクトの論理宣言を依存順に再投入します。証明生成器への論理的依存や追加公理、未完の証明を検出します。 |
| [Tests/Checks.lean](Tests/Checks.lean) | 分岐条件の補題と、小規模用に特化したコードが元の実行に一致することを証明します。さらにこのコードを厳密な有理数で実行し、778入力を各2種類の初期作業領域で全列挙と照合します。 |

有理入力の補足証明では [BitBound/Proof](BitBound/Proof) のメタプログラムが演算ごとの証明項を組み立てます。探索を行うコードは証明生成のためだけに使い、生成した全ての定理を Lean カーネルで検査します。実行アルゴリズムはこのコードを呼びません。[検証結果とログの説明](verification/README.ja.md) に、公理の出力、カーネル再検査、テスト結果を収録しています。

## 論文と引用

プロジェクトのルートで `bash scripts/paper.sh` を実行すると、英語論文を `paper/build/main.pdf` に組版します。[組版とアーカイブの手順](paper/README.md)も参照してください。引用時には論文名と検証に使用したリビジョンを併記してください。論文には[証明用チェックサム一覧](PROOF-SHA256SUMS)の SHA-256 値を記載しました。

数学的議論の展開、Lean での形式化、論文の執筆と整合性確認には AI ツールを使用しました。外部ライブラリは Lake 経由で取得し、それぞれのライセンスに従います。
