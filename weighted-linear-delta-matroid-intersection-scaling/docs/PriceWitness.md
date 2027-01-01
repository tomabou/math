# 公開実行記録から読み取る価格・移動幅・加算

[FastLDMI.PriceWitness](../FastLDMI/PriceWitness.lean) の入口は [FastLDMI.Audit.Price.evaluation](../FastLDMI/Audit/Price/Public.lean) です。元の整数入力 `J` が歪対称で、公開アルゴリズムについて `Evaluates a test J s r` が成り立つとき、**所要時間を決めた葉と同じ葉**から、全ての幅の問合せと移動の実引数・応答を取り出して上界を証明します。公開実行のほかに、補助的な実行の存在や記憶量の制限を仮定する必要はありません。

## 定理から読む値

[`body`](../FastLDMI/Audit/Price/Interface.lean) と [`compiled_certified`](../FastLDMI/Audit/Price/Setting.lean) により、寸法の準備で設定された実装、実行記録、時計が対応します。`rebase eq r.calls` は型の等式を使って同じ記録を読み直したものです。この木を \(f\) と書くと、時刻は準備の時計に 1 と `CallTree.total f` を足した値に等しくなります。

* [`requests f`](../FastLDMI/Audit/Price/Leaves.lean) は、`CallTree.total` が数えた [葉](../FastLDMI/Audit/CallTree/Flatten.lean) のうち物理コマンドを全て順序どおりに並べた列です。`actions` は、この列が [各桁の開始状態・コマンド列・最終状態](../FastLDMI/Audit/Price/Segments.lean) から得たコマンド列をつないだものと等しいことを示します。順番と重複が保たれます。
* [`distance f`](../FastLDMI/Audit/Price/Range.lean) は、この列に沿った森の価格の変化量の合計 \(D\) です。各項は[符号付きの座標の置換を許した価格の増加量](../FastLDMI/Audit/History/Profile.lean)です。定義には各コマンドに記録されている実際の始状態と応答の価格だけが必要です。
* [`Safe`](../FastLDMI/Audit/Price/Public.lean) は、共通の数値上界と一意な履歴を与えます。[`Inner`](../FastLDMI/Audit/Price/Clocked.lean) は、重み・元の行列・中間の解・桁処理の記録・元の問題の解・前後処理を含む全時間の関係です。`segments f` はこの履歴から補助ラベルを消した列に等しく、\(D\) も一致します。

## 数値上界が適用される範囲

\(d=256\cdot421\,\texttt{inputSize}\)、\(W=\texttt{maxWeight}(J)\) とおきます。共通上界 \(B=\texttt{History.diameter}(d,W,D)\) の式と引継ぎの証明は [PriceHistory.md](PriceHistory.md) にまとめました。ここで [Range](../FastLDMI/Audit/Price/Range.lean) は次の全項目を同じ \(B\) で保証します。

| 補題またはフィールド | 実際に得られる保証 |
|---|---|
| `Range.bits` | \(B<2^{\texttt{overheadBits}(d,W)+\texttt{bits}(D+1)}\) |
| `Range.nodes` | 全ての桁について、開始時と終了時の全ての森の価格の絶対値が \(B\) 以下 |
| `Range.seen` | 全ての物理コマンドの前後で、全ての森の価格の絶対値が \(B\) 以下 |
| `Range.verified` | 各コマンドに対して下記の [Verified](../FastLDMI/Audit/Price/Bounds.lean) が成立 |

[Verified](../FastLDMI/Audit/Price/Bounds.lean) は、`prepare r` の \(r\)、`width` の各上限のうち実際に与えられたもの、応答から読み出す各移動幅、`raise` の各入力幅が \(B\) 以下であることを表します。`raise` の増分は `Engine.results` の実際の出力に等しく、各端点で

\[
 |x|\le B,\qquad 0\le\delta\le B,\qquad x+\delta=y,\qquad |y|\le B
\]

が成り立ちます。ここで \(x,y\) は、元のコマンドに投影される検証済み状態の加算前後の双対変数です。試行に上限がない場合も扱います。問合せのない分岐には架空の応答を設けません。

## 実行が一致する理由

1. [Trial](../FastLDMI/Audit/Price/Trial.lean)、[Stage](../FastLDMI/Audit/Price/Stage.lean)、[Digit](../FastLDMI/Audit/Price/Digit.lean) が、桁の計算過程から問合せ、応答、移動の証明を取り出します。[Guarded](../FastLDMI/Audit/Price/Guarded.lean) が、コマンドの全引数と結果、時刻、開始・終了状態を公開実装の実行に対応付けます。
2. [Arguments](../FastLDMI/Audit/Price/Arguments.lean)、[Cycle](../FastLDMI/Audit/Price/Cycle.lean)、[Actual](../FastLDMI/Audit/Price/Actual.lean) は、初回と次回以降の引数を保持して桁ごとに対応を証明します。次回の引数には前回の格納状態も含まれます。[Reserve](../FastLDMI/Audit/Price/Reserve.lean) が前後処理と寸法予約を通して同じ列を取り出します。
3. これらの補題は実行についての命題です。履歴、置換、上界 \(B\)、巨大な冪を計算する処理はアルゴリズムに追加していません。\(D\) は実行記録から決まります。\(D\) を入力寸法と最大重みだけの式で抑える主張や、各コマンドの内部の全ての中間値を網羅する主張は含みません。
