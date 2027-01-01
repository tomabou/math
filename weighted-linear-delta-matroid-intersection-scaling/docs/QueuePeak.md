# 動的なキュー処理と疎な行走査の検証

[主定理](../FastLDMI/Main.lean) の実行中に、入力によって長さや読出し位置が変わる二つの処理を取り上げます。Lean で確認する際は、次の二行で補助定理を読み込めます。

```lean
import FastLDMI.QueueAudit
import FastLDMI.PeakAudit
```

[QueueAudit](../FastLDMI/QueueAudit.lean) では、実行結果と費用の対である [`Pulse`](../FastLDMI/Pulse/Core.lean) の等式を使います。[PeakAudit](../FastLDMI/PeakAudit.lean) では、[単一操作の列を伴う実行](../FastLDMI/Execution/Steps/Events.lean) を与えます。後者の [`Within p q`](../FastLDMI/Audit/Peak/Scan.lean) は、戻り値の一致と `p.events.length ≤ q.cost` を意味します。どちらも本体の既存の費用に収まることを照合しており、これらの検査のための費用を本体に重ねて加算する必要はありません。

## TS2 のキュー処理

以下の補助定理の名前空間は `FastLDMI.Audit.Queue` です。

[元の入口 `TS2.Output.operate`](../FastLDMI/TS2/Output/Run.lean) は状態を初期化し、深さを求めて分割処理を呼び出します。[照合の入口 `operate_ok`](../FastLDMI/Audit/Queue/Main.lean) は、両方の処理モードについて次の条件を使います。

- ここでの寸法は $N>0$、$0<a\le 12N$ です。
- `Rates.Budget` は使用する局所手続きの費用上界を与えます。
- `Output.Target` はキューの総量が `Volume.count a` 以下であることと、零状態からの所定の更新により終状態の条件 `F` が成り立つことを表します。

これらは局所呼び出しの証明に使います。実行は証明から最終状態や分岐先を取り出しません。`operate_ok` は、比較による深さ計算の実行、キュー処理全体の `Pulse` の一致、`F` と `Volume.run N a E D` 以内での終了をまとめます。

| 確認する処理 | 使用する基本操作と対応する証明 |
| --- | --- |
| [深さ計算](../FastLDMI/TS2/Rates/Digits.lean) | [`Counter` と `from_input`](../FastLDMI/Audit/Queue/Levels.lean) は現在の値と $N$ の比較により停止を決め、継続時には加算で値を倍にし、カウンタを一つ減らします。 |
| [キューの分岐](../FastLDMI/TS2/Clock/Divide.lean) | [`run_step`](../FastLDMI/Audit/Queue/Route.lean) はリストの先頭から高々二つのタグを調べ、空、一件、二件以上を区別します。分割した二つの部分の長さはともに減ります。[`strict_depth`](../FastLDMI/Audit/Queue/Main.lean) と [`exact_run`](../FastLDMI/Audit/Queue/Match.lean) が、元の再帰で深さ切れの分岐に達しないことを保証します。 |
| [分割](../FastLDMI/TS2/Clock/Locate.lean) と [併合](../FastLDMI/TS2/Clock/Merge.lean) | [`cut_step` と `addRows_step`](../FastLDMI/Audit/Queue/Pairs.lean) がタグの検査と次の節点の読み出しを展開します。分割する長さが残り以下、併合する列の長さが等しい、という条件は [再帰呼び出しの照合](../FastLDMI/Audit/Queue/Links.lean) で使います。 |
| [二つの行列積](../FastLDMI/TS2/Clock/Wave.lean) | [`panels_exact`](../FastLDMI/Audit/Queue/Lengths.lean) は二本のリストを [連続領域にコピー](../FastLDMI/Execution/Headers/Copy.lean) した結果を行列の入力として渡します。それぞれの走査で得た長さを使い、積の実行も費用に含めます。 |

### 実際に読んだセルと選択した列

[`Chip.sample`](../FastLDMI/TS2/Chip/Matrix.lean) の一行には先頭の二セルと長さ $l$ の残りの部分があります。[`Sampling.prepare`](../FastLDMI/Audit/Queue/Slots.lean) は $l+2$ を加算で求め、先頭に指示値と与えられた行の要素を書き、後続部分は各添字の計算、ラベルの読出し、セル照会を行います。[`Sampling.concrete`](../FastLDMI/Audit/Queue/Probe.lean) は、[実際の呼び出し](../FastLDMI/TS2/Probe/Run.lean) に使う [`Probe.access`](../FastLDMI/TS2/Probe/Sensor.lean) を代入し、全セルと時間を照合します。`Sampling.sensor` は列側のラベルが一致すれば 21 単位、列側が不一致で行側が一致すれば転置位置を読み符号を変えて 38 単位、いずれも一致しなければ零を返して 29 単位と証明します。

- [`First.exact`](../FastLDMI/Audit/Queue/First.lean) は、同じ長さ $n$ の二列から [最初の非零要素に対応する候補](../FastLDMI/TS2/Flat/Select.lean) を選ぶ検証です。最初の非零位置が零始まりの $i$ なら $15i+18$、すべて零なら $15n+3$ 単位です。各段で一つの体要素を零判定し、成功した段では対応する列への参照を返します。
- [`Picks.exact`](../FastLDMI/Audit/Queue/Picks.lean) は [`Front.collect`](../FastLDMI/TS2/Front/Choose.lean) の費用を $15+14m+(18+11n)r$ と求めます。最初に四つの射影を行い、候補 $m$ 本のフラグを読み、選択された $r$ 本だけ各 $n$ セルをコピーします。式中の `filter` は選択本数の記述にだけ使います。

## ブロッキング処理での疎な行走査

以下の補助定理の名前空間は `FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit` です。

[元の `Lite.inspectAt`](../FastLDMI/Blocking/Pipe/Tier/LiteObserve.lean) は述語と要素あたりの料金を引数に取ります。ここで検証する呼び出しは、二行のいずれかが非零である最後の位置を返す `lastPair` と、別のキーを持つ非零位置を探す `seek` です。[共通の走査](../FastLDMI/Audit/Peak/Scan.lean) は格納済みの添字列を順に処理します。候補が二つあればキーを読み、整数の大小を比べます。集合のフィルタ処理やリストの長さを求める処理を実行時に要求しません。

1. **添字の準備**　[数値順の軸に対する `enumeration` と `address_ok`](../FastLDMI/Audit/Peak/Address.lean) は、[マスクを調べる走査](../FastLDMI/Audit/Peak/Prepare.lean) について、添字列、ページ番号、ページ内オフセットを照合します。範囲の証明には `Domain.Valid` を使います。[`train_ok`](../FastLDMI/Audit/Peak/Train.lean) は全区画と最後の始点集合の列を保持し、[`reset_bound`](../FastLDMI/Audit/Peak/Wake.lean) は、その準備が [`Hardware.wake`](../FastLDMI/Blocking/Pipe/Tier/LiteWarmup.lean) の費用に収まることを示します。
2. **セルの読出しとページの書込み**　[行の読出し](../FastLDMI/Audit/Peak/Rows.lean) は、直接配列、対角領域の行、ページ参照、零の四通りです。[`materialize_ok`](../FastLDMI/Audit/Peak/Load.lean) は [`Page.load`](../FastLDMI/Blocking/Pipe/Tier/LitePages.lean) の要素書込みと非零フラグの計算を [一回の走査](../FastLDMI/Audit/Peak/Copy.lean) で行います。[`clear_ok`](../FastLDMI/Audit/Peak/Clear.lean) は [`localClear`](../FastLDMI/Blocking/Pipe/Tier/LiteSlice.lean) のマスクを一セルずつ読みます。対象領域の外側は任意の元の値を保ちます。対象領域で読み戻す値と仕様上の零拡張は区別しています。
3. **探索**　[`last_ok`](../FastLDMI/Audit/Peak/Rows.lean) では最初の行が非零なら二本目の読出しを省きます。[`different_ok`](../FastLDMI/Audit/Peak/Keys.lean) では零ならキー照会を省き、非零なら [二回のディレクトリ参照](../FastLDMI/Execution/Directory/Probe.lean) を計上します。[`descend_ok`](../FastLDMI/Audit/Peak/Walk.lean) は [`Parcel.walk`](../FastLDMI/Blocking/Pipe/Tier/LiteWalk.lean) が直前に調べる保留中の添字も含みます。
4. **除算と二回目の走査**　[`safe_ok`](../FastLDMI/Audit/Peak/Scale.lean) は分母を零判定し、零なら定数の零を返し、非零のときだけ除算します。[`rank_ok`](../FastLDMI/Audit/Peak/Rank.lean) は [`rankProbe`](../FastLDMI/Blocking/Pipe/Tier/LiteProbe.lean) の一回目の結果によって次の走査を決めます。二回目は [係数を共有して各座標の差を計算](../FastLDMI/Audit/Peak/Stream.lean) します。差の行を記録する場合は [`blend_ok`](../FastLDMI/Audit/Peak/Blend.lean) が [各座標への書込み](../FastLDMI/Audit/Peak/Scatter.lean) を計上します。

### 呼び出し元との対応

| 実行箇所 | 対応する追加定理と条件 |
| --- | --- |
| [`Station.residentFlat`](../FastLDMI/Blocking/Pipe/Tier/LiteCacheFlat.lean) | [`flat_ok`](../FastLDMI/Audit/Peak/Flat.lean) は既存の行ハンドルが格納値を表すという条件で、[二つの参照を選び](../FastLDMI/Audit/Peak/Peek.lean)、ピボットの比を求めます。後続の更新、非零フラグの照会、登録処理等の費用を残した不等式です。 |
| [`sourceReply`](../FastLDMI/Blocking/Pipe/Tier/LiteSourceReader.lean) | [`answer_ok`](../FastLDMI/Audit/Peak/Answer.lean) は最初の候補での零判定から行の順序を決め、[書き込んだ行を使って第二の端点を選択](../FastLDMI/Audit/Peak/Source.lean) し、返答全体を照合します。 |
| [`Sensor.look`](../FastLDMI/Blocking/Pipe/Tier/LiteSensorTurn.lean) | [`turn_ok`](../FastLDMI/Audit/Peak/Turn.lean) は成功時だけ選んだ添字で書込みを行います。[`visible` と `look_bound`](../FastLDMI/Audit/Peak/Look.lean) は、`Mini.store` で表現した入力で次に渡す行が一致すること、および他の処理の費用を確保した上での時間上界を証明します。 |

これらの結果は、上記の具体的な手続きに対する局所的な精密化です。直接読出しの入力配列、行ハンドル、位置マスクは呼び出し元から供給されます。`Pulse.ref` に任意の Lean 式を入れた場合の安全性や、任意の述語を指定料金で走らせられることまでは主張しません。実行全体との関係は [実行記録と停止性](Execution.md)、他の複合操作は [費用の検証箇所](Metering.md) を参照してください。
