# 行の一致判定を減算と零判定で実行する

`import FastLDMI.ResidualTests`。以下の定理は
`FastLDMI.Audit.Residual` にある。二つの体の元を比較するには、一つからもう一つを引き、入力の一引数零判定 `z` を適用する。条件は `LDMI.ZeroOracle z` である。実装は [TrailSteps の基本操作](../FastLDMI/TrailSteps/Primitive.lean) を使う。

[Base](../FastLDMI/Audit/Residual/Base.lean) の `check_trace` は
`B i x = c * B j x` に使う操作列を示す。行参照とその中の単一要素参照を各行で一度ずつ行い、係数読出し・乗算・減算・零判定を続けると8操作になる。`check_val` が真偽値を照合する。
`witness_eq` は保存された照会結果の候補を使う `DNS.known` の分岐と費用を保存する。係数が零なら6操作、非零でクラス名が違えば8操作、同じで候補なしなら11操作、候補があれば21操作である。

[DNS](../FastLDMI/Audit/Residual/DNS.lean) の `point_eq` と `leafCheck_eq` は葉の23操作を照合する。`query_eq` は両方の検査を [DNSClock.collect](../FastLDMI/DNSClock/Query.lean) の全再帰段で置き換える。右の子に渡す残量は左の子の回答数から得る。`collect_eq` がもとの `Seg.collect` の出力と時間につなぐ。

[Quiet](../FastLDMI/Audit/Residual/Quiet.lean) の `quiet` は疎な行の保存済み添字列を末尾まで処理する。長さを `k` とすると、`quiet_time` は常に `3 + 15*k` 操作を示す。検査済みの値が偽でも残りの費用を省かない。`contact_eq` と `links_eq` は [連絡表の全項目](../FastLDMI/Audit/Sites/Edges.lean) の値と時間の一致を示し、入力の行記述子が整っていれば `arcs_eq` で `Arms.Coordinates.arcs` まで接続できる。

各照合で保存するのは返り値と総費用である。元の `Measured` に個別の操作名は残らないので、細かい操作名はここで構成した実行列から読む。
