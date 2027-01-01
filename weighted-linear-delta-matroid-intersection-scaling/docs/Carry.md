# 実行記録上のキャッシュの引き継ぎ

`FastLDMI.Audit.Carry` は、命令列に対する帰納法と桁をまたぐ帰納法を分けている。対象の述語 `G : Cargo T I K → Prop` は任意で、キャッシュが占有する値だけに依存する。`Safe G r` は `r.extra = some e` ならば `G e.2` とする。`extra = none` のときは何も仮定しない。これは `extra = some (_,none)` でも条件なし、という意味ではない。

* `Policies G p` は４つの保証を要求する。`rebuild` と `watch` は出力に対する `G`、`update` と `batch` は入力が `G` のときの出力に対する `G` を保証する。
* `effect` は `Global.command` の各分岐の書き込み後を調べる。`reset` は `rebuild` または以前の補助データを保持したままの書き込み、`watch` と `batch` は `writeReport`、`raise` の上位分岐は `writeLift` を通る。`release` は `extra` を消す。他の経路では `extra` がそのまま返る。`installed` は先行する `commit` の出力を見て `Global.execute` に適用する。
* 桁の初期化で `Raw.storage.mount` は `extra = none` を返す。`follows` は `Child.commands_replay` による連続な命令列へ `installed` を繰り返し適用し、最終状態および個々の命令の入出力を保証する。
* 次の桁における新規のマウントの前、`Material.before` には直前のページからの `tree` 呼び出しがある。`Digits.Law` は実行された `Scaling.Script` の各 `.next` が条件を満たす直前の答えを受け取ることを示す。`Digits.complete` はこの情報を `Whole.outer` の前処理と後処理を含む列に持ち上げる。したがって、この木の読み出しに対しても実際の入力ページを保証する。
* `routed` が `P.routed test J s f` から `Console.route P f` の全要素を `Good G` とし、`command` が入力と出力の両方を `Safe G` とする。`Policies` 以外のサブルーチン正当性、恣意的な初期条件、コスト上界、決定性、一意性を仮定しない。
