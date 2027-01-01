# 保存行列の出所と、上書きできる領域

`FastLDMI.CellOrigin` を読み込む。以下の定理の名前空間は
`FastLDMI.Audit.CellOrigin`。元のプログラムを変更せず、値と費用を照合する補足証明である。

## 共有する行列と保存する情報

`Replay.Code.save` と `Tier.Install.View.attach` の意味上の行列には
「ラベルが同じなら零、異なれば表のその成分」という式が出てくる。
実装では、同じ再生区間を通じて共有する読取り専用表を一つ固定する。
各時点の `Ticket V` に保存するのはラベル配列と価格配列の参照だけで、
体の型すら引数に取らない。参照先を再帰的に評価する命令もない。

* `Written` と `Dense.slot` では、行の参照と行内の個別要素の両方に
  `Cells.table` の書込みを要求する。各表の構築時間は同じ実行から得る。
* `run_exact` と `sealed_exact` は実引数で各ループの履歴、共有表、
  最終出力表と時刻の等式を与える。後者では最初の二つのグリッドを両方課金する。
* `Ticket.locate` は子孫の保存記録まで追跡する。新しい各記録の参照先は
  初期配列または先行する有料の表作成結果で、確保の7操作も当該履歴に収まる。
  一般の初期状態では入力から継承した部分木も認める。
  一方、高位ピボットの初期状態 `Ground.Code.prepare` には保存済みの内部節が
  ないことを `Start.prepared` で確かめる。この場合には `high` と `Covers.fetch`
  により、後続のイベント読出しを初期状態の例外なしで処理できる。
* `Uses.actual` は二つの履歴から作られたノードに対する
  `Global.Seek.corner` の実際の両方向比較を扱う。価格和の検査、ラベルの
  検査、必要なときだけ行と成分の読出しを行う。
  `Later.fetched` は後の `Unroll.unroll`、イベント配列化、`Harvest.Code.lookup`
  のイベント参照分岐をつなぐ。どの添字を参照するかは元の処理で既に決まる。
  出所を示す存在量化子を実行時の探索には使わない。

## 高位ピボットの作業領域

`Reframe.replay` は行列 A を `Thaw.restore` に渡した後、最終組の第二成分に
同じ A を返す。関数的な定義では元の値は保存される。
単純にすべてを破壊的な上書きに置換すると、ここで参照が衝突し得る。

* `Trigger.packet`、`Trigger.fires`、`Trigger.square_front`、`Trigger.writes` は、長さ正の正当な
  `Prefer.Ready` のラベル列を使った最初の復元で、行と成分の書込みが
  実際に発生することを示す。書いた値が元と同じ場合もある。
  `Trigger.singleton` は単一の正当なイベントで表全体が不変であるための
  必要十分条件を与える。
* `Isolated.replay` はまず行列 A を全成分コピーし、その専用領域で復元する。
  `Buffer.pending_ready` と `Buffer.Ready.read` では、同じ段階で必要な
  加算項の成分配列が、後続の書込み前に既に作成されている。
  `Buffer.restore_exact` で各段の入出力と費用をつなぐ。
  `replay_history` はこの表を全ノードで共有し、最後に根の表を別に構築する。
* 一辺を n とすると `copy_exact` の上界は 4+n(8+6n)、
  `paint_exact` は 4+n(8+10n)+8、元の `render_min` は少なくとも
  4+n(8+19n)+10。追加の接続1操作を含む合計が n≥4 で元の時間以下に
  なることを `two_writes` が示す。
* `Isolated.exchange` は実装 `Summit.positive` の `exchange` の全引数で
  元と出力が等しく、実行時間が元以下である。公開寸法での n≥4 は
  `Isolated.dimension` が示し、空入力も含む。`Isolated.Fits.reserve` は
  元の償却費の不等式を同じ予備費と上限で引き継ぐ。

## 添字区間

`Counters.clear_fits` は `Tier.Visible.clear` の `ordinal` を、残数と添字の
加減算で一つずつたどる二つのループに置き換える。`Counters.walk_exact` は
右畳込みの順と処理費を保存する。長さ n のリストを無料で初期化しない。
`Counters.scan_fits` では、先に全成分を別の表に複製すること、元と同じ二つの
判定で更新を実行または省略すること、走査全体の値の一致と時間の上界を示す。

この補足は上記の手続きとその実引数関係を対象にする。独立した配列の
一要素読書き、定数個の参照の保存、比較と分岐を扱う高水準の証明であり、
具体的なヒープ配置、回収、Lean 実行系の参照カウントのモデル化は含まない。
