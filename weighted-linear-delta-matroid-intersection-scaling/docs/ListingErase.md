# 命令の実行と証明用データの分離

`import FastLDMI.ListingErase`。以下の補題の名前空間は
`FastLDMI.Audit.ListingErase`。

[Listing](Listing.md) の公開命令列について、制御や番地を計算する手続きと、その仕様を記述する等式・ポテンシャルを区別する。命令の入力型は呼出先に依存するので、呼出表の等式を使って同じ列を読み替える。

* [Counter](../FastLDMI/Audit/ListingErase/Counter.lean) の `from_columns` と `count_ready` は、制御値の `slots` が実際に計算した列数であり、課金された列挙の返すリスト長に等しいことを示す。`addresses` はそのリストを受け取り、`assemble` は確定した番地数で表を作る。`runtime_eq` はこの実装が返すキャッシュ設定と元の設定の等式で、設定中の構築手続きも含む。長さの等式は型を合わせるための証明であり、実行時に仕様のリストを別途作らずに済む。
* [Motion](../FastLDMI/Audit/ListingErase/Motion.lean) の `interpret` は `Steps.runMicro` の返り値と演算列を使う。開始点や該当箇所の存在を表す述語を実行時の判定器に渡さず、コード中の試験を順に実行する。`high_eq` はこの方法による移動処理と元の処理が、値・時間を含む `Pulse` として一致することを示す。
* [Book](../FastLDMI/Audit/ListingErase/Book.lean) と [Select](../FastLDMI/Audit/ListingErase/Select.lean) は [ChoiceErase](ChoiceErase.md) の `working` と `directBuild` を使う。`accountFree_eq` と `clockBook_eq` により、ポテンシャルやその上限の計算を実行側に要求せずに同じ呼出表が得られる。
* [Header](../FastLDMI/Audit/ListingErase/Header.lean) の `installed_header` は、再構築・監視・一括処理の実行記録が `stamp` の評価と保存で始まることを示す。`stamp_pay` により、次の手続きが受け取る値は `p := preset ... >>= unpack` の返り値である。接頭部分には `p.time` に加え、依存する引渡し・参照・保存の各 1 単位が入る。

[Public](../FastLDMI/Audit/ListingErase/Public.lean) の `charges` は任意の公開命令列に対し、各命令の費用列、元の制御命令列、長さを保存する。`count_eq` が総費用 `operationCount` の一致、`operates_iff` が同じ入力・出力に対する `Operates` との同値を与える。交代行列の入力では `executes_iff` により `Executes` にも接続する。型の読替えは等式による移送で、証明中の `List.map` や `List.sum` は記録を比較・集計するための数学的観測である。

ここでの等式は実行とその費用についてのもの。Lean の全補題から古典論理を除去する主張を含まない。下請けを表す `Pulse.call` の適用条件については [GuardAudit](GuardAudit.md) も参照。
