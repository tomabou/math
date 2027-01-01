# 再帰の内側での命令と実行の対応

[内側の呼出し](../FastLDMI/Gate/Recursive/Stitch.lean)で `FastLDMI.Gate.Recursive.Stitch` を読み込む。定理は `FastLDMI.Gate.Recursive` にある。

- `synchronized` は `Raw.logger q j y t` の任意の実行を、同じ `j,y,t` の `Raw.logger p` に移す。必要な条件は上位の batch 以外の設定が同一であることと、同じ命令入出力および時間に対する `Global.execute` の包含である。`paired` は両側の Trace.last と、各閲覧対象の活動・費用のリスト billed を照合する。Trace.last は全ゲージ履歴を含む。
- `forced_billed` では、元のコントローラの命令が決定的なら、元の任意の実行で記録された各 (command, k) について制限付きコントローラでも同じ k の実行を得る。任意の再生結果の時間を得る `exact_time` は、各操作の Plan.erase で元の出力への時間を復元し、操作の決定性と比較する。
- `route` はログ内の全 first/next の子実行を順にたどり、命令を発行できる葉の Console.interface を抽出する。この射影だけで時間総計を求めることはしない。スケールの操作、入力準備、記録用のゲージ計算、終了処理を含む全時間は `chainLog` と `sumCost` および `shift_cost` によって別途一致させる。
- `invoked` は任意の実際の `Concrete.invoke` から、サイズ比較の真の枝と、計算された設定値・選択された機器での実行を復元する。`cost` にはサイズ比較、設定、ジャンプ、ロガーの費用がすべて入る。
- `setup` は `Concrete.build` から小さいサイズの `Roster.lowerSource` を用意する。`selected_eq` は任意の適合する `Concrete.Prior` でこの機器が使えることを示す。`guarded` は同じ prior を保持してこの階層だけの検索を制限し、`Gate.serves` と `Spiral.subcall_ok` で停止性を得る。`recover` はその実行と通常の実行の決定性で、値と時間の一致を導く。選択のために実行時の停止判定は行わない。
- `invocation` は `InputOK` と実際の `Concrete.invoke` の実行から `size i < N` および `Checked` な実行の存在と、元の全再生に対する `Checked` を得る。`Checked.searches` は全 batch の extra と `Gate.legal` を与える。後者はアクセスされる全 solve 入力が `Gate.allowed` を満たすという述語である。`available` は同じ入力条件とサイズ減少から実行の存在を示す。
- `stitch` では実際の `TS2.Stitch.query` を使う。通常の `Source.Legal` と `i ≤ 12*hstar` に加え、`Legal A` と各重みが N 以下であることを仮定する。これで上の `InputOK` を導き、`front`・内側の呼出し・`back` と継続の結果、費用を合成する。任意の停止しない下請けや意味条件を満たさない不正入力について `Checked` を主張するものではない。
