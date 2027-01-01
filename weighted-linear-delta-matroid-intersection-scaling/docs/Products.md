# 走査回数と一回分の料金の照合

[ProductAudit.lean](../FastLDMI/ProductAudit.lean) は、複数回の処理を積でまとめて課金する箇所に、同じ入力を処理するループとスカラー演算を与えます。等号は元の料金との一致、不等号は元の料金の範囲内での実装を示します。操作記録は実行時間を数えるための観測値です。

## 選択と出力表

* [`Relay.makeTrace`](../FastLDMI/Window/Relay/Seal.lean) の二表は、[各アドレスを一回ずつ書く手続き](../FastLDMI/Execution/Relay/Pass.lean) によって作ります。`Gliding.TraceAudit.writes` は二表の各位置への書込みが一回であることを示します。最初の表は元の代表と所有者を調べ、次の表はその結果で投票結果を引きます。各表のループに一要素あたり 7 操作、各要素の処理に 5 操作と 3 操作を使い、合わせて $22n$ です。定数部分と投票を含め、`exactTrace` は値と費用を照合します。
* [`Print.typeset`](../FastLDMI/Blocking/Typeset.lean) に対する `Blocking.Regions.Print.Folio.exactTypeset` は、七つの配列作成それぞれの [`MM.tabulate`](../FastLDMI/MM/Core.lean) の中で、行表への参照、指定セルの読出し、手続きへの移行を課金します。全 $2m+1$ 位置を処理します。第八の配列では呼出し先の `send` が行を取得します。
* [`Gale.showAll`](../FastLDMI/Gale/Sheet.lean) に対する `Audit.Sites.Charge.exactShowAll` は、圧縮された代表列から添字を取り出す三操作を各 [ラベルの作成](../FastLDMI/Audit/Sites/Issue.lean) に配分し、添字表が有効であること、返す表、費用を確認します。

## 複数始点の走査

* [準備済みの行列と始点列](../FastLDMI/Audit/Sites/RawSources.lean) に対し、`Audit.Flash.Walk.installed_pass` は [`BuildMany.panel`](../FastLDMI/Arms/TJ/BuildMany/Fill.lean) と [`Queue.flash`](../FastLDMI/Arms/TJ/Queue/Prime.lean) を続けて実行する費用上界です。子の行リストが所定順であるという `Ordered` 条件を使います。始点の列はタグだけで活性と分かります。物理列だけが軸全体を走査し、各位置でタグ、最大三回の配列読出し、体の零判定を用います。始点の記録とマスクはいずれも任意の古い内容から始められます。未登録の始点を参照しないため、`install_ok` により既定の零行の $4n$ は使わずに済みます。
* [`Audit.Sites.Stop.check_ok` と `replace_ok`](../FastLDMI/Audit/Products/Stops.lean) は [`Seed` の二重走査と候補置換](../FastLDMI/Arms/TJ/Seed/Check.lean) の終端判定まで含めます。順序済みリストと索引の下で、内側の走査は四操作の所属判定の否定を初期値とします。一列分の固定料金 5 の最後の一単位で内側ループの終了を判定します。

## ブロッキング処理

* [`Sizing.sizes_ok` と `sizes_safe`](../FastLDMI/Audit/Products/Powers.lean) は [`Curve.dimensions`](../FastLDMI/Blocking/Pipe/Scalar/Sizes.lean) の九つの指数を、途中の積や差を共有して 33 操作で求めます。引数の受渡しと結果の記録を合わせてもべき計算の外側は 77 操作以内です。基数が正で、最大の指数とそのべきが上界以下という条件の下で、記録した整数の大きさも確認します。
* [`DirectKeys.opening_ok` と `front_ok`](../FastLDMI/Audit/Products/Keys.lean) は [選択](../FastLDMI/Blocking/Pipe/Tier/LiteOpening.lean) と [通知](../FastLDMI/Blocking/Pipe/Tier/LiteSensorDoor.lean) で、各キーを三回の読出しと一回の分岐で得ます。通知の二つのページは、入力の行参照が実際の行を表すという条件で、[各セルのコピー](../FastLDMI/Audit/Peak/Load.lean) を使って実装します。未記入の位置は表現上の零です。ディレクトリの併合自体には別に [既存の償却会計](../FastLDMI/DirectoryAudit.lean) が適用されます。
* [`PivotCost.installed_ok`](../FastLDMI/Audit/Products/Pivot.lean) は [`Stage.residual`](../FastLDMI/Blocking/Pipe/Tier/LiteResidue.lean) の分母を一度読みます。零なら行参照をそのまま返し、非零なら分子を読み除算し、[課金済みの行更新](../FastLDMI/PageAudit/Scale.lean) を呼びます。数値順の軸、準備済みページ一覧、有効なセルとフラグが一致する `Same` 条件の下で、ページ範囲外に古い値があっても結果の行、再利用条件、費用上界を保証します。
