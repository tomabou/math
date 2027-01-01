# キャッシュで保持する2表の有限性

[FastLDMI.FiniteCargo](../FastLDMI/FiniteCargo.lean) は実際の制御器が保持する `Manual.Book` と `Slate.Register` を扱います。キャッシュの内容を `x` とすると、それぞれ `x.2.1` と `x.2.2.1` に当たります。どちらの行も仕様では自然数を添字に持ちます。実際に保持する表は、軸 `v` の長さを使って列番号を `0,...,v.len` に制限できます。空のままの領域は既定値 `none` として表現します。

## 主な結果

補題の名前空間は `FastLDMI.FiniteCargo` です。

- [Tables](../FastLDMI/Audit/FiniteCargo/Tables.lean) の `Within L x` は、全行で `L` 以降の値が両方の表で `none` になることです。`Stored x` はそのような共通の自然数 `L` の存在です。`Stored.finite` は元の2表を復元する有限表を与えます。
- [Fixed](../FastLDMI/Audit/FiniteCargo/Fixed.lean) の `Bounded r G` は`G` が空か、同じ幅の `Dock` に保存されて `Stored` を満たすことを表します。[Memory](../FastLDMI/Audit/FiniteCargo/Memory.lean) の `absent`、`installed`、`Bounded.adjust`、`Bounded.update`、`Bounded.next` が保存を示します。ここで「幅」は`Cargo` の型に付く補助座標数で、表の列数とは別です。
- `Fixed r L G` は同じ列上限 `L` を指定します。[Physical](../FastLDMI/Audit/FiniteCargo/Physical.lean) の `Fixed.expose` は、上限を `r.axes.len + 1` にすると [既存の有限表](Rows.md) がそのまま使えることを示します。`Rows.key` は空でない各セルに `Slate.Rows.Serves` を与え、`Rows.set_exact` は上書きした有限表から完全な仕様表が復元でき、費用も一致することを示します。
- [Maintained](../FastLDMI/Audit/FiniteCargo/Maintained.lean) の `boot`、`watch`、`response`、`refresh` は [CellAudit.Linked](../FastLDMI/CellAudit/Trials.lean) を介して選択済みの制御器につながります。`attempt` と [Trials](../FastLDMI/Audit/FiniteCargo/Trials.lean) の `loop`、`batch` は試行の停止と反復の両方を対象にします。これらには固定上限を保つ `Fixed` 名前空間の補題もあります。
- [Racks](../FastLDMI/Audit/FiniteCargo/Racks.lean) の `ValidRack` と `FixedRack` は `boot`、`watch`、`refresh`、`batch` の4項目です。`refresh` が `q.update`、`boot` が `q.rebuild` に対応します。`high` が `Marked.high`、`rack` が `Concrete.clear` 後の値、[Device](../FastLDMI/Audit/FiniteCargo/Device.lean) の `device` が先頭の設定処理を含む実装です。[Selected](../FastLDMI/Audit/FiniteCargo/Selected.lean) の `selected_bank` と `compiled_bank` は元の公開寸法で選ばれた上位手続きに適用されます。
- `selectedRig` は実際に計算した設定から得る `Rig` です。`width_lower` はその軸の長さが2以上であることを示します。`device_length`、`selected_length`、`compiled_length` はいずれも `r.axes.len + 1` 個の列で4操作の出力が収まるという `FixedRack` の証明です。

## 固定上限が保たれる理由

[Script](../FastLDMI/Audit/FiniteCargo/Script.lean) の `plan_bound`、`route_fits`、`execute_fits` が書込み先を調べます。葉で使う番号は1または2です。分岐では、抽出した重複のない列の長さ、または空の場合の1を使います。どちらの表でも `L > 2` と `L > v.len` が成立すれば十分です。任意の入力に対してこの二条件を満たす一つの選び方は `max 2 v.len + 1` です。

[Visit](../FastLDMI/Audit/FiniteCargo/Visit.lean) では、登録する計画を分割し、前半で更新されたレジスタを後半に渡します。[Plans](../FastLDMI/Audit/FiniteCargo/Plans.lean) の `Plans.pack` と `Plans.transfer` が、データの移動で計画の列番号が変わらないことを保証します。[Feed](../FastLDMI/Audit/FiniteCargo/Feed.lean) の `Rows.archive` と `Rows.emit` が実際の2種類の書込みを扱います。削除の向きでは新しい値を書かないため、`Within.revise` は古い記録列について追加の条件を必要としません。

表の復元に使う `limitRow` と `total` は証明用の写像です。実行時に表全体を複製する操作は追加しません。処理中の各項目がどの手続きから生成されたかは、独立した [CellAudit](../FastLDMI/CellAudit.lean) の結果と併用できます。
