# キャッシュに保存した手続きの出所と費用

[FastLDMI.CellAudit](../FastLDMI/CellAudit.lean) は、動的な表に入る `Cell.matrix`、`Cell.support`、`Delivery.Stage.core` を取り上げます。配列と手続きは参照で渡すモデルです。

## 生成と更新

[compiled_bank](../FastLDMI/CellAudit/Selected.lean) は、入力の寸法から選ぶ `Program.selected` の上段を、実際の探索 `Platter.Concrete.search`、再帰的な供給元、局所深さで固定した `Falcon.solve` に結び付けます。[ValidRack](../FastLDMI/CellAudit/Selected.lean) は初期化と監視の開始が条件 `Kept` を満たすこと、更新と探索がこの条件を保つことを示します。探索では試行上限を増やして再試行する分も [Audited](../FastLDMI/CellAudit/Trials.lean) に含めます。

[Born](../FastLDMI/CellAudit/Origin.lean) は初期セル、または以前のセルを使った `Clay.accept` による生成を表します。登録時は [左右の再帰](../FastLDMI/CellAudit/Register.lean) の間で更新した表を渡します。[Stored.revise](../FastLDMI/CellAudit/Memory.lean) は古い段を取り出してから作り直す経路を覆い、保持と置換のどちらも同じ生成条件を保ちます。[Born.handles](../FastLDMI/CellAudit/Origin.lean) がセルの二つの手続きの実体を特定します。[Issued.runs](../FastLDMI/CellAudit/Stages.lean) は登録時と撤去時の両方向で、各段を [PressAudit.Runs](../FastLDMI/PressAudit/Leaf.lean) の直接実装に置き換えると値と時間が一致することを示します。

## 参照と呼出し

[lookup_time と expose_time](../FastLDMI/CellAudit/Use.lean) により表の一項の取出しは登録の有無によらず 16、空欄用セルを一度作る分を含む `Slate.load` は項数を L として 19 + 31L です。どちらの手続きもこの時点では起動しません。[行列と書込みの参照を集める走査](../FastLDMI/CellAudit/Bundle.lean) はそれぞれ 4 + 9L です。

[Presented.exact](../FastLDMI/CellAudit/Use.lean) は探索が準備の返した表を受け取り、`Rig.locate` の時間が 73 + 計画の時間 + [lookupCost](../FastLDMI/CellAudit/Use.lean) + その入力に対する探索時間になることを示します。`lookupCost` は通常データの二つの走査、`Slate.load` と固定費を含みます。

[pull_time など](../FastLDMI/CellAudit/Calls.lean) は行列の読出し、書込み、問い合わせ、各列への段の適用の計時を展開します。[engines と writers](../FastLDMI/CellAudit/Calls.lean) は末尾から処理した結果を次の引数にし、呼び出した分の時間を加えます。対象外の書込みでは分岐と走査にかかる分だけを加えます。[bundle_time と lift_time](../FastLDMI/CellAudit/Bundle.lean) と [fast_cost と rows_time](../FastLDMI/CellAudit/Bundle.lean) は合成・局所化と、準備時・利用時それぞれの `up` の実行を含みます。

これらは固定された上段の各入口に対する生成・保存の証明と、各呼出しの正確な計時です。初期化と更新を経ずに外部から任意の手続きを書き込んだ表に対しては、生成元の保証はありません。
