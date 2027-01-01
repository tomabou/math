# 集計式と条件分岐の検査

[FastLDMI.BranchCosts](../FastLDMI/BranchCosts.lean) の同名の名前空間に、元のアルゴリズムで費用をまとめて計上する箇所の補足証明があります。表と配列は添字で直接読むモデルです。返り値や変換後の配列を照合する証明用の写像は実行しません。

## 動的辞書

[Registry.budget](../FastLDMI/Blocking/Pipe/Tier/LiteRegistry.lean) が計上する額は、実費に更新後の残高を足し、更新前の残高を引いた自然数です。結果が負になる場合はゼロになります。[Direct.step_balance](../FastLDMI/Execution/Directory/Balance.lean) は、この実費を実行した命令の個数に対応づけます。[cancels](../FastLDMI/Execution/Directory/Covered.lean) は同じ表を順に使うときの合計、[fresh](../FastLDMI/Execution/Directory/Public.lean) は初期化を含めた上界です。残高ゼロで始めると、実費と最後の残高の和は計上額の合計以下です。

[Credit.settles](../FastLDMI/Blocking/Pipe/Tier/LiteCredit.lean) は区間の端点の残高を使い、途中の残高を重ねて使わないことを示します。[runBurst](../FastLDMI/Blocking/Pipe/Tier/LiteBurstRun.lean) は入力・出力後の状態を次の反復に渡します。[warmup_zero](../FastLDMI/Blocking/Pipe/Tier/LiteWakeCash.lean) は開始時の各装置の残高を確認します。辞書の比較・再構築の内訳は [Directory.md](Directory.md) にあります。

## 同じ返り値と同じ計上額

* [move_exact](../FastLDMI/BranchCosts/Transfer.lean) は [Activation.transfer](../FastLDMI/Blocking/Pipe/Scalar/RefundStep.lean) のリンクを一度だけ読みます。リンク先から取る量を一度比較して決め、先にリンク先を、次に現在位置を書きます。二つが同じ位置でもこの順序です。二方向の切捨て差は、一度の比較と非負の減算一つ、ゼロ一つで得られます。リンクなしの21操作、ありの26操作を元の費用に照合します。[purchase_eq](../FastLDMI/BranchCosts/Forecast.lean) は別々に確保した3配列を使う返金処理から、購入ループ全体へこの実装を代入した結果です。
* [tick_time](../FastLDMI/BranchCosts/Scatter.lean) は [Latch.scatter](../FastLDMI/Blocking/Pipe/Tier/Clip.lean) の1行に、登録表の1レコードと入力マスクの2ビットを使います。1番目のビットを二つの判定で共有します。2箇所の書込みがあれば37、なければ36操作です。[scatter_eq](../FastLDMI/BranchCosts/Suffix.lean) は添字リストを構築せず、降順カウンタにより同じ順で更新する実装です。空の場合も出力配列の確保を支払います。[registered_clip](../FastLDMI/BranchCosts/Registered.lean) は [Tips.register](../FastLDMI/Blocking/Pipe/Tier/Placard.lean) が作った表をそのまま使い、各添字の分類を繰り返しません。外側の走査の予算を残したまま、マスク差と個数を含む `clip` の値・費用に一致します。
* [flatSetup_eq](../FastLDMI/BranchCosts/Owner.lean) は [TF.setup](../FastLDMI/Arms/TF/Assemble.lean) の集計を展開した [setup_exact](../FastLDMI/Audit/Sites/Setup.lean) を使います。各所有者のレコードには基点とピボットを置き、行の評価を終えるとピボット欄を行への参照で置き換えます。マスクの1セルには、それぞれ表と基点の読取り・比較を2組、通過したら行と成分の読取りを充てます。タグを作る際も、比較時に読んだ基点をそのまま使います。

## 同じ返り値と元の計上額以下の実行

[openSet_refines](../FastLDMI/BranchCosts/OpenSet.lean) は [TJ.Loom.openSet](../FastLDMI/Arms/TJ/Loom/Allow.lean) に対し、子の行を最初の成功まで検査する手順を与えます。`M.Shows`、ビット表の対応、子の辞書と行の順序は、既存の [maskBits_exact](../FastLDMI/Audit/Sites/KeyBundle.lean) および [open_exact](../FastLDMI/Audit/Sites/Allow.lean) と同じ仮定です。[active_refines](../FastLDMI/BranchCosts/OpenSet.lean) は実装側の `maskBits` と直接比較し、この段階ではそれらの仮定を必要としません。

[probe_fits](../FastLDMI/BranchCosts/Guards.lean) は [quick](../FastLDMI/Audit/Sites/Member.lean) と同じ条件ジャンプを使います。保存済みの長さを使い、スタンプ、範囲比較、逆引き、鍵比較で高々4操作です。比較の行先を次の判定または次の行に設定するため、判定結果ごとの論理積や否定の計算が加わりません。

[rowTest_fits と seek_refines](../FastLDMI/BranchCosts/Seek.lean) は行の先頭判定、先頭・末尾と相手の取得に5操作、3回の表照合に12操作、ビット・ピボット・列の判定に5操作を割り当てます。列番号は非負で、未登録を表す1セルの値を `-1` としたときの比較を `column_matches` で検証します。成功時の返却には、未訪問の末尾に確保されていた費用のうち1操作を使います。成功した行より後を訪問しないので、ここでの結論は費用の上界です。

[install_ok](../FastLDMI/BranchCosts/Columns.lean) は [installPins](../FastLDMI/Audit/Sites/KeyFinish.lean) の準備と更新を、以前の値が任意の整数表に置き換えます。子の行だけに未登録値を書き、登録時には求めた列番号をそのまま格納します。所有者とマスク、子の行での列ラベル、設置費用が元の処理に対応します。[installed_seek](../FastLDMI/BranchCosts/Installed.lean) はこの表を直接読み、`finishKeys` から得る子の応答を使った元の判定と比較します。子の範囲外の列ラベルに関する仮定はありません。
