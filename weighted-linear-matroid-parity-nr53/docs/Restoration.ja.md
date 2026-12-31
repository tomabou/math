# D.7 の同時復帰から一桁の計算量まで

第4版の原稿における補題 D は、一期間の終了時に、**その時点で露出していた実対の所属と残存単点を保ち、保留した全ての葉を一つの実基底と通常の辞書へ戻す**手続きである。ここでは式 (D1) の時間をどの実行に対して証明し、W.8 の回数とどう掛け合わせるかを追う。ファイル名は `NR53` ディレクトリ内の Lean モジュールを指す。

復帰に要る主要な積の短辺を $M=u^{12}$ で抑える。一回の復帰の行数依存は $u^{15}M^\delta$、一桁の復帰回数の行数依存は $u^5$ である。したがって幅 $N$ と対数因子を除く積は

$$
 u^5 u^{15} M^\delta = u^{20} M^\delta = M^{5/3+\delta}.
$$

以下では対数因子と再価格の別会計も含めて確認する。

## 1. 変数と寸法

| 記号 | 意味と根拠 |
|---|---|
| $r,n$ | 原入力の行数と列数。対の個数を $p$ とすれば $n=2p$。[Allowance.lean](../NR53/Allowance.lean) の `Phase.width` は $2p$、`Phase.size` は $2p+r$。 |
| $r_\ast,p_\ast$ | 一桁の試行 `t.task.1` の行数と対の個数。補助列や私有対を含む。原稿の行数 $m$ の役を $r_\ast$ とその上界 $M$ が担う。`Ledger` の補題の局所名 `m` は現在の軸数や対の個数を表す場合もある。 |
| $u,\eta$ | [TieLabDigitSizes.lean](../NR53/TieLabDigitSizes.lean) の `root t = Interval.scale (28*t.task.1.rows+5)` が $u$。復帰側の自然数 `η` には [LapwingCartBoxed.lean](../NR53/LapwingCartBoxed.lean) の `Job.boxed` で同じ `a.1.u` を渡す。原稿の $\preceq$ に現れる任意の小さな実数とは役割が異なる。 |
| $M$ | この解説で $M=u^{12}$ と置く。[TierSize.lean](../NR53/TierSize.lean) の `Interval.cap`、`Interval.size` と `root_ge`、`root_le` により $28r_\ast+5\le M\le4\,\texttt{t.maxRow}$。 |
| $N$ | `span t = 4*t.maxSpan` に相当する幅の予算。`span_eq` では $N=4\cdot40960(r_\ast+2p_\ast)$。`root_scope` は $M\le N$ と $100(r_\ast+p_\ast+1)\le N$ を含む。中位帯の価格比較では $200N$ に拡大する。 |
| $\delta$ | 積の指数の余裕。$0<\delta\le1/2$。[TieLabOutputExplicit.lean](../NR53/TieLabOutputExplicit.lean) の `solve_explicit` は $\delta=\min(\varepsilon,1/2)$ を使う。原稿 W の時刻の増分とは区別する。 |
| $L(x)$ | [Problem.lean](../NR53/Problem.lean) の `logFactor x = Nat.log 2 (x+2)`。$x=0$ でも $L(x)\ge1$。 |

原稿 W.4、W.7、W.8 の閾値には $h=u^4$、$D_0=u^2$、$t_0=u^5$、$B_0=u^8$ が対応する。[TieLabLanePoint.lean](../NR53/TieLabLanePoint.lean) の `Trip.side` が $t<u^5$ または $u^8<t$ を判定する。期間中の時刻は数値一単位で二つ進むため、[LapwingCartClock.lean](../NR53/LapwingCartClock.lean) の `Job.panel_clock` は経過時刻を $u^2+2$ 未満とする。根から枝の内側の端までの累積長が初めて $4D_0$ を超える枝のうち、入口で $4h$ 行以上のものが仮想葉となる。

## 2. 同じ実行の値と時間を結ぶ箇所

[Machine.lean](../NR53/Machine.lean) の `Code.run` がスカラー演算と配列操作を数える。配列の配列を読むと得られるのは内側の配列への参照であり、その各要素にはさらに読出しが要る。実行時に渡すのは `a i` だけで、証明用の添字 `i` や `Size` の証明はプログラムへの入力に含まれない。

[Paid.lean](../NR53/Paid.lean) の `Paid F a f T` は一つの `Code` と定数 $C$ の存在を主張する。全ての入力添字 $i$ で `p.run (a i)` の第1成分が `f i`、その**同じ組の第2成分**が $C\,T(i)$ 以下となる。`Paid.grow` は上界の定数を調整する。そこで新たな実行時間を設定する操作はない。

[DelayPaced.lean](../NR53/DelayPaced.lean) の `Paced` は遅延読出しのある `Flow` 用である。`MeteredAt` は返り値、実行の有効性、追加読出しの上限 $K$、時間 $C\,T(i)(1+K)$ を同時に検査する。`Paid.paced` を介して通常の計算も組み込む。[InitLabReadAudit.lean](../NR53/InitLabReadAudit.lean) の `Flow.Returns.audited` が、実際に通った分岐、ループ、読出しの監査条件へつなぐ。

## 3. 実基底と辞書の一致を証明する順序

1. **D.1–D.3 の選択を固定する。** 入口の部分木と期間中の支点変更、補正、対応する軸番号を保存する。[LapwingRestoreHandoff.lean](../NR53/LapwingRestoreHandoff.lean) の `Ledger.Archived.handoff` は、実行した選択器のタグで `Every` を満たし、根の空係数を非零にする外積代数の元が存在することを示す。[LapwingRestoreRestitution.lean](../NR53/LapwingRestoreRestitution.lean) の `Restitution` は復帰する木、選択した実軸、物理表の一致をそろえる。[LapwingFreightPacket.lean](../NR53/LapwingFreightPacket.lean) の `Shipment.supply` は選択マスク、表、修正した解を含む `packet` を実際に作る。必要な選択器は、[LapwingReturnKit.lean](../NR53/LapwingReturnKit.lean) の `kit` が `Blocks.cover_algorithm` から取得する。

2. **D.4 の全入力上の等式を使う。** [WideLabCircuitAddresses.lean](../NR53/WideLabCircuitAddresses.lean) は入口の軸数を $n_0$ として `Ledger.span n₀ = n₀+n₀+n₀` を確保する。二つの追加領域で各葉の必須二軸を区別でき、旧支点と現支点が同じ場合も番地が衝突しない。[WideLabCircuitCompiled.lean](../NR53/WideLabCircuitCompiled.lean) の `Shelved.compiled`、`Shelved.pivoted` と [WideLabBoardMarkers.lean](../NR53/WideLabBoardMarkers.lean) の `wholeList` は、選択した実軸を埋め込んだ列と必須軸列の逆順を連結し、原稿の $Z\cup S$ に対応する主部全体の正則性を得る。$Z$ 単独の正則性は不要である。[WideLabBoardCheckout.lean](../NR53/WideLabBoardCheckout.lean) の `Closing.checkout` が一括反転後の実軸への制限を、[WideLabBoardReady.lean](../NR53/WideLabBoardReady.lean) の `Flipped` が接触表、実出力表、側の対応を記述する。

3. **D.5–D.6 の支点を三種に分ける。** [WideLabOdd.lean](../NR53/WideLabOdd.lean) の `Samples.kernel` は非零核から得る列が共通の非零倍率を除いて目的の一本列に一致することを示す。上部は `Registered.top_answers`、切断枝自身は `Registered.cut_answers`、その真の子孫は `Registered.low_answers` が担当する。ファイルは順に [WideLabDocketTop.lean](../NR53/WideLabDocketTop.lean)、[WideLabDocketCut.lean](../NR53/WideLabDocketCut.lean)、[WideLabDocketBelow.lean](../NR53/WideLabDocketBelow.lean)。[WideLabTicketData.lean](../NR53/WideLabTicketData.lean) の `Notice.make`、`Notice.grade` が形成価格、枝長、側をこの三通りで取り出す。

4. **試験結果を一つの辞書へ戻す。** [WideLabTrialSelection.lean](../NR53/WideLabTrialSelection.lean) の `Shelved.replay` は `Restored` に加えて、選択軸の一致、新しい支点列を表す `Saved`、支点の側と非零性を表す `Marks` を与える。[WideLabDocketRepair.lean](../NR53/WideLabDocketRepair.lean) の `Registered.replay` は計算した列とその試験結果を結び、`Restore.Granted` を導く。[WideLabReleaseRoute.lean](../NR53/WideLabReleaseRoute.lean) の `Finalized` と [WideLabReleaseInput.lean](../NR53/WideLabReleaseInput.lean) の `Granted` に、`AlignedFile`、支点の優先規則、可視性、対の向き、幅、件数、区間表の整合性が入る。

5. **一回の復帰で使う証明をまとめる。** [WideLabDischargeResult.lean](../NR53/WideLabDischargeResult.lean) の `Ledger.Archived.restore` が同一の `b := dispatchBox …` に対して `Masks.Size b η N δ` と `Completed … b … η` を返す。前者は次節の各ループの寸法を、後者は `b.present` に対する `Granted` を保証する。[WideLabDischargeReceipt.lean](../NR53/WideLabDischargeReceipt.lean) の `Completed` は修正された実対マスクと元の残存単点マスクを用い、可視範囲には行数 $4u^4+2$、道長 $8u^2$ を渡す。この情報を W.8、R.4 の観測に引き継ぐ。

### 原稿 D.6 と実装で試験の組み立て方が異なる箇所

原稿 (D6) は切断枝自身の奇主部に $z_a$ だけを含める。実装の [WideLabTrialTurn.lean](../NR53/WideLabTrialTurn.lean) の `Shelved.turn` は、必須二軸を備えた共通の接触表で、現支点一本の汎関数を試験する。真の子孫には、入口の局所表を使って先に通常の反転を行い、切断枝自身の節で保留した作用素を合成する。[WideLabTrialStrict.lean](../NR53/WideLabTrialStrict.lean) の `LowerRequest.check`、[WideLabTrialReplay.lean](../NR53/WideLabTrialReplay.lean) の `StoredCard.replay`、[WideLabRedoCut.lean](../NR53/WideLabRedoCut.lean) の `Booked.cut` がこの順序を正当化する。したがって旧局所表をそのまま (D8) の補正後の表と同一視する必要はない。補正を含む制限式自体は [WideLabBelow.lean](../NR53/WideLabBelow.lean) の `Compact.below` でも確認できる。

## 4. D.7 の一回分の課金

### 短辺を抑える

[WideLabDischargeDimensions.lean](../NR53/WideLabDischargeDimensions.lean) の `Receipt.size` が [WideLabBoxesWidth.lean](../NR53/WideLabBoxesWidth.lean) の `Masks.Size` を構成する。`Size.report` の帰結は復元用の `Script` について

$$
 \text{記録件数}\le200N,\qquad
 \text{幅}\le\text{入口の幅},\qquad
 \text{区間数}\le256M
$$

である。入口の下部記録は $N$ 件以下、期末の上部記録は $100N$ 件以下でよい。個々の記録について全軸の列を作ると幅の二乗が出てしまう。そこで原稿 P.15、P.18.2、D.7 に従い、確認すべき軸や切断位置で鎖を区切る。上部と下部の区間数を各 $128M$ 以下、各表で反転対象となる軸数を $48M$ 以下に抑える。

### 積と一括消去の共通上界

$s=9/4+\delta$ とする。原稿 X.1 の正方積の上界は、[Exponent.lean](../NR53/Exponent.lean) の `Formula.square` が整数係数のランク上界から固定公式を取り出し、[FastProduct.lean](../NR53/FastProduct.lean) の `square_product` が寸法に依存しない一つのプログラムにする。[Wide.lean](../NR53/Wide.lean) の `wideTime s a b` は $a^{s-1}b$。[RatioTariff.lean](../NR53/RatioTariff.lean) の `WideChoice.tariff` は二つの評価の小さい方を取り、`WideChoice.use_plain` がこの長方形積の式を上界として使えることを示す。

[WideLabHiddenPort.lean](../NR53/WideLabHiddenPort.lean) の `Hidden.entryFee` と `plain_rate` は下式を与える。

$$
 \begin{aligned}
 E_d&=N M^\delta u^d L(200N)^2,\\
 E_{15}
 &=\operatorname{wideTime}(9/4+\delta,M,N)\,L(200N)^2\\
 &=N M^{5/4+\delta}L(200N)^2.
 \end{aligned}
$$

[WideLabOutlayBasic.lean](../NR53/WideLabOutlayBasic.lean) の `Scale.growth` と `Scale.scalar` は、この $E_{15}$ が積の料金と $NM L(200N)^2$ の双方を覆うことを示す。同ファイルの `outlay` は途中の比較で使う $10^{17}E_{15}$ である。

同時に解く入れ子の奇主部を [`Nested.Grove`](../NR53/GroveAscend.lean#L14) で表す。[GroveMass.lean](../NR53/GroveMass.lean#L12) が `mass` と `breadth` を、[GroveTotals.lean](../NR53/GroveTotals.lean#L14) が `bill` を定める。区間数を $c$、実際に使う軸数を $a$、表の幅を $w$ として

$$
 \texttt{mass}=a+2c+1,\qquad
 \texttt{breadth}=w+2c+1,\qquad
 \texttt{bill}(s)=
 \operatorname{tariff}(s,\texttt{mass},\texttt{breadth})\,(L(w)+1)
$$

と課金する。$a\le48M,\ c\le256M,\ w\le600N,\ 1\le M\le N$ より、`mass` と `breadth` はそれぞれ $2000M,2000N$ 以内、対数係数は $5L(200N)$ 以内である。[WideLabOutlayProduct.lean](../NR53/WideLabOutlayProduct.lean) の `Scale.product`、`Scale.batch` がこの料金を `outlay` に収める。[GroveRun.lean](../NR53/GroveRun.lean) の `Grove.paid` と [GroveAnswers.lean](../NR53/GroveAnswers.lean) の `Grove.Sound.response` が、実行費用と核からの応答を裏付ける。

### 物理入力から復元後の状態まで

| ファイルと主な定理 | 計算するもの |
|---|---|
| [WideLabParcelInitial.lean](../NR53/WideLabParcelInitial.lean) の `lower`、`page`、`prior`、[WideLabScrollOpening.lean](../NR53/WideLabScrollOpening.lean) の `Scroll.opening` | 薄い入口表から仮想葉の下部、旧記録の見出し、旧価格を読む。初めから全記録の係数行を要求しない。 |
| [WideLabParcelRoute.lean](../NR53/WideLabParcelRoute.lean) の `orders`、`plan`、[WideLabParcelStrip.lean](../NR53/WideLabParcelStrip.lean) の `upper_strip`、`lower_strip`、[WideLabParcelScript.lean](../NR53/WideLabParcelScript.lean) の `script` | 後順の対応表と区間境界を求め、試験する節、価格、長さを確定する。 |
| [WideLabParcelProbes.lean](../NR53/WideLabParcelProbes.lean) の `probes`、[WideLabParcelReplay.lean](../NR53/WideLabParcelReplay.lean) の `replay` | 上下の圧縮履歴から必要な旧係数を集める。上部の試験列には [WideLabPullExpense.lean](../NR53/WideLabPullExpense.lean) の `Pull.paid_program` で D.4 の変換をまとめて引き戻す。 |
| [WideLabParcelVector.lean](../NR53/WideLabParcelVector.lean) の `vectors`、[WideLabInvocationPaid.lean](../NR53/WideLabInvocationPaid.lean) の `Duo.paid` | 接触表と入口の局所表の二組を [WideLabInvocationSolve.lean](../NR53/WideLabInvocationSolve.lean) の `Assay.paid` で解き、`Notice.choices` に従って応答を合わせる。[WideLabOutlayDuo.lean](../NR53/WideLabOutlayDuo.lean) の `Size.dual` が両方の料金を抑える。 |
| [WideLabParcelPaid.lean](../NR53/WideLabParcelPaid.lean) の `Masks.RestoreRun.paid` | 修正済み解を $l$ とし、`((b.physical,d,m),l)` から `(l,b.present d m l)` までを `Paid` で結ぶ。ここで `d,m` は試行の行数と対の個数。`outlay` の定数を吸収し、上界を $E_{15}$ とする。 |
| [WideLabReleasePayTag.lean](../NR53/WideLabReleasePayTag.lean) の `Restore.Input.pay`、[LapwingLedgerBound.lean](../NR53/LapwingLedgerBound.lean) の `Pricing.invoice` | `b.present` を受け、支点の選択、区間表、番地変換、圧縮された辞書の再構築を行う。[LapwingLedgerRates.lean](../NR53/LapwingLedgerRates.lean) の `Pricing.ceiling` は $10^{12}E_{15}$。 |
| [LapwingCollectProgram.lean](../NR53/LapwingCollectProgram.lean) の `completed_program`、[TieLabFinalRelease.lean](../NR53/TieLabFinalRelease.lean) の `released_program` | 再構築後の組 `B.result` と修正済み解から、以後の手続きが読む `Feed.thin` の状態を作る。 |

`RestoreRun.paid` の入力にある表と解の準備には、前節の `Shipment.supply` と [LapwingCartInput.lean](../NR53/LapwingCartInput.lean) の `request_pc` が必要である。[LapwingCartSolved.lean](../NR53/LapwingCartSolved.lean) の `printed_pc` が `Job.boxed` の寸法保証を適用し、`solve_period` が [LapwingCartRestore.lean](../NR53/LapwingCartRestore.lean) の `settle` で終端報告までの実行と接続する。

## 5. 一回分を W.8、W.9、W.10 へ戻す

**期間の料金。** [LapwingThawPrice.lean](../NR53/LapwingThawPrice.lean) の `openPrice`、[LapwingFreightPrice.lean](../NR53/LapwingFreightPrice.lean) の `Shipment.fare`、[LapwingPriceRates.lean](../NR53/LapwingPriceRates.lean) の `MiddleRun.opening` により、期間境界の予算は

$$
 P_0=1\,000\,000\,002\, E_{15}\bigl(1+17L(N)\bigr).
$$

[LapwingPriceReserve.lean](../NR53/LapwingPriceReserve.lean) の `restoration_price` は $E_{15}\le P_0$ を示す。[LapwingPriceRates.lean](../NR53/LapwingPriceRates.lean) の `fee_bound` は $P_0$ を `Meter.price δ u (200*N) 15 (E+1)` の定数倍に、`repair_bound` は再価格一回の料金 $R_0$ を同じ式の指数 $16$ の定数倍に抑える。ここで `E` は再価格側の固定対数指数であり、上の $E_d$ とは別の変数である。[TierScale.lean](../NR53/TierScale.lean)、[TierUnits.lean](../NR53/TierUnits.lean)、[TieLabMeterScale.lean](../NR53/TieLabMeterScale.lean) を展開すると

$$
 \operatorname{price}(\delta,u,B,j,e)
 =u^j M^\delta B\,L(B)^{2+e}.
$$

**回数の証明。** [TieLabMeterCounts.lean](../NR53/TieLabMeterCounts.lean) の `Windows.count` は W.4 の (W6) に対応する面積と印の総量
$\texttt{b.area}+\texttt{coins b}\le15000r_\ast L(r_\ast)$
と、別に数える退出回数 $j\le97L(r_\ast)$ を使う。[TieLabMeterBoundaries.lean](../NR53/TieLabMeterBoundaries.lean) の `Windows.clock` は時間切れの一期間に $u^5u^2=u^7$、`Windows.observed` は観測に $u^8\ge u^7$ の根拠を与える。`Windows.exit` と `Windows.add` を合わせると、期間数を $\ell$ として
$\ell u^7\le2\,\texttt{b.area}+\texttt{coins b}+ju^7$
であり、$r_\ast\le u^{12}$ から $\ell\le30097u^5 L(r_\ast)$ を得る。[TieLabMeterCounts.lean](../NR53/TieLabMeterCounts.lean#L38) の `repair_count` は一観測で $u^8$ 以上の印を変えることから再価格回数を $15000u^4 L(r_\ast)$ 以下とする。

[TieLabMeterFinal.lean](../NR53/TieLabMeterFinal.lean) の `Meter.limit` の境界項は
$$
 (30097u^5L(r_\ast))P_0+(15000u^4L(r_\ast))R_0.
$$
[TieLabMeterFold.lean](../NR53/TieLabMeterFold.lean) の `fold_price`、[TieLabMeterPrice.lean](../NR53/TieLabMeterPrice.lean) の `limit_total` は $5+15=20$ と $4+16=20$ を別々に適用する。[TieLabMeterBand.lean](../NR53/TieLabMeterBand.lean) の `Tally.band` は W.9 の区間内処理も含めて `Meter.total` で上から抑える。したがって復帰を区間ごとに繰り返す費用や、再価格を全期間の回数で掛ける費用は発生しない。

**原入力への換算。** [TieLabDigitPrice.lean](../NR53/TieLabDigitPrice.lean) の `trial_bounds` は、固定した実装にのみ依存する定数 $c$ に対して $M\le cr$ と拡大後の幅 `far z (span t)` が $cn$ 以下であることを同時に示す。`phase_inflate`（[TieLabDigitInflate.lean](../NR53/TieLabDigitInflate.lean)）、`bound_phase`（[TieLabDigitFactor.lean](../NR53/TieLabDigitFactor.lean)）、`fee_bound`（[TieLabDigitTotal.lean](../NR53/TieLabDigitTotal.lean)）、`cost_trial`（[TieLabDigitsPaid.lean](../NR53/TieLabDigitsPaid.lean)）の順に、一桁の予算 `Phase.allowance` へ移る。[Allowance.lean](../NR53/Allowance.lean) の `Phase.bound_count` は桁数を $5L(n+r)L(W)$ 以下とする。出力配列の書込みと遅延読出しは [TieLabOutputEstimate.lean](../NR53/TieLabOutputEstimate.lean) の `publication_within` で吸収する。

[LapwingCartSolved.lean](../NR53/LapwingCartSolved.lean) の `Quiet.solved F` を [TieLabOutputExplicit.lean](../NR53/TieLabOutputExplicit.lean) の `Outer.solve_explicit` に渡し、[TieLabPairExplicit.lean](../NR53/TieLabPairExplicit.lean) の `Paired.explicit` と [TieLabPairPaper.lean](../NR53/TieLabPairPaper.lean) の `Paired.Statement.paper` を通すと、原列番号の対についての結論になる。正の寸法では固定した $C,d$ に対し

$$
 T\le C\,n\,r^{5/3+\varepsilon}\,L(n+r)^d\,L(W).
$$

いずれかの寸法が零なら空集合を定数時間で返す。これは第4版の $\widetilde O$ が省いている対数因子を明示した形であり、$W=0$ も含む。

## 6. 原稿と形式化の範囲

- 原稿は $m$ の各分数冪を個別に丸める。実装は一つの整数 $u$ を選び、その整数冪で全閾値をそろえる。定数倍の拡大は `trial_bounds` と `phase_inflate` で支払う。
- 原稿 D.7 の母行列による一括消去は、実装では上下の二組の入れ子の問題と、切断枝の専用試験に分ける。旧表と現在表のどちらを使うかは支点ごとに決まり、選択済みの実支持は変えない。
- 原稿の Word RAM に固有な語長と記憶領域の評価は扱わない。証明するのは体演算・比較・添字操作・単一要素の読み書きから構成した実行の時間である。原稿 D にある追加領域 $O(Nm)$ の主張は、この時間定理の対象外である。
