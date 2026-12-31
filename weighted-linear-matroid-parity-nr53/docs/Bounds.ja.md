# 一桁の費用で指数 $5/3$ が現れる箇所

原稿第 4 版の「この指数を与える寸法」にある四つの積は、いずれも $Nm^{5/3}$ です。ここで $m$ は桁内の行数の尺度、$N$ は幅の上界です。Lean では $m$ を $u^{12}$ で上から押さえ、分数の指数を整数で扱います。たとえば、$m^{7/6}$ と $m^{1/2}$ の積は $u^{14}u^6=u^{20}$ で抑えられます。

[主定理](../NR53/Main.lean) から読む場合、[`solve_explicit`](../NR53/TieLabOutputExplicit.lean#L17) が $\delta=\min(\varepsilon,1/2)$ を選びます。[`root_ge`](../NR53/TieLabDigitSizes.lean#L33) と [`root_le`](../NR53/TieLabDigitSizes.lean#L27) は、桁処理に入る時点の行数 $r_0$ に対して $28r_0+5\le u^{12}\le 4\cdot40960\,r_0$ を保証します。このため $u^{20}$ は定数倍の $r_0^{5/3}$ 以下です。

共通因子 [`Interval.rate`](../NR53/TierUnits.lean#L20) は $N(u^{12})^\delta L(N)^2$ で、$L$ は [`logFactor`](../NR53/Problem.lean#L108) です。表の右端はこの因子と追加の定数・対数因子を省いた指数計算です。

| 原稿の処理 | 原稿の一回の費用 × 回数・総量 | $u$ の指数 |
|---|---|---|
| 上位帯の通常問題と再価格 | $Nm^{4/3}\times m^{1/3}$ | $16+4=20$ |
| 中位帯の通常の復元と反転 | $Nm^{7/6}\times m^{1/2}$ | $14+6=20$ |
| 仮想葉の全復帰 | $Nm^{5/4}\times m^{5/12}$ | $15+5=20$ |
| 下位帯の単回探索と更新 | $Nm^{5/4}\times m^{5/12}$ | $15+5=20$ |

通常問題の純増を $g$ とすると、[`Interval.high_eq`](../NR53/TierUnits.lean#L28)、[`Interval.mid_eq`](../NR53/TierUnits.lean#L33)、[`Interval.low_eq`](../NR53/TierUnits.lean#L39) の係数は順に $u^{16}$、$u^{14}+g u^{12}$、$(g+1)u^{15}$ です。[`Interval.whole_eq`](../NR53/TierUnits.lean#L45) が $u^{20}=(u^{12})^{5/3}$ を一桁の尺度に戻します。以下では、表の積を Lean でどのように合算するかを示します。

## 上位帯と下位帯

**上位帯**では、残存単点数 $t>u^8$ と正の共通幅から、この段で計上する `area` は $t$ と共通幅の積以上、従って $u^8$ 以上です。[`high_payment`](../NR53/TieLabSavePay.lean#L69) と [`Trip.high_save`](../NR53/TieLabSavePay.lean#L148) は、$u^{16}$ を $\mathrm{area}\,u^8$ で抑え、消去単点数と印の変更数にも $u^8$ を掛けて計上します。原稿の式 (W9) に対応する箇所では、Lean は小さな再試行を次の方法で処理します。[`Meter.maximumDrop`](../NR53/TieLabMeterStage.lean#L23) は、印との不一致が $u^8$ 未満の同点候補全体にわたる消去数の最大値です。観測を挟まず、実際の一手の消去数が正で $u^8$ 未満、かつ印との不一致も $u^8$ 未満なら、この最大値の二進桁数が少なくとも一つ減ることを [`Guard.retry`](../NR53/TieLabGuardLabels.lean#L87) で示します。[`Guard.Model.amortized_bound`](../NR53/TieLabGuardCertificate.lean#L144) が再価格を含む反復を合算します。

**下位帯**では $t<u^5$ です。[`low_payment`](../NR53/TieLabSavePay.lean#L78) と [`Trip.low_save`](../NR53/TieLabSavePay.lean#L131) は消去数のほか、[`Snapshot.todo`](../NR53/Ready.lean#L23)（頂点数と残存単点数の和）の減少にも $u^{15}$ を掛けます。消去が零の段もこの減少で評価できます。

両帯の合算は [`reserve_cap`](../NR53/TieLabSaveTotal.lean#L20)、[`gain_cap`](../NR53/TieLabSaveTotal.lean#L39)、[`save_cap`](../NR53/TieLabSaveTotal.lean#L57) にあります。上位の総量には [`Snapshot.Prefix.w6`](../NR53/Prefix.lean#L154) の移動量と印の変更数の評価を用い、$12+8=20$ とします。下位では $t$ と `todo` に対応するポテンシャルにそれぞれ $u^5$ と $3u^5$ の上限を設け、$5+15=20$ とします。途中で終わるブロックの費用には [`reserve`](../NR53/TieLabSavePay.lean#L22) の最後の項 $577152\min(\mathrm{todo},3u^4)u^{16}$ を使います。[`period_payment`](../NR53/TieLabSavePay.lean#L46) がこの項と移動量の項を組み合わせます。ここでも $4+16=20$ です。

## 中位帯と仮想葉

**復元と反転**では、原稿 W.9 の例外に対して、[`Served.choose_rate`](../NR53/TieLabStockLarge.lean#L107) が消去数と出口の観測に応じて、費用評価に使う指数を選びます。観測がなく消去数が $u^8$ 未満なら $14$、それ以外は $15$ です。観測がなくても消去数が大きい場合、[`large_gain_cost`](../NR53/TieLabStockLarge.lean#L17) により純増の項で評価できます。両方の評価が同一のプログラムに使えることは [`Engine.rated_run`](../NR53/TieLabStockWindow.lean#L16) で確認できます。

中位帯の一回の呼出しで、各期間の進捗として数える完了段数の合計を $s$、期間数を $\ell$、再価格回数を $w$、消去単点の総数を $d$ とします。[`Meter.units_debit`](../NR53/TieLabMeterStage.lean#L116) で再試行を償却し、[`Meter.single`](../NR53/TieLabMeterStage.lean#L166) で一回の探索費用を評価します。一段に複数回の探索を含むことがあります。

[`Meter.period`](../NR53/TieLabMeterStage.lean#L284) は各期間の内部段数に 2 を加えます。[`Reports.tally`](../NR53/TieLabChosenStop.lean#L66) では、内部段数がその期間の進捗に数えた段数より最大 1 大きい場合も許します。このため [`Meter.invoice`](../NR53/TieLabMeterSilent.lean#L27) の合計は $s+3\ell$ 段分です。[`Meter.feeAt`](../NR53/TieLabMeterStage.lean#L132) に含まれる、$\mathrm{rate}\cdot L(N)$ を掛ける前の係数は次の形です。$f$ は [`Interval.factor_le`](../NR53/RivalPeriod.lean#L13) により $3L(m)$ 以下です。

$$
3u^{14} f\,(s+3\ell)+3d u^{12}+w u^{15}.
$$

[`Meter.Progress.frequency`](../NR53/TieLabMeterSilent.lean#L97) はこの $s$ の上界を与えます。[`Meter.Totals.allocation_le`](../NR53/TieLabMeterSearch.lean#L29) は対数因子と定数を省くと $s,\ell,w$ に順に $u^6,u^5,u^4$ を使い、$d\le u^8$ とします。[`Meter.search_bound`](../NR53/TieLabMeterSearch.lean#L58) が $14+6$、$12+8$、$15+4$ をすべて $20$ 以下に抑えます。

**仮想葉の全復帰**は期間ごとに全葉をまとめて数えます。内部費用に期間の入口・復帰と観測時の再価格を別々に加えます。単価は [`MiddleRun.fee_bound`](../NR53/LapwingPriceRates.lean#L38) と [`MiddleRun.repair_bound`](../NR53/LapwingPriceRates.lean#L57)、回数は [`Meter.Windows.count`](../NR53/TieLabMeterCounts.lean#L25) と [`Meter.repair_count`](../NR53/TieLabMeterCounts.lean#L38) です。期間数に $u^7$、再価格回数に $u^8$ を掛けて (W6) を適用し、期間の出口による対数回の項を含めても回数の指数は $12-7=5$ と $12-8=4$ です。[`Meter.limit_total`](../NR53/TieLabMeterPrice.lean#L26) が $5+15=20$ と $4+16=20$ を適用し、[`Meter.Tally.band`](../NR53/TieLabMeterBand.lean#L26) が内部費用と合算します。

[`window_cost`](../NR53/TieLabSavePay.lean#L255) がこの評価を中位帯の実行に適用します。[`total_time`](../NR53/TieLabSaveTotal.lean#L122) と [`Node.cost`](../NR53/TieLabWalkCharge.lean#L23) で、規則 3 に伴う再開や終了後の判定も一桁の反復費用に含めます。

## 元の寸法と対数因子に戻す

[`target_phase`](../NR53/TieLabDigitPrice.lean#L25) と [`trial_bounds`](../NR53/TieLabDigitPrice.lean#L30) は拡大後の行数の尺度 $u^{12}$ と幅をそれぞれ元の $r,n$ の定数倍で抑えます。[`bound_phase`](../NR53/TieLabDigitFactor.lean#L23) が探索の費用を抑え、[`Outer.fee_bound`](../NR53/TieLabDigitTotal.lean#L19) が圧縮などの費用も合算します。こうして得る一桁の上界は、入力に依存しない $C_0,d_0$ を使って

$$
 C_0\,n\,r^{5/3+\delta} L(n+r)^{d_0}
$$

と書けます。正の寸法では $r\ge 1$、$\delta\le\varepsilon$ ですから、$\delta$ を $\varepsilon$ に置き換えても上界です。

- [`Phase.bound_count`](../NR53/Allowance.lean#L30) は桁数を $5L(n+r)L(W)$ 以下に抑えます。[`Phase.fits`](../NR53/Allowance.lean#L62) により寸法の対数の指数は 1 増え、重みに関する因子は $L(W)$ が一つです。
- [`publication_within`](../NR53/TieLabOutputEstimate.lean#L13) は読取りの追加料金も含め、寸法の対数の指数を合計 $d_0+2$ とします。
- [`Paired.within_insert`](../NR53/TieLabPairRun.lean#L77) は先頭の列の並べ替えを含めて定数を広げます。この操作で対数の指数は変わりません。

一桁の費用に重みの桁数が掛かる箇所と、最終的な最適性の証明は[桁処理の対応表](Digits.ja.md)からたどれます。元の入力の並べ替えと解の書き出しを加算した時間は[入出力と時間の仕様](Specification.ja.md)にあります。
