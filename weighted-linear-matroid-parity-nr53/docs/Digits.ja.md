# 二コピー・桁処理・印の補正を追うための対応表

原稿第4版の W.0〜W.10 と、対の順に並べた入力に対する `Outer.solve_explicit` までの対応です。最終解の正しさを確認する場合は **13 → 12 → 11 → 10**、計算時間を確認する場合は **15 → 14 → 10 → 9** の順にたどれます。

ファイル名は `NR53/` 以下、宣言名は共通の先頭 `NR53.` を省いて示します。`Outer` は `NR53.Branched.Rescan.Outer` の略です。入力の行数を $r$、列数を $n=2p$、$L(a)=\lfloor\log_2(a+2)\rfloor$ とします。以下の桁処理は $r,p>0$ が対象です。零寸法の分岐は項目 15 にあります。

## 帰着と重みの準備

### 1　W.1、P.2　列の独立性を保つ行数の制限

[Compress.lean](../NR53/Compress.lean) の `compress_rel` と `compress_free` は、$H=\min(r,n)$ 行ですべての列の線形関係と各対集合の独立性が保たれることを示します。[Setup.lean](../NR53/Setup.lean) の `height`、`capped` がこの処理を使います。原稿は従属対を取り除き、残った行列の階数 $R$ まで圧縮します。Lean では従属対もそのまま残し、$r>n$ のときだけ行を減らします。$H$ は階数と一致する必要がありません。

### 2　W.1　二コピーと結合対

[Completion.lean](../NR53/Completion.lean) の `Free.lift` は同じ独立対集合を両コピーで選び、結合対で補完できることを示します。[Twins.lean](../NR53/Twins.lean) の `twin_full` が配列上の完全基底との対応、[Setup.lean](../NR53/Setup.lean) の `setup_complete` が結合対だけの初期基底を与えます。原入力に完全な対基底があることは仮定しません。行数の制限と二コピーの構築にかかる時間は [SetupCode.lean](../NR53/SetupCode.lean) の `paid_setup` で評価します。

### 3　W.1　最大化を最小化に変える費用

[Magnitude.lean](../NR53/Magnitude.lean) の `high_le` と `paid_high` により、入力の重みから $U=\max_i |\omega_i|$ を走査で求めます。上界 $W$ は $U\le W$ の評価に使い、プログラムの入力には含めません。[Reduction.lean](../NR53/Reduction.lean) の `cost_formula`、`lifted_minimum`、`Cheapest.decode` により、費用 $U-\omega_i$ と結合対費用 $U$ での最小値は $HU-2M$ です。$M$ は元問題の最適値で、最小基底の左右どちらのコピーも最適解を与えます。

### 4　W.1　整数の拡大と上位桁

[Setup.lean](../NR53/Setup.lean) の `charges_eq` は、費用を $H+1$ 倍した値と二コピーの配列の一致を示します。[Digits.lean](../NR53/Digits.lean) の `digits` と `digits_cover` では桁数を $L(H)+L(U)+3$ として上位に零を補います。原稿では全費用が零なら一桁としますが、Lean ではこのときも同じ式を使います。[DigitTable.lean](../NR53/DigitTable.lean) の `paid_truncated` は各費用を順に 2 で割って表に保存する費用を扱います。[DigitInput.lean](../NR53/DigitInput.lean) の `Phase.frame_zero`、`Phase.frame_price`、`Phase.frame_last` が零から全桁までの値を与え、`Phase.paid_bundle` が準備費用を扱います。

### 5　W.1 の式 (W1)　印を含む桁間の差

[Reduction.lean](../NR53/Reduction.lean) の `workCost` は読み込み済みの整数 $c_i$ と印 $z_i\in\{0,1\}$ から $4c_i-4z_i$ を作ります。[Digits.lean](../NR53/Digits.lean) の `digit_gap` が次のビット $\epsilon_i$ を使って、新しい名目費用と直前の作業費用の二倍との差を $4\epsilon_i+8z_i^{\rm old}$ とし、[Transition.lean](../NR53/Transition.lean) の `Phase.next_gap` がこの差を $0$ 以上 $12$ 以下と評価します。前の桁の名目費用に対する最適性は使いません。

## 一桁の入口から終了まで

### 6　W.0〜W.2、P.1　引き継ぐ証明書と初期化

[Stamp.lean](../NR53/Stamp.lean) の `Stamp` は作業費用の二倍に対する下界の達成と拡張行列の条件を記録します。[Frame.lean](../NR53/Frame.lean) の `Phase.seed_ok`、[Boundary.lean](../NR53/Boundary.lean) の `Phase.recorded_seed` が最初の桁の条件を満たします。同じ [Boundary.lean](../NR53/Boundary.lean) の `Phase.Trial.rows` と `Phase.Trial.initial_size` によれば、私有対を追加した後の行数 $m$ は $12H$ 以下です。[LaunchTrial.lean](../NR53/LaunchTrial.lean) の `Phase.Trial.starts` が新しい桁の入口条件を与えます。[TieLabDigitBoard.lean](../NR53/TieLabDigitBoard.lean) の `Outer.unmarked` と [TieLabDigitOpening.lean](../NR53/TieLabDigitOpening.lean) の `Outer.initial_origin` では各桁で印を空に戻し、初回の交換を含む履歴を用意します。

### 7　W.2　単点の下界と印の変更

[Prices.lean](../NR53/Prices.lean) の `Feasible.lower` が式 (W2) に対応します。`local_to_global` で単点消費が零本か二本の場合に検査を帰着し、`Feasible.exchange` で等号交換後も下界を保ちます。[Observe.lean](../NR53/Observe.lean) の `align` と `observe_align` は観測した番号の印を現基底の所属に合わせる操作とその正当性を扱います。`Observe.slack_difference`、`Feasible.observe`、`Observe.no_new_tie` が、余裕が減らず新しい同点も生じないことを保証します。`Observe.potential` は新たに付けた印一つにつき式 (W3) の $P^*$ が 4 減ることを示します。

### 8　W.3〜W.4　有限接頭部に対する印と移動の総量

[Prefix.lean](../NR53/Prefix.lean) の `Snapshot.Prefix.w6` は、桁の入口条件を満たす任意の有限接頭部で「共通幅と残数の積の総和＋印の付与数＋印の消去数」が $15000mL(m)$ 以下、規則 3 に対応する `special` が $96L(m)$ 以下であることを示します。[TieLabSaveOrigin.lean](../NR53/TieLabSaveOrigin.lean) の `Outer.Opened.bound` は桁の開始からの履歴を連結し、途中の呼出しにもこの上界を適用します。これらは操作の個数や移動量の評価です。

### 9　W.5〜W.9　実行する分岐と計算費用

[TieLabLaneTick.lean](../NR53/TieLabLaneTick.lean) の `Outer.Trip.tick` は規則 3 を先に判定し、残りを残数 $t$ で分けます。[TieLabLaneControl.lean](../NR53/TieLabLaneControl.lean) の `Outer.Trip.call` が中位帯 $u^5\le t\le u^8$ を切り出します。[TieLabDigitSizes.lean](../NR53/TieLabDigitSizes.lean) の `Outer.root` と `Outer.root_ge` が $u^{12}\ge 28m+5$ を満たす整数 $u$ を用意します。[TieLabLaneAlgorithm.lean](../NR53/TieLabLaneAlgorithm.lean) の `Outer.pay_tick` は分岐の判定を含めて実行を評価し、[TieLabSaveTick.lean](../NR53/TieLabSaveTick.lean) の `Outer.Trip.receipt` は同じ分岐の数値履歴と費用の関係を示します。

### 10　W.4、W.10　桁内の停止と一桁の解

[TieLabWalkPrefix.lean](../NR53/TieLabWalkPrefix.lean) の `Outer.Node.prefix_record` は有限反復の履歴、進捗、費用を結びます。[TieLabWalkEnd.lean](../NR53/TieLabWalkEnd.lean) の `Outer.Node.completed` は反復上限までに単点が尽きることを示します。終了後に残った反復の判定も [TieLabWalkCharge.lean](../NR53/TieLabWalkCharge.lean) の `Outer.Node.cost` の上界に含みます。[TieLabDigitAnswer.lean](../NR53/TieLabDigitAnswer.lean) の `Outer.at_finish` と [Prices.lean](../NR53/Prices.lean) の `Feasible.final_minimum` で、私有対を含む作業費用での最適性を得ます。

## 桁の出口から全入力のプログラムへ

### 11　W.1、W.7、W.10　私有対の扱い

原稿では私有対を観測対象から外します。Lean では入口の私有対の費用は零ですが、[TieLabLaneReprice.lean](../NR53/TieLabLaneReprice.lean) の `Outer.Trip.priced` は私有対も含めて印を費用に反映します。[TieLabFrontWeight.lean](../NR53/TieLabFrontWeight.lean) の `Outer.forced` で全私有対の所属を示し、[TieLabFrontOptimal.lean](../NR53/TieLabFrontOptimal.lean) の `Outer.private_cost` と `Outer.front_best` で比較する両基底に共通な費用を消します。[TieLabDigitMarked.lean](../NR53/TieLabDigitMarked.lean) の `Outer.mask_best` が、私有対を取り除いた基底について印付き費用での最適性を与えます。

### 12　W.10、P.1　次桁のための表の復元

[TieLabFrontSheet.lean](../NR53/TieLabFrontSheet.lean) の `Branched.Tight.front_sheet` と [TieLabDigitExact.lean](../NR53/TieLabDigitExact.lean) の `Outer.exact_sheet` は、私有対を除いた表が下界を達成することを示します。[Package.lean](../NR53/Package.lean) の `Bundle.pack_spec` を使い、[TieLabDigitRecord.lean](../NR53/TieLabDigitRecord.lean) の `Outer.recorded` が `Phase.Invariant` と `Phase.Recorded` を回復します。表の生成と圧縮も [TieLabDigitProjection.lean](../NR53/TieLabDigitProjection.lean) の `Outer.paid_next` で計上します。

### 13　W.10　全桁の帰納と整数の差による最終補正

[TieLabDigitsStep.lean](../NR53/TieLabDigitsStep.lean) の `Outer.one_digit` が一桁分の遷移を与え、[TieLabDigitsState.lean](../NR53/TieLabDigitsState.lean) の `Outer.holds` が処理済み桁数によらず項目 12 の二条件を保ちます。最終桁で [Frame.lean](../NR53/Frame.lean) の `Phase.Invariant.solved` が作業費用での最適性を取り出します。[Reduction.lean](../NR53/Reduction.lean) の `round_exact`、`Cheapest.unmark`、`last_digit` では、選んだ $H$ 対の印の効果が最大 $4H$、異なる名目費用の差が少なくとも $4(H+1)$ であることを使います。[Setup.lean](../NR53/Setup.lean) の `setup_correct` を通じ、[TieLabDigitsResult.lean](../NR53/TieLabDigitsResult.lean) の `Outer.correct` が左コピーから元の最適解を得ます。

### 14　W.10　桁数と合計時間

[TieLabDigitPrice.lean](../NR53/TieLabDigitPrice.lean) の `Outer.target_phase` と `Outer.trial_bounds` で、時間の評価に使った尺度 $u^{12}$ と幅を元の $r,n$ の定数倍で抑えます。[TieLabDigitTotal.lean](../NR53/TieLabDigitTotal.lean) の `Outer.fee_bound` が、入力に依存しない自然数 $d$ を使って一桁の費用を $n r^{5/3+\delta}L(n+r)^d$ の定数倍で評価します。[TieLabDigitsOne.lean](../NR53/TieLabDigitsOne.lean) の `Outer.paid_digit` と [TieLabDigitsLoop.lean](../NR53/TieLabDigitsLoop.lean) の `Outer.paid_active` が、同じ状態列の各桁の実行とその総和を扱います。[Allowance.lean](../NR53/Allowance.lean) の `Phase.bound_count` により桁数は $5L(n+r)L(W)$ 以下です。上界には $L(W)$ が一因子だけ現れます。ここでは単位コスト算術・比較モデルを使い、原稿にある Word RAM での語長評価は対象外です。

### 15　W.0、W.10　出力まで含むプログラムへの接続

[TieLabOutputTime.lean](../NR53/TieLabOutputTime.lean) の `Flow.materialize_run` が正の寸法で全対の出力ループを計上し、[TieLabOutputMask.lean](../NR53/TieLabOutputMask.lean) の `Flow.empty_mask` は零寸法で既定値がすべて偽の配列を返すことを示します。[TieLabOutputEdition.lean](../NR53/TieLabOutputEdition.lean) の `Outer.solver_printed` を使い、[TieLabOutputExplicit.lean](../NR53/TieLabOutputExplicit.lean) の `Outer.solve_explicit` が $\delta=\min(\varepsilon,1/2)$ を選んで `Flow.ExplicitGoal F ε` を導きます。

この最後の補題には、$0<\delta\le 1/2$ ごとに `Outer.Solver F δ` の存在を与える引数 `middle` があります。[TieLabOuterCall.lean](../NR53/TieLabOuterCall.lean) の `Outer.Solver` は中位帯の正しさ、費用、入力に共通の実行プログラムをまとめた仕様です。この引数は中位帯の証明を組み合わせるために使います。行列に新たな制約は生じません。[LapwingCartSolved.lean](../NR53/LapwingCartSolved.lean) の `MiddleRun.Quiet.solved` がこの引数を与えます。復元の費用は [D.7 の対応表](Restoration.ja.md) で、元の列番号の扱いは [入出力の仕様](Specification.ja.md) で確認できます。
