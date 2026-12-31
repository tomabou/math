# From the paper to the Lean statements

[English PDF](../paper/main.pdf) · [日本語 PDF](../paper/main-ja.pdf) · [Build and replay](VERIFICATION.md) · [検証手順](VERIFICATION.ja.md)

Read the first two rows below to see what was proved. Both programs return an optimum or an infeasibility answer. Each specification charges the execution that produces that answer. The dimensions in Lean are `m` rows and `g` pairs, so $n=2g$.

| Result | Final declaration | Definition to expand |
|---|---|---|
| Theorem 1.1 | [`WeightedLinearMatroidParity.timeBound`](../Lean/PortEpochWeightedParityMain.lean) | [`FiveMachine.Goal`, `On` and `Solved`](../Lean/FiveMachine.lean) |
| Theorem 1.2 | [`WordAudit.Clock.Agenda.Send.High.Grid.deterministic_word_ram`](../word-ram/Lean/WordCPUMain.lean) | [`EpsilonUniform`](../word-ram/Lean/WordCPUEpsilon.lean) and [`Uniform`](../word-ram/Lean/WordCPUUniform.lean) |

**Arithmetic model.** For every integer $k>0$ the program and its constant $C$ precede the choice of field, price group and input. The exact inequality is $t^{2k}\le (Cm)^{2k}n^{5k+2}$. Taking roots yields $5/2+1/k$ in $n$. The input promise includes $m>0$ and existence of a basis among the columns. Start with [the input and instruction set](../Lean/ParityCode.lean) and [the correctness predicate](../Lean/ParityEnumerate.lean).

**Word model.** The powered inequality has $5k+1$ in place of $5k+2$ and uses $\max(1,m)$ and $\max(1,n)$. The exported theorem takes a positive real $\varepsilon$ directly. Its field codec and field operations are separate primitives. Fixing a finite field yields the logarithmic-word interpretation of the paper. Inspect [the input promise](../word-ram/Lean/WordSourceAll.lean), [the machine](../word-ram/Lean/WordCPUStage.lean), [determinism](../word-ram/Lean/WordCPUUnique.lean) and [the field encoding](../word-ram/Lean/WordBootFiniteCodec.lean).

## Reading by topic

The links are starting points for the corresponding ideas. The two presentations do not assert a step-by-step simulation of one another.

| Paper | Topic / 対象 | Lean sources |
|---|---|---|
| §3 | Penalty lines and roots / 罰金付きラインと根 | [ParityPad](../Lean/ParityPad.lean), [SinglePortStart](../Lean/SinglePortStart.lean) |
| §3 | Exchange minor, odd cuts, optimality / 交換小行列と奇数カット | [TerminalOddCertificate](../Lean/TerminalOddCertificate.lean), [ParityTerminal](../Lean/ParityTerminal.lean) |
| §§4–5 | Distinguishing senders / 送信点と衝突の識別 | [ForestSidon](../Lean/ForestSidon.lean), [SidonStep](../Lean/SidonStep.lean) |
| §6 | Simultaneous contact and release / 展開と接触の同時発生 | [PortChartRoundRelease](../Lean/PortChartRoundRelease.lean) |
| §7 | Augmentation and representation / 増大と表現の維持 | [ParityAugment](../Lean/ParityAugment.lean), [ParityCopies](../Lean/ParityCopies.lean), [ParityPeelPass](../Lean/ParityPeelPass.lean) |
| §8 | Matrix updates and counts / 行列の更新と費用 | [FiveStore](../Lean/FiveStore.lean), [PortBill](../Lean/PortBill.lean), [PortResidual](../Lean/PortResidual.lean) |
| §8 | Rectangular products / 長方形行列積 | [TensorSeedOAI](../Lean/TensorSeedOAI.lean), [integral witness](../Lean/OAI/LinearAlgebra/MatrixExponent/Integral/UpperBound.lean), [PortEpochBandRecipe](../Lean/PortEpochBandRecipe.lean) |
| §9 | Short words and Gram matrices / 短いワードとグラム行列 | [WordPriceWidth](../word-ram/Lean/WordPriceWidth.lean), [WordGram](../word-ram/Lean/WordGram.lean), [WordRAMScan](../word-ram/Lean/WordRAMScan.lean), [WordRAMInsert](../word-ram/Lean/WordRAMInsert.lean) |

## Scope / 形式証明との関係

Section 10 describes the differences. The paper treats each temporary coordinate column as an individual root. The formal initialization pairs it with a zero column. In Section 7 the paper processes nested units in child-first order. The formal augmentation uses simultaneous copies and a block pivot. The paper gives a tensor-rank argument for a field-independent program and a coordinate-vector analysis of price tests. The Lean programs use the integral witness above and a bounded implementation of radix-32 tie breaking. The reduction for independent pairs without a spanning constraint is a corollary proved in the paper. The [Python examples](../reference/README.md) test the mathematical presentation.

両主定理は、それぞれの機械の一つの実行について正しい出力と命令数の上界を同時に保証する。表は共通する考え方をソースで追うための入口である。算術版では $k$ を固定した後にプログラムと定数を一度選び、その後に体と価格の構造、入力を量化する。ワード版は有限体の符号化と体演算を別に扱い、主定理で正の実数 $\varepsilon$ を直接受け取る。

本文第10節で構成の相違を明記した。初期化では、論文が根として用いる座標列を、形式化は零列と組にする。第7節では子から親へ局所的なピボットを順に行い、形式化では同時複製とブロックピボットを使う。長方形行列積について形式化では整数係数の構成を使う。補助ラベルについては、本文は座標ベクトルで議論し、形式化は32進ラベルの比較を実装する。主定理のカーネル検査は、論文の個々の補題や第10節の系、Python 実装の正しさまで検査するものではない。
