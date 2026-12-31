# 係数行列のランクに上限がある Edmonds 問題と Lean 形式化の対応

[英語論文](../paper/main.pdf)と[日本語論文](../paper/main-ja.pdf)は、[Hexagon 第1版](https://hexagonmath.org/2612.09187v1)の節、定理・補題・命題、数式の番号を引き継いだ。日本語訳は[Hexagon 第2版](https://hexagonmath.org/2612.09187v2)に対応する。英語版のページと行番号は今回の改訂原稿に対応する。以下では主定理の根拠となる宣言を[初版と同じソース](https://github.com/tomabou/math/tree/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank)にリンクし、新しく加えた例は[この版のファイル](../ReadingExamples.lean)にリンクした。`OI` 名前空間を除いて、宣言名の先頭の `BoundedRank.` を省略する。型の一覧は [scripts/CheckNames.lean](../scripts/CheckNames.lean) で確認できる。

**証明をたどる順序**　補題5が有限個の検査多項式を与え、補題6と7が探索を小さな変位の格子に絞る。定理3が一つの中心をすべての目的多項式に使えることを保証し、補題2と命題4がこれを可換ランクの計算に適用する。

## 読みたい箇所を探す

ページ欄は各 PDF での開始ページを示す。英語原稿の行番号を開くと、対応する LaTeX ソースを確認できる。GitHub のプレビューで指定ページに移動しない場合は、PDF のページ番号を使う。第1版にない見出しは第1版の欄を空欄とした。補題の行は主張が現れるページを指す。補題5の証明は第7.6節にある。

| 内容 | 日本語訳のページ | 英語版のページ | 英語原稿の行 | 第1版のページ |
|---|---:|---:|---:|---:|
| 主定理 | [1](../paper/main-ja.pdf#page=1) | [1](../paper/main.pdf#page=1) | [197](../paper/main.tex#L197) | 1 |
| 第2節　探索の中心を移す動機 | [2](../paper/main-ja.pdf#page=2) | [2](../paper/main.pdf#page=2) | [232](../paper/main.tex#L232) | 2 |
| 補題2　ランク増加の判定 | [4](../paper/main-ja.pdf#page=4) | [4](../paper/main.pdf#page=4) | [449](../paper/main.tex#L449) | 4 |
| 定理3　共通中心定理 | [7](../paper/main-ja.pdf#page=7) | [6](../paper/main.pdf#page=6) | [578](../paper/main.tex#L578) | 5 |
| 命題4　アルゴリズムの正しさ | [8](../paper/main-ja.pdf#page=8) | [7](../paper/main.pdf#page=7) | [640](../paper/main.tex#L640) | 6 |
| 記号と量化の順序 | [8](../paper/main-ja.pdf#page=8) | [7](../paper/main.pdf#page=7) | [681](../paper/main.tex#L681) |  |
| 第6〜7節の見取り図 | [9](../paper/main-ja.pdf#page=9) | [9](../paper/main.pdf#page=9) | [725](../paper/main.tex#L725) |  |
| 第6節　安定な変更 | [10](../paper/main-ja.pdf#page=10) | [10](../paper/main.pdf#page=10) | [795](../paper/main.tex#L795) | 6 |
| 補題5　有限個の観測による保証 | [11](../paper/main-ja.pdf#page=11) | [10](../paper/main.pdf#page=10) | [862](../paper/main.tex#L862) | 7 |
| 補題6　台の縮小 | [11](../paper/main-ja.pdf#page=11) | [11](../paper/main.pdf#page=11) | [889](../paper/main.tex#L889) | 7 |
| 補題7　直線上で除外される値 | [12](../paper/main-ja.pdf#page=12) | [12](../paper/main.pdf#page=12) | [961](../paper/main.tex#L961) | 8 |
| 第7節　列空間による判定 | [13](../paper/main-ja.pdf#page=13) | [12](../paper/main.pdf#page=12) | [1012](../paper/main.tex#L1012) | 8 |
| 補題8　ピボットの比較 | [15](../paper/main-ja.pdf#page=15) | [15](../paper/main.pdf#page=15) | [1204](../paper/main.tex#L1204) | 10 |
| 第7.3節　次数を選び直す理由 | [16](../paper/main-ja.pdf#page=16) | [15](../paper/main.pdf#page=15) | [1226](../paper/main.tex#L1226) |  |
| 第7.4節　先頭単項式の比較 | [16](../paper/main-ja.pdf#page=16) | [15](../paper/main.pdf#page=15) | [1246](../paper/main.tex#L1246) |  |
| 補題9　方程式の有限個の候補 | [17](../paper/main-ja.pdf#page=17) | [16](../paper/main.pdf#page=16) | [1324](../paper/main.tex#L1324) | 11 |
| 第7.6節　有限の木と抽出 | [18](../paper/main-ja.pdf#page=18) | [17](../paper/main.pdf#page=17) | [1392](../paper/main.tex#L1392) |  |
| Higman の補題と有限 Ramsey の定理の証明 | [20](../paper/main-ja.pdf#page=20) | [18](../paper/main.pdf#page=18) | [1490](../paper/main.tex#L1490) |  |
| 第8節　基本操作と探索の計算量 | [21](../paper/main-ja.pdf#page=21) | [19](../paper/main.pdf#page=19) | [1546](../paper/main.tex#L1546) | 12 |
| 第9節　高さとスカラーの表現 | [24](../paper/main-ja.pdf#page=24) | [22](../paper/main.pdf#page=22) | [1774](../paper/main.tex#L1774) | 15 |
| 第10節　形式化した定理 | [30](../paper/main-ja.pdf#page=30) | [27](../paper/main.pdf#page=27) | [2154](../paper/main.tex#L2154) | 20 |
| 形式化の対応表と追加例の別証明 | [31](../paper/main-ja.pdf#page=31) | [29](../paper/main.pdf#page=29) | [2216](../paper/main.tex#L2216) |  |
| 第11節　係数のランクと計算時間 | [32](../paper/main-ja.pdf#page=32) | [30](../paper/main.pdf#page=30) | [2294](../paper/main.tex#L2294) | 21 |

## 第1〜3節　問題設定と動機

係数行列のランクには共通の上限 $d$ を課す。定数行列のランクと求める可換ランクにはこの仮定を課さない。[`Examples.coefficient_le_rank`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/Examples.lean#L117-L138) は、逆に可換ランクが各係数行列のランクを上から抑えることを示す。二元体での $\operatorname{diag}(x,x-1)$ の例は [`Examples.all_points_singular`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/Examples.lean#L30-L43) と [`Examples.formal_rank`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/Examples.lean#L44-L55) に対応する。第2節の上二重対角行列と第3節の先行研究の説明は導入である。三変数に絞った計算は追加のモジュールで扱う。

## 第4節　ランク増加と平行移動

論文での変数の個数 $m$ は Lean の `n`、内部次元 $n=md$ は `n * d` に当たる。以下の式は論文の記号を使う。[`drive` と `gate`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDResp.lean#L33-L47) は $X(x)$ と $D_C(x)=I-X(x)C$、[`resp` と `change`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDResp.lean#L96-L104) は応答行列 $R_C(x)$ と $C^z=C+CR_C(z)C$ を表す。

- **補題2、式 (2)**　[`Update.rank_test`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDPivot.lean#L133-L143) は $PGP=P$ と $x$ の正則性の下で、ランク増加と $(I-PG)UR_C(x)V(I-GP)\ne0$ を同値とする。この同値自体は有限体でも成り立つ。補題2で無限体を使うのは、ランクを上げる点を正則な点に取り直す箇所である。論文では直線上で小行列式を追い、Lean の [`rank_line`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDRaise.lean#L49-L79) ではランクが上がった点での像に合わせて線形写像を圧縮し、その行列式を追う。[`Update.improve_iff`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDRaise.lean#L85-L120) は、非零の出力を検出する線形形式を使う。
- **式 (3)〜(5)**　[`Reg.factor`、`Reg.translate`、`change_add`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDShift.lean#L18-L70) のうち、最初の因数分解は $z$ さえ正則なら成り立つ。後の二式は $z+y$ の正則性も使う。ラベルを制限する [`extend_reg` と `extend_resp`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDEmbed.lean#L87-L102) は、制限した応答行列の外側を零で埋め戻せることを示す。

## 第5節　共通中心とアルゴリズム

**定理3の量化順序**　論文は $h_0\ge1$ とし、Lean の `cover_exists` は $h_0=0$ も許す。$d,h_0$ から検査多項式の族 $\mathcal B$ と閾値 $L$ を固定する。無限体上の入力配列 $C$ と十分大きな格子を与え、正則な中心 $z$ を取る。正則性を保ってスコアを上げる小さな変位が存在しなければ、どこかの正則点で非零になる次数 $h_0$ 以下の各目的多項式 $f$ に対し、$z+y$ が正則で $f(R_C(z+y))\ne0$ となる小さな変位 $y$ がある。中心 $z$ は共通で、変位 $y$ は目的ごとに選ぶ。[`Fits`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDFits.lean#L18-L33) は目的を $(1,\operatorname{vec}R)^{\otimes h_0}$ 上の線形形式で表す。低い次数の単項式には定数 $1$ を補う。

[`Saturated.hits`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDSearch.lean#L58-L73) を $C^z$ に適用し、[`hit_translate`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDSearch.lean#L46-L55) で戻せば、この結論を得る。$z$ への到達経路は問わない。[`Hitter` と `Journey.hits`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDSearch.lean#L75-L90) は探索の終点でこの主張を使う形にまとめている。

**式 (6) の上界**　[`count`、`height`、`limit`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDWatch.lean#L17-L39) は順に $Q=|\mathcal B|(m+1)^\alpha$、$h_*=\max(\{h_0\}\cup\{\deg b:b\in\mathcal B\})$、$(Q+1)D$ に一致する。$\alpha$ は最大の組長で、空の族では零とする。[`cost`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDBounds.lean#L16-L18) から $D=n+h_*(n+1)$ を得る。定理の証明には $|\Gamma|>(Q+1)D$ で十分であり、可換ランク用の [`Algorithm.gridSize`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/AlgorithmGrid.lean#L19-L31) は $h_0=1$ として $g=(Q+1)D+1$ を選ぶ。

[`Small`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDSearch.lean#L18-L25) では、格子から値を取る座標の集合 $T$ は $|T|<L$ を満たし、外の座標は零である。$0\notin\Gamma$ でも $T=\varnothing$ で零変位を扱える。[`WS.findSmall`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/WSGrid.lean#L87-L140) は $L-1$ 段の走査で、同じ座標への上書きも許す。実行規則 [`Outcome.seek`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/ModelMachine.lean#L85-L98) は最初の成功を返し、残りの試行の費用も数える。

**命題4**　[`WS.saturate`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/WSJourney.lean#L21-L44) は元の $C$ と累積変位からスコアを比較し、$Q$ 回の走査で [終点に着く](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/WSJourney.lean#L60-L86)。判定はスコアの大小だけで、以前の非零の観測値が全部残るかは検査しない。一方、[`Algorithm.trial`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/Algorithm.lean#L85-L107) は実際のランクを比較し、正則性を要求しない。[`Algorithm.phase_spec` と `Algorithm.answer_correct`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/Algorithm.lean#L136-L170) は、改善がなければすでに最適であり、列数 $c$ 回の反復で十分だと示す。

## 第6節　台を縮める論証

[`Stable`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDProfile.lean#L31-L45) はすべての非零の観測値を非零に保ち、次数 $h$ 以下に限って零の観測値も零に保つ。後者は「変更後に非零なら変更前にも非零」という対偶で書かれる。次数は検査多項式を整数係数で見たときの全次数である。

**補題5の定義の違い**　論文の「適格」は、安定な変更後にも局所条件 $\mathcal L_h$ が成り立つことを指す。Lean の `Adequate` は、安定な変更後にも `Done` が成り立つことを要求する。式 (9) の係数行列を使う場合、 `Done` は第7節の式 (10) に対応する。したがって、[`cover_exists`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDReduction.lean#L120-L132) から論文の補題5を得るには、式 (10) から局所条件を導く一段がある。`Covers` では $L$ の正値性を別に仮定しない。$L=0$ なら空集合にも空でない組を要求するので不可能である。

**補題6、式 (7) と (8)**　[`Watch.value`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDWatch.lean#L40-L53) は初期値が零の観測値を新しい目的にできる仕組みを与える。[`Eligible` と `descent`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDDescent.lean#L32-L80) は、同じ配列で $S$ 内に適格な組が存在するすべての次数 $h\ge h_0$ について、目的の次数の上界 $e$ に $e\le h$ を課す。それぞれの適格性の定義で $\beta(S)$ を取れば、これは $e\le\beta(S)$ と同じである。使える次数がない場合も含む。論文は当初の目的に $h_0$、追加の目的に $\deg b$ を割り当てる。Lean の [`Alive` と `shrink_alive`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDReduction.lean#L86-L118) は `Fits` で証明できる上界を許し、目的を切り替えるときには $\deg b$ を使う。

**補題7**　直線上のある正則点で目的多項式が非零になるとき、[`Fits.along`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDBounds.lean#L70-L102) の例外数は、特異点を含めて $n+h(n+1)$ 以下である。[`Along.grid`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDLines.lean#L131-L159) が一座標ずつ格子に移す。ここで以前の非零の観測値を全部保つのは、初めに零だった観測値が一つでも非零になればスコアが必ず上がることを示すためである。

## 第7節　有限個の検査多項式を選べる理由

**式 (9) から局所条件へ**　[`cleared`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDResp.lean#L51-L63) の余分な因子 $\Delta$ により、特異点ではベクトル全体が零になる。無限体上で [`column_iff` と `proper_hit`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDCoeff.lean#L68-L111) が、係数列で非零を検出できることと正則な証拠点の存在を結び付ける。[`proper_substitution`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDEmbed.lean#L140-L154) が、より少ないラベルに制限した配列の証拠点を零で埋め戻し、$\mathcal L_h$ の結論を得る。

**補題8に使う整列準順序**　[`OI.pivot_wqo`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/OI.lean#L162-L198) は、使われないラベルも含めてテンソルの位置を語に符号化する。[`homogeneous_stop`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDProfile.lean#L75-L103) は、検査結果が斉一な配列の先頭部分を取り、$U_h$ のピボットがすべて $P_h$ にもあることを示す。これが `Done` である。$P_h\subseteq U_h$ の下で [`matrixDone_eq`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDMatrixProfile.lean#L151-L180) が式 (10) を導く。論文はピボット数と次元の一致を使う。Lean の [`OI.eq_of_pivots`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/OICoordinate.lean#L139-L169) は $U_h\setminus P_h$ の中で先頭位置が最も遅いベクトルを選び、その先頭成分を消して矛盾を得る。

**補題9と二つ目の整列準順序**　[`OI.star_wqo`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/OI.lean#L102-L130) は先頭ラベルを固定し、先頭単項式の指数を比較する。[`offer_star` と `offer`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDDivide.lean#L41-L118) はラベル数と先頭単項式の辞書式順序による帰納法を用いる。式 (11) で、以前の規則 $q=0$ と先頭係数の非零条件が両配列に成り立つから、[`cancelAt_eval`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDCancel.lean#L99-L108) により $p'(E)=0$ かつ $p'(E')=\operatorname{lc}_Y(q)(E')p(E')\ne0$ となる。係数を割る必要はない。論文は規則の多項式を非零とする。Lean の [`Rule`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDCancel.lean#L59-L77) は零多項式も格納できるが、先頭係数の非零条件により、そのような規則が実際の組で成立することはない。

**補題5の仕上げ、式 (12)**　論文の有限分岐の木に対応するのは [`OI.rule_restart_wf`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/OI.lean#L371-L384) と [`stage`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDStage.lean#L38-L100) である。Lean では履歴の拡張に関する整礎帰納法で、必要な検査を含む有限集合と数値上界を取る。履歴中の方程式の最大全次数に $h_0$ を足した値を $h$ とするので、安定な変更は履歴中の方程式を保つ。先頭係数の非零性は次数によらず保たれる。新しい規則を全体に広げる先は、変更前の斉一な配列である。長さ $k$ の方程式と長さ $k-1$ の先頭係数の検査に [斉一性を別々に使う](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDCancel.lean#L82-L97)。最後に [`OI.finiteRamsey`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/OIRamsey.lean#L177-L209) と [`collection`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BDCollection.lean#L22-L58) が体に依存しない閾値を与える。

## 固定データの準備と実行時間の範囲

第7節末は、$d,h_0$ から有限の木や彩色を列挙して必要な定数を探す方法を説明する。[`fixed_coefficient_rank`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/Main.lean#L59-L77) は、$d$ を固定して $h_0=1$ に対する検査多項式の族と $L$ を選んだ後に、体、次元、入力を量化する。係数ランクの仮定は返り値の正しさに使い、実行時間の上界は仮定を満たさない入力にも成り立つ。

時間上界に含める [`Algorithm.Prepared` の準備計算](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/AlgorithmPlan.lean#L21-L45) は、選択済みのデータを使って次元などから反復回数・格子の大きさ・記憶容量を求める。検査多項式の族と $L$ 自体を $d$ から求める列挙の計算量は、この上界の範囲外である。

## 第8〜10節　実行、計算量、主定理の読み方

### 実行ごとの費用と上界

- **式 (13)**　[`Code.run`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/ModelMachine.lean#L196-L225) が返す値、実行ステップ数、スカラーの高さの最大値は、一つの実行に属する。表の構築や走査では各アドレスを訪れる。列挙順は [`Layout.visits_eq`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/ModelEnum.lean#L230-L258) に対応する。
- **実行前の上界**　[`Code.work`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/ModelWork.lean#L37-L56) は未実行の分岐も加え、空のループに対しても本体の構文を数える。[`Code.leaves_le_work`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/ModelWork.lean#L56-L70) が構文上の基本命令の個数を、[`Code.steps_le_work`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/ModelWork.lean#L117-L149) が実際のステップ数をそれぞれ抑える。実際の実行時間として両分岐を毎回加算するわけではない。
- **消去法**　[`LA.step`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/LAElimination.lean#L41-L46) では、更新前の $M,G$ から [`LA.residual`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/LAElimination.lean#L32-L33) で $R=M-MGM$ を作り、[`LA.corrector`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/LAElimination.lean#L35-L39) で $G$ を更新する。[`LA.Selected.minor_inverse`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/LAElimination.lean#L181-L191) によって、更新後も $G$ の非零部分を入力行列から選んだ正方部分行列の逆行列として追える。[`LA.solve_correct`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/LASolve.lean#L71-L95) とそれに続く各定理は、ランク、一般逆行列、正則な場合の逆行列、ランクの仮定の下での係数分解を与える。
- **式 (14)**　本文は積、消去法、二つの走査で実際に訪れる箇所を数えて漸近上界を導く。形式化では [`LA.solveCost`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/LACost.lean#L51-L77) や [`Algorithm.answerCost`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/AlgorithmCost.lean#L192-L206) で各段階に余裕のある上界を割り当て、[`Algorithm.poly_answerCost`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/AlgorithmCost.lean#L250-L264) で多項式による評価を得る。式 (14) はこれらの定義を文字どおり展開した等式ではない。

### 数値の大きさとスカラー命令

逆行列の成分の高さには [`ht_invMatrix`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/SCHeight.lean#L60-L78) を使う。[`LA.Good.ht_G`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/LASize.lean#L22-L49) と [`LA.ht_solveG`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/LASize.lean#L89-L100) は、消去法で更新される $G$ の高さを元の行列から直接評価する。中心の探索で持ち越すのは累積変位、ランクの探索で持ち越すのは次の出発点である。それぞれの更新で加える量を抑えるのが第9.2節の議論である。

下表の定数は、公開版が各プログラムに割り当てた上界である。第9節では、これらの大きな定数を知らなくても多項式時間性を追えるように、操作を数えて次数の上界を別に示した。$J$ はスカラーの高さの上限、$D=2J$ は拡大体の計算で一時的に扱う多項式の次数上限、$k=2J+2$ は二進版の絶対値の桁幅を表す。ここでの $D$ は式 (6) の直線上の上界とは別の局所記号である。

| 計算 | 上界 | 根拠となる宣言 |
|---|---|---|
| 多項式の除算 | $4096(D+2)^4$ | [`Scalar.Dense.division`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/SCArithmetic.lean#L186-L200) |
| 多項式の最大公約数 | $16384(D+2)^5$ | [`Scalar.Dense.gcdBuf`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/SCArithmetic.lean#L201-L216) |
| 多項式の約分と容量の変更 | $70000(D+2)^5$ | [`Scalar.Dense.norm`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/SCArithmetic.lean#L219-L224) |
| $K(t)$ のスカラー命令一つ | $100000(2J+2)^5$ | [`Scalar.simCost`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/SCSim.lean#L17-L23) |
| $k$ ビットの符号なし乗算と除算、各1回 | $2000(k+1)^2$ | [`Binary.cTimes`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/SCNatCost.lean#L51-L66)、[`Binary.cDivide`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/SCNatCost.lean#L67-L74) |
| 整数の最大公約数 | $7000(k+1)^3$ | [`Binary.cGcd`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/SCWordCost.lean#L17-L28) |
| 二進版の約分 | $15000(k+1)^3$ | [`Binary.cNorm`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/SCBinaryCost.lean#L28-L35) |
| 有理数のスカラー命令一つ | $10^6(2J+3)^3$ | [`Binary.simCost`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/SCBinaryCost.lean#L17-L23) |
| 入力1セルの複写と桁の補充 | $2(5k+1)+12$ | [`Binary.Input.padCost`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BinaryPad.lean#L66-L77) |

[`Algorithm.costOverField`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/AlgorithmField.lean#L94-L101) は係数・格子の準備の費用に、探索の上界とスカラー命令の上界の積を加えている。有理数の直接計算では、[`Algorithm.BitBound`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/AlgorithmRational.lean#L137-L166) が既約分数のビット長と約分前・互除法途中の整数の桁数を扱う。[`Algorithm.binary_spec`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BinaryRank.lean#L37-L64) と [`Algorithm.BinaryRun`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BinaryRank.lean#L76-L89) は、入力のビット長が指定範囲にあるときの、直接計算との返り値の一致と時間を扱う。二進版の構文に体演算が含まれないことは [`Algorithm.binary_noField`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/BinaryRank.lean#L37-L45) が保証する。

### 量化順序と形式化の範囲

[`Algorithm.plan_exists`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/AlgorithmPlan.lean#L30-L49) で選んだ準備計算の実際のステップ数は、主定理において行列の計算のステップ数に加わる。入力が係数ランクの約束を破っても時間は抑えられる。[`ProgramBounds`](https://github.com/tomabou/math/blob/9325268728b256f685cb7a8e74f48358892503de/edmonds-coefficient-rank/Main.lean#L35-L41) は構文から得る上界も含む。有理数の直接計算で入力ビット長の上界 $H$ は実行を固定した後に量化される。二進版のプログラムの選択には $H$ が必要になる。

第11節の、一次の応答ベクトルの生成系から最大 $1+(md)^2$ 個の候補を選ぶ議論は、第1版のとおり自然言語の帰結として記載している。公開版の主定理にも、下記の補足ファイルにも、この一般の線形包の議論の形式化は含まれない。

## 改訂で追加した具体例

[ReadingExamples.lean](../ReadingExamples.lean) は主定理を収めた `Main` をインポートする。`ReadingExamples` 名前空間に置き、主定理の証明からは独立している。本文のラベル $1,2,3$ は Lean では $0,1,2$ になる。次の表に追加の22件の定理を示す。

| 論文の箇所 | 何を確かめるか | 補足ファイルの宣言 |
|---|---|---|
| 第6節直前の見取り図 | どの体でも $\det D_C(x)=1$ であり、全点が正則である。応答行列と移動後の配列を計算すると、元の目的多項式の値は上二重対角行列 $M(x)$ の行列式に一致する。 | [`det_chain`](../ReadingExamples.lean#L46)、[`chain_reg`](../ReadingExamples.lean#L50)、[`chain_resp`](../ReadingExamples.lean#L55)、[`chain_change`](../ReadingExamples.lean#L66)、[`objective_det`](../ReadingExamples.lean#L77)、[`two_steps`](../ReadingExamples.lean#L83) |
| 第6節、外の座標を動かす例 | $(1,3)$ に制限したときの局所条件は、移動前に成り立ち、移動後には崩れる。対応する検査値は $x_2$ である。 | [`pull_chain`](../ReadingExamples.lean#L101)、[`pair_reg`](../ReadingExamples.lean#L109)、[`pair_resp`](../ReadingExamples.lean#L113)、[`affine`](../ReadingExamples.lean#L125)、[`before`](../ReadingExamples.lean#L140)、[`after`](../ReadingExamples.lean#L159)、[`observe`](../ReadingExamples.lean#L174) |
| 第7.1節、第10節 | 三つのラベル全体に対する局所条件は、移動前には失敗し、移動後には成り立つ。移動後については座標平面上の応答から直接証明する。 | [`all_three_required`](../ReadingExamples.lean#L186)、[`planes_identity`](../ReadingExamples.lean#L202)、[`after_move`](../ReadingExamples.lean#L212) |
| 第7.2節 | $(3,1)$ は $(5,2)$ に埋め込めるが、中央のラベルを置けない $(3,2)$ には埋め込めない。 | [`pivot_match`](../ReadingExamples.lean#L257)、[`pivot_gap`](../ReadingExamples.lean#L262) |
| 第7.4節 | 先頭単項式の指数の記録が、零の文字を挿入した四つのラベルの記録を割り切る。 | [`record_match`](../ReadingExamples.lean#L282) |
| 第7.5節 | 二度の消去の恒等式、二つの評価点での零・非零、二つのラベルの規則が一つのラベルには埋め込めないこと。 | [`two_cancellations`](../ReadingExamples.lean#L290)、[`two_points`](../ReadingExamples.lean#L296)、[`one_label_fresh`](../ReadingExamples.lean#L308) |

第6節の例と第7.1節の例は対象とする配列の大きさが違う。二つのラベルへの制限では局所条件が崩れ、三つのラベル全体では同じ移動で局所条件が得られる。補題6の論証を具体的に追う例であり、この検査多項式が定理から選ばれる特定の検査族に必ず含まれるという主張はしていない。第7.5節の例では補題9で使う消去だけを検査し、二点間の変更の安定性は仮定しない。
