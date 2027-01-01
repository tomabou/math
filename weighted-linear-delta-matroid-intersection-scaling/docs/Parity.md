# 整数の二等分と偶奇の計算

[FastLDMI.ParityAudit](../FastLDMI/ParityAudit.lean) は、桁ごとの手続きに受け渡された価格の可除性と、整数一個の偶奇判定に使う基本操作の照合を行います。

## 実際に受け渡された価格

`ParityAudit.run_fees` は、歪対称入力について、[初期設定を含む実行](../FastLDMI/Execution/Operational.lean) のテープ上に初回の呼び出しがあり、すべての呼び出しに適切な価格が渡されることを示します。[主定理の詳細記録](../FastLDMI/Main.lean) からこの実行を得るには、`Operational.recorded` の結論の `base` を使います。

* [Driver](../FastLDMI/Execution/Parity/Driver.lean) の `Issues.program` は、初回と各継続回について、記録に保存された実引数の料金表が $u_j=4(b_j-l)$ の形であることを示します。$b_j$ はその時点の符号付き接頭部、$l$ は共通の初期印です。証明は引数を組み立てる命令列、呼び出し、ループの実行を追います。
* [Public](../FastLDMI/Execution/Parity/Public.lean) の `Covered.first` と `Covered.next` は、テープに現れる個々の呼び出しに適用できます。前処理・復元部分から桁呼び出しが発生しないことも確認しています。
* [Cells](../FastLDMI/Execution/Parity/Cells.lean) では、初回の `Numeric.Entry.Code.First.prices` の二つの実ラベル経路を展開します。どちらも一成分を読み、$u_j/2=2(b_j-l)$ を正確に計算します。タグの検査を含めて一経路あたり34操作です。初回と継続回の `Global.decodeEntry` が行う二度の二等分はともに正確で、$u_j/2/2+l=b_j$ が11操作で得られます。この11操作は引数となる成分を読み出した後の内訳です。

## 負の整数を含む偶奇判定

内部の双対価格一個について、定数2による整数商を基本算術として数えます。[Scalar](../FastLDMI/Execution/Parity/Scalar.lean) の `quotient` は、符号によらず $2q\le x<2q+2$ となる一意の商 $q$ を使うことを示します。加算で $q+q$ を作り、減算で $r=x-(q+q)$ を求め、$r=1$ を比較します。例えば $x=-2k-1$ かつ $k\ge0$ のとき、$q=-k-1$、$r=1$ です。

`parity_exact` と `odd_exact` は、この命令列が [Pulse.parity と Pulse.odd](../FastLDMI/Pulse/Scalar.lean) に値と時間の両方で一致することを示します。読み出しと中間結果の保存を含め、整数なら15操作、自然数の添字を整数として読み直す場合は19操作です。複数の価格を束ねた符号化は使いません。桁位置そのものを二等分するときの可除性については [DigitSteps](DigitSteps.md) を参照してください。

```sh
lake build +FastLDMI.ParityAudit
```

```lean
import FastLDMI.ParityAudit
open FastLDMI

#print axioms ParityAudit.run_fees
#print axioms ParityAudit.Covered.next
#print axioms ParityAudit.price_paths
#print axioms ParityAudit.decode_exact
#print axioms ParityAudit.parity_exact
#print axioms ParityAudit.odd_exact
#print axioms ParityAudit.quotient
```
