# 内部手続きが停止する入力

[主定理](../FastLDMI/Main.lean) が要求するのは、任意の歪対称の入力から開始した実行が停止することです。内部の部分手続きはそれぞれ定義域を持ちます。[各呼び出しの証明](Calls.md) に加えて、次の補題では停止性を得るための条件を個別に取り出しました。いずれも [ProofChecks](../FastLDMI/ProofChecks.lean) に含まれます。

## [局所処理の8か所](../FastLDMI/Gate/Local/Main.lean)

| 呼び出し箇所 | 有限実行の証明 |
| --- | --- |
| [Dale.prepare](../FastLDMI/Gate/Local/Exact.lean) | `dale` は dispatch 時の初期列も任意。呼出元全体は既存の `Audit.Calls.dale_prepare` に `exact_call` を適用できる。 |
| [Reef.compile](../FastLDMI/Gate/Local/Reef.lean) | `reef_compile` は `Dock` と処理対象列の各 `New` で足りる。初期集合 `U` に作業添字があっても最初の書込みで上書きする。末尾のペア列 `T` の長さ制約も不要。 |
| [Reef.recover](../FastLDMI/Gate/Local/Reef.lean) | `reef_recover` は保存されたグラフの `Ordered` のみを使う。グループや先頭選択の証明は不要。 |
| [Cove.list](../FastLDMI/Gate/Local/Fetch.lean) | `cove_list`、`cove_any` は全格納器の幅内呼出しが有効なら、選択マスクの長さ・内容が任意でも成立。`TF.seek_some` が返す添字は問い合わせ先の幅内に入る。 |
| [Cove.leaf、Brook.support](../FastLDMI/Gate/Local/Installed.lean) | `cove_leaf`、`brook_support` は決定性、幅内の fetch、問い合わせ添字が幅内であることだけを使う。`cove_installed`、`brook_installed` で具体的な保存表の不変量に接続。 |
| [Brook.compute](../FastLDMI/Gate/Local/Single.lean) | `brook_compute` は実際の `TJ.Extended.machine` で小さい領域なら全域。大きい場合は親サイトの `TJ.Input.single` を外した `Branch` を使う。 |
| [Dune.plant](../FastLDMI/Gate/Local/Many.lean) | `dune_plant` は実際の `Many.Extended.machine` で `Dune.Input.zero` を外せる。末端の `many` は開始列が空なら全域。 |

## 行列と検索の5か所

* [eval と pour](../FastLDMI/Gate/Inner/Total.lean) は任意の引数に対して停止します。
* [表の作成と読み取り](../FastLDMI/Gate/Inner/Entries.lean) と [呼び出し側](../FastLDMI/Gate/Inner/Callers.lean) では、`pour` が実際に作った各対象に対して `Flat.init` の停止性を示します。初期化した表では有効な添字ごとに `Flat.fetch` が停止します。
* [solve](../FastLDMI/Gate/Inner/Mesh.lean) は行列と対応関係が `Clean h B univ` を満たし、$p.n \le 2^{p.l}$ であれば、任意の要求族に対して `Strip.solve` の実行を得ます。[oracle と refill](../FastLDMI/Gate/Inner/Sweep.lean) は射影後の実引数からこれらの条件を導きます。

これらの条件は Lean の証明で使います。実行中に入力を集め直したり、条件を一括検査する演算を追加したりする必要はありません。[呼び出し箇所の補助検査](GuardAudit.md) と、[主定理で扱う探索の応答列と費用](Gate.md) も参照してください。
