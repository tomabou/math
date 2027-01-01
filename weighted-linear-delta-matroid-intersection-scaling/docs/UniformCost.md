# 実装の選択に先立つ定数の固定

[FastLDMI.UniformCost](../FastLDMI/UniformCost.lean) がまとめる補題の名前空間は `FastLDMI.UniformCost` です。任意に固定した $ε>0$ に対して、行列積などの有限係数表、次数、再帰の切替点、時間上界の実数係数 $C>0$ を先に一組選べます。その後で選ぶ通常探索と重み付き探索の各実装は、それぞれの仕様を満たす必要があります。

[uniform_listing](../FastLDMI/Audit/UniformCost/Listing.lean) は次の量化順序を持ちます。

```lean
∃ (text : Listing.Text) (C : ℝ), 0 < C ∧
  ∀ ω : Reader, Available ω → ∀ (p : TS2.Plant.Code) (v : p.Valid),
    ∃! x : Settings ω p v, Listing.literal x = text ∧ Fixed (compiled x) ε C
```

[Fixed](../FastLDMI/Audit/UniformCost/Envelope.lean) は各許容入力での有限な実行と結果・費用の一意性、返り値の正当性、同じ費用に対する $C N^{5/2+ε}\log(2+W)$ の上界を含みます。実装同士が同じ同点解を返すことや、実際の費用が同一になることまでは仮定も主張もしません。

## 証明の流れ

1. [uniform_kits](../FastLDMI/Audit/UniformCost/Envelope.lean) は共通の費用関数を満たすすべての手続きについて、実数係数を先に固定します。寸法準備の費用も加算します。
2. [Frame](../FastLDMI/Audit/UniformCost/Frame.lean) は数値計算に必要な量を取り出します。二つの探索実装を受け取らずに、各段の上界と再帰の下端に必要な倍率を定義できます。`fees_eq` が従来の費用式との一致を保証します。
3. [one_regular と tariff_series](../FastLDMI/Audit/UniformCost/Offers.lean) は通常探索の係数表と共通係数、重み付き探索の費用関数を選びます。[Scheme.exists_of_pos](../FastLDMI/Audit/UniformCost/Scheme.lean) の証明書 `s` は、実装を受け取る前に `s.params`、`s.bound` を確定します。プログラムに渡るのは有限データの `s.params` です。
4. [Scheme.generic](../FastLDMI/Audit/UniformCost/Universal.lean) は、指定した共通の費用付き契約の範囲内で、任意の通常探索カタログと重み付きコンパイラを受け付けます。`specialize` は二つの具体的なひな形に適用し、固定済みの設定の妥当性と `Fixed` を証明します。ここでの存在量化は妥当性の証明だけを返します。
5. [same_text](../FastLDMI/Audit/UniformCost/Listing.lean) は実装ごとにこの設定が一意に定まることを示します。

この一様性は、定義の既定分岐を変更した実装を比較する際にも使える量化順序です。既定分岐が実行されないこと自体をこの補題だけで結論づけることはできません。
