import FastLDMI.Audit.PriceOrder.Bindings
import FastLDMI.Audit.PriceOrder.Calls

/-!
# Scalar operation count and order dependence of the physical key sort

`paid` holds even for repeated elements and negative prices. The
arithmetic counters are bounded by the length plus two, while signed
data participate only in two single reads followed by one comparison.
`invariant` identifies the whole log under a change of key magnitudes.
-/

namespace FastLDMI.PriceOrder

theorem paid {V : Type} (q : V → ℤ) (l : List V) :
    let t := run q l
    t.result = Gliding.sort q l ∧
    Gliding.Listed q l t.value ∧
    Clean q (l.length+2) t.log ∧
    Grouped q t.log ∧
    t.log.countP fetch = 2 * t.log.countP compare ∧
    7 * t.log.countP compare ≤ (Gliding.sort q l).cost ∧
    (Gliding.sort q l).cost ≤ 19+110*(l.length.log2+1)*l.length := by
  obtain ⟨a,b,c,d⟩ := certified q l
  have h := grouped q l
  have e := (same q l).2
  exact ⟨a,b,c,h,h.cost.1,h.cost.2.trans_eq e,e.symm.trans_le d⟩

end FastLDMI.PriceOrder
