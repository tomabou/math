import GMP.Near.Catalog.Direct

/-!
# Charging a complete query

Only the first successful union traversal uses a depth allowance.
Queries of direct lists have a uniform amortized price.
-/

namespace GMP.Near.Catalog

open GMP.Cost GMP.Near.Bins GMP.Near.Aggregate GMP.Near.Short

variable {k : ℕ} {E D T H Q : Type} {s : Source k} {q : Near.Row k}
    {b : Ledger E T H} {S : Snapshot E} {U : Menu} {d : Cuts}
    {l : Local E D T H Q} {x : Q} {P : ℕ → Prop} {c : Choice}
    {a : Access E} {rates : Rates} {f : Bool} {p : Method k} {C D' : ℕ}
    {N : Network} {z : Depot} {w : Working p E H} {r : Aggregate.Axes}

def queryPrice (C K D w F : ℕ) := C*w+C*w*(17+K+D+F+2+8)+4+(3*K*(C*w+1)+0)

theorem ask_spec (price : Priced a rates.inner rates.outer rates.cache)
    (bound : ∀ z, (targetFormula.run z).2 ≤ D')
    (method : Near.Correct f p C) (ready : Near.Ready s) (link : Linked p C s N)
    (records : Records (feed N.g r) (file z)) (names : Honors (z,d) S a)
    (online : Running p s N z b rates S U d w)
    (legal : Near.Legal s.1.1 s.1.2.1 q) (h : Matches f s q r.1 U S c P)
    (service : Direct l b U d S (get w).2 x c s q N.g P) :
    let y := ask p l a ((q,c,x),w)
    Running p s N z b rates S U d y.1.1 ∧ (get y.1.1).2 = (get w).2 ∧
      Union.Result (goal s q (eligible S c.2 P)) y.1.2 ∧
      y.2+balance b rates S y.1.1 ≤ balance b rates S w+
        queryPrice C rates.cache D' (Near.width s.1.1) b.fee := by
  obtain ⟨_,_,_,_,asker⟩ := method.result _ ready
  obtain ⟨answer,len,work⟩ := asker q legal
  rw [← link.graph] at answer
  have decision := h.decision online.data records
  obtain ⟨after,eq,result,time⟩ := hybrid_spec price bound answer decision names records.labels
    (v := w.2) ⟨online.online,online.valid⟩ (service.issued answer)
  simp only [ask,online.base,resolve,Cost.bind]
  refine ⟨⟨rfl,online.data,after.1,after.2⟩,eq,result,?_⟩
  have paid := Nat.mul_le_mul_right (17+rates.cache+D'+b.fee+2+8) len
  rw [Aggregate.price,link.height] at time
  simp only [holdings,Ledger.side] at time
  simp only [balance,queryPrice]
  omega

end GMP.Near.Catalog
