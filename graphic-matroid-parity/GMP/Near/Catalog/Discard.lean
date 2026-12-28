import GMP.Near.Catalog.Begin

/-!
# Ending a numerical epoch without rebuilding the static index
-/

namespace GMP.Near.Catalog

open GMP.Cost GMP.Near.Bins GMP.Near.Aggregate GMP.Near.Short GMP.Reduction.ArrayCode

variable {k : ℕ} {E D T H Q : Type} {p : Method k} {s : Source k} {N : Network}
    {z : Depot} {b : Ledger E T H} {rates : Rates} {S : Snapshot E} {U : Menu}
    {w : Working p E H} {l : Local E D T H Q} {c : Cuts}

def StopLaw (l : Local E D T H Q) (b : Ledger E T H) :=
  ∀ U c S v, b.valid U c S v →
    let y := l.discard v
    b.stored c S y.1 ∧ y.2+b.money y.1 ≤ b.credit v

theorem release_spec (h : Running p s N z b rates S U c w) (ok : StopLaw l b) :
    let v := release p l w
    Staged p s N z b S c v.1 ∧ (out v.1).2 = (get w).2 ∧
      v.2+reserve b rates S v.1 ≤ balance b rates S w+1 := by
  obtain ⟨graph,eq,ready,pay⟩ := Bins.release_spec h.online rates.cache
  obtain ⟨stored,credit⟩ := ok U c S _ h.valid
  have same : home (Bins.release w.2.1).1.2 = z :=
    congrArg Prod.fst h.online.epoch
  simp only [release,keep,stop]
  refine ⟨⟨h.base,graph,same,ready,stored⟩,eq,?_⟩
  simp only [reserve,balance]
  omega

end GMP.Near.Catalog
