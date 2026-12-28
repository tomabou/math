import GMP.Near.Catalog.Books

/-!
# Global updates are shared by every list and every copy
-/

namespace GMP.Near.Catalog

open GMP.Near.Bins GMP.Near.Aggregate GMP.Near.Short

variable {k : ℕ} {E T H : Type} {p : Method k} {s : Source k} {N : Network} {z : Depot}
    {b : Ledger E T H} {r : Rates} {S W : Snapshot E} {U : Menu} {c : Cuts}
    {v : Resident p E T} {w : Working p E H} {e : E}

theorem selfRefines (c : Cuts) : Refines c c := fun _ j hj => ⟨j,hj,rfl⟩

theorem Staged.update (h : Staged p s N z b S c v) (step : Changes S W) (ok : W.valid e) :
    Staged p s N z b W c (frozen v e) :=
  ⟨h.base,h.graph,h.home,h.ready.later step (selfRefines c) _ ok,b.previous _ _ _ _ h.stored step⟩

theorem Running.update (h : Running p s N z b r S U c w)
    (step : Changes S W) (ok : W.valid e) :
    Running p s N z b r W U c (live w e) :=
  ⟨h.base,h.data,h.online.replace step _ ok,b.later _ _ _ _ _ h.valid step⟩

theorem reserve_update (v : Resident p E T) (e : E) (S W : Snapshot E)
    (b : Ledger E T H) (r : Rates) :
    reserve b r W (frozen v e)+S.bank (out v).2 = reserve b r S v+W.bank e := by
  simp only [reserve,frozen,out,memoryBank]
  omega

theorem balance_update (w : Working p E H) (e : E) (S W : Snapshot E)
    (b : Ledger E T H) (r : Rates) :
    balance b r W (live w e)+S.bank (get w).2 = balance b r S w+W.bank e := by
  simp only [balance,live,get,change,payload,Bins.balance,backendBank]
  omega

end GMP.Near.Catalog
