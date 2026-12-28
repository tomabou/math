import GMP.Press.Birth
import GMP.Press.Funding

/-! # Pay for both copies of the word index, and record the launch state -/

namespace GMP.Press

open GMP.Cost GMP.Search GMP.Search.Ordered.Input GMP.Panels UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Near.Fixed

variable {n m k c d : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}

attribute [local irreducible] FrozenChart.pack
variable {w' : W} {ε : Bool}

variable {L' : Trail.Library} {q : ℕ}

open GMP.Shell.Meta
variable {b cap fee : ℕ} {K : Kit W} {ℓ : Tracks.Ledger G}

open FrozenChart

theorem sizes (sh : Budget.Shape n m k) (bound : cap*(2*k+1) ≤ n) :
    Bounds.Input n m (2*k+1) (cap+1) :=
  ⟨sh.vertices,sh.pairs,sh.dense,sh.simple,Nat.succ_pos _,sh.length_le,
    Nat.succ_le_succ ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans bound),
    Nat.succ_pos _⟩

theorem ready {r : ℕ} (law : SheetCost b W) (service : Indexed q)
    (read : Shelf.WordLaw prep ask c) (funds : Funding c r)
    (sh : Budget.Shape n m k) (line : Change.Lineage G.matrix s t h.code)
    (named : Routes.Named a.paths t) (lib : Trail.Valid h L)
    (cert : Shelf.Certified h ask c w v)
    (stored : Plugs.Materialized (k,L,h.pack.1.1) U)
    (bound : cap*(2*k+1) ≤ n) (len : cmd.1 = 2*k+1) (days : cmd.2.1 = cap) :
    let x := Delta.opening h L w v U cmd ε
    ∃ (E₀ : h.Printer) (K : Kit W) (fee : ℕ) (T : h.Itinerary) (ℓ : Tracks.Ledger G)
      (y : Delta.Room W), E₀.Installed K ask fee ∧ fee ≤ r*((2*k+1)*Time.width n) ∧
      E₀.Daybook K ε ask c cap h.emptyBag T ℓ ∧ ℓ.time = 0 ∧
      E₀.online K ε ask c h.emptyBag T (blank n k K y) ∧
      ℓ.Present (wall k cap ε) (Tracks.span n) v ∧
      ((declare prep).run x).1 = (x.1,(Tracks.span n,(labels x).1),
        beginAt n m k cap K y (Bag.cells h U a.rows) v) ∧
      ((declare prep).run x).2 ≤ rate b q c * (m*Time.width n) := by
  obtain ⟨⟨L',w',y,valid,ok,state,eq⟩,cost⟩ :=
    declared (ε := ε) law service read sh line named (sizes sh bound) len days cert stored
  obtain ⟨E₀,fee,ins,price⟩ := funds sh lib stored valid cert.first ok
  obtain ⟨T,ℓ,booked,time,daily,snap⟩ :=
    initial_day cert E₀ cap (h.stems L' a.rows v.1.1 w',U) state
  exact ⟨E₀,_,fee,T,ℓ,y,ins,price,booked,time,daily,snap,eq,cost⟩

end GMP.Press
