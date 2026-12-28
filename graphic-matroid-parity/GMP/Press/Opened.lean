import GMP.Press.Declare

/-! # Tapes, row labels and history from a single setup -/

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


def blank (n k : ℕ) (O : Kit W) (z : Delta.Room W) : Roll W :=
  (((k+1,2*Tracks.span n),#[]),O,#[],z)

def beginAt (n m k cap : ℕ) (O : Kit W) (z : Delta.Room W) (a : Records.Tables)
    (v : Tour.History.Data) :=
  Thresholds.status n m k (cap+1) 0 (blank n k O z,a) #[] v

def rate (b q c : ℕ) := Records.meter b + initial q c + Delta.initRate c + 13

theorem declared (law : SheetCost b W) (service : Indexed q)
    (read : Shelf.WordLaw prep ask c)
    (sh : Budget.Shape n m k) (line : Change.Lineage G.matrix s t h.code)
    (named : Routes.Named a.paths t)
    (fit : Bounds.Input n m (2*k+1) (cap+1))
    (len : cmd.1 = 2*k+1) (days : cmd.2.1 = cap) (cert : Shelf.Certified h ask c w v)
    (stored : Plugs.Materialized (k,L,h.pack.1.1) U) :
    let x := Delta.opening h L w v U cmd ε
    let z := (declare prep).run x
    (∃ L' w' y, Trail.Valid h L' ∧ h.Extracts ask w' c ∧
      Delta.State h.emptyBag ε ask c y ∧
      z.1 = (x.1,(Tracks.span n,(labels x).1),
        beginAt n m k cap (h.stems L' a.rows v.1.1 w',U) y
          (FrozenChart.Bag.cells h U a.rows) v)) ∧
      z.2 ≤ rate b q c * (m*Time.width n) := by
  let x := Delta.opening h L w v U cmd ε
  obtain ⟨table,fee⟩ := packet_spec (ε := ε) (w := w) (v := v) law sh fit len days stored
  obtain ⟨⟨L',w',lib,kn,st⟩,price⟩ := stock_spec (ε := ε) (cmd := cmd) sh line service read
    named cert stored
  obtain ⟨eq,ok,paid⟩ := Delta.initial_spec read sh h named L w v U cmd ε
  change ((Delta.initial prep).run x).1.1 = x at eq
  change (packet x).1 = (Bounds.header n m (2*k+1) (cap+1),(labels x).1,h.pack.1.1,U) at table
  change (stock prep x).1 = (x,h.stems L' a.rows v.1.1 w',U) at st
  change Delta.State h.emptyBag ε ask c ((Delta.initial prep).run x).1.2 at ok
  have depth : (Delta.chart x).round = k := h.round
  refine ⟨⟨L',w',_,lib,kn,ok,?_⟩,?_⟩
  · change (register prep x).1 = _
    simp only [register,Reduction.ArrayCode.keep,Cost.bind,Cost.frame,table,st,eq,assemble,
      Cost.mul,Cost.add,depth,Cost.extend,Cost.alloc,ret,restored]
    rfl
  change (register prep x).2 ≤ _
  simp only [register,Reduction.ArrayCode.keep,Cost.bind,Cost.frame,table,st,eq,assemble,
    Cost.mul,Cost.add,Cost.extend,Cost.alloc,ret]
  change ((Delta.initial prep).run x).2 ≤ _ at paid
  change (packet x).2 ≤ _ at fee
  change (stock prep x).2 ≤ _ at price
  have big := Nat.mul_pos sh.pairs (Time.width_pos sh.vertices)
  rw [rate,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

end GMP.Press
