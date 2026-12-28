import GMP.Press.Stock
import GMP.Startup.Read
import GMP.Mid.Card

/-! # Static row labels for the two middle regimes -/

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


def nameCode : Formula Bit
    (fun z : Shelf.Office W × ℕ => Cords.duo (Records.fromOffice z)) :=
  Formula.focus (h := Records.fromOffice)
    (by unfold Records.fromOffice Shelf.ledger; certify_cost) Cords.duoCode

def labels (x : Shelf.Office W) :=
  Shelf.develop (Classes.blank Tracks.blank) nameCode x

def SheetCost (b : ℕ) (W : Type) :=
  ∀ x : Shelf.Office W, (labels x).1.size = (Shelf.ledger x.1).size ∧
    (∀ i < (Shelf.ledger x.1).size,
      (labels x).1[i]? = some (Cords.duo (Records.fromOffice (x,i)))) ∧
    (labels x).2 ≤ 5+(Shelf.ledger x.1).size*(b+7)

theorem sheet_cost (W : Type) : ∃ b, SheetCost b W :=
  Shelf.develop_spec (Classes.blank Tracks.blank) (nameCode (W := W))

theorem labelled (law : SheetCost b W) :
    h.Printed U (labels (Delta.opening h L w v U cmd ε)).1 := by
  let x := Delta.opening h L w v U cmd ε
  obtain ⟨size,read,_⟩ := law x
  refine ⟨size.trans h.row_count,?_⟩
  intro r
  have lt : r.val < (Shelf.ledger x.1).size := r.isLt.trans_eq h.row_count.symm
  change Classes.table Tracks.blank (labels x).1 _ = _
  rw [Classes.table,read _ lt]
  exact FrozenChart.Bag.posted h U r

def inputs (x : Shelf.Office W) : Bounds.Args :=
  let cmd := x.2.1.2.1.1
  (x.1.2.1.1.1.1,x.1.2.1.1.1.2,cmd.1,cmd.2.1,1)

def header (x : Shelf.Office W) : Run Bounds.Header := Bounds.start (inputs x)

theorem header_checked :
    Checked Bit (fun x : Shelf.Office W => keep x (header x)) := by
  have v : View Bit (inputs (W := W)) := by unfold inputs; certify_cost
  exact Checked.frame Bounds.start_checked |>.input (.save (by certify_cost) v)

theorem header_spec (fit : Bounds.Input n m (2*k+1) (cap+1))
    (len : cmd.1 = 2*k+1) (days : cmd.2.1 = cap) :
    let z := header (Delta.opening h L w v U cmd ε)
    z.1 = Bounds.header n m (2*k+1) (cap+1) ∧
      z.2 ≤ 49+18*Time.width n := by
  obtain ⟨eq,fee⟩ := Bounds.start_spec n m (2*k+1) cap 1
  have le := fit.height
  change _ ≤ 49+9*Time.width n + 9*Levels.height (cap+1) at fee
  change (Bounds.start (n,m,cmd.1,cmd.2.1,1)).1 = _ ∧
    (Bounds.start (n,m,cmd.1,cmd.2.1,1)).2 ≤ _
  rw [len,days]
  exact ⟨eq,fee.trans (by omega)⟩

end GMP.Press
