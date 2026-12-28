import GMP.Press.Packet
import GMP.Press.Funding

/-! # Loading the middle-regime service with two empty tapes -/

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


abbrev Desk (W : Type) := Records.Desk (Roll W)

abbrev Start (W : Type) := (Records.Parcels × Kit W) × Shelf.Office W × Delta.Room W

def restored (x : Start W) (stride high : ℕ) (ids : Array ℕ) (out : Axis.Tape)
    (log : Array (Anchor.Tuple 3)) : Shelf.Marked W Tracks.Badge (Desk W) :=
  let p := x.1.1
  let z := x.2.1
  let n := z.1.2.1.1.1.1
  let rows := z.2.1.2.2.2.rows
  let table : Records.Tables := (rows,n,stride,p.2.2)
  let roll := (((high,stride),log),x.1.2,out,x.2.2)
  (z.1,(p.1.1.2,p.2.1),(p.1.2,0),(ids,roll,table),z.2.2)

def assemble (x : Start W) :=
  Cost.bind (Cost.mul 2 x.1.1.1.1.2) fun stride =>
  Cost.bind (Cost.add (Delta.chart x.2.1).round 1) fun high =>
  Cost.bind (Cost.extend ((x,stride),high) 0 (0 : ℕ)) fun u =>
  Cost.bind (Cost.extend u 0 Axis.zero) fun v =>
  Cost.bind (Cost.extend v 0 (Anchor.zero 3)) fun a =>
    let d := a.1.1.1
    ret (restored d.1.1 d.1.2 d.2 a.1.1.2 a.1.2 a.2)

theorem assemble_checked : Checked Bit (assemble (W := W)) := by
  unfold assemble restored Delta.chart
  certify_cost

def register (prep : Shelf.ReadWords W) (x : Shelf.Office W) :=
  Cost.bind (keep x (packet x)) fun u =>
  Cost.bind (Cost.frame (stock prep) (u.2,u.1)) fun a =>
  Cost.bind (Cost.frame (Delta.initial prep).run ((a.1,a.2.2),a.2.1)) assemble

theorem register_checked (prep : Shelf.ReadWords W) : Checked Bit (register prep) := by
  have mv : Move Bit (fun z : Records.Parcels × Shelf.Office W × Kit W =>
      ((z.1,z.2.2),z.2.1)) := by certify_cost
  exact Checked.pipe packet_checked
    (.pipe (.input Move.swap (.frame (stock_checked prep)))
      (.pipe (.input mv (.frame (Delta.initial prep).checked)) assemble_checked))

def declare (prep : Shelf.ReadWords W) : Shelf.Declare W Tracks.Badge (Desk W) :=
  ⟨register prep,register_checked prep⟩

end GMP.Press
