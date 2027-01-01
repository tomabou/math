import FastLDMI.Execution.Rows.Ticket
import FastLDMI.Execution.Rows.Load
import FastLDMI.Execution.Rows.Pass

/-! # Deliver one computed item to the plan's finite column -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

open Manual Arbor

variable {V W K : Type} [DecidableEq V] {v : Axis V}

def position (p : Layout v W K) : Fin (v.len+1) :=
  ⟨p.val.n,Nat.lt_succ_of_le (serves_iff.mp p.property.1)⟩

def insert (p : Layout v W K) (R : Cells v W K) (t : Clay.Gift V W K) := do
  let y ← ref t.up
  let z ← ref t.down
  let c ← ref t.child
  let pair ← Pulse.join y z
  let item ← ref (Item.mk c (some pair))
  let h ← ref p.val.root
  let n ← ref (position p)
  let r ← set R h n (some item)
  Pulse.join y r

theorem insert_ok (p : Layout v W K) (R : Register V W K) (t : Clay.Gift V W K) :
    Mirrors (Prod.map id (limit v)) (insertGift p.val R t) (insert p (limit v R) t) :=
  ⟨Prod.ext rfl (set_exact R p.val.root (position p) (some (save t))).1.symm,rfl⟩

end
end FastLDMI.Global.Slate.Rows

