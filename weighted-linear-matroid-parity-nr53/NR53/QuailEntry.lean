import NR53.QuailZone
import NR53.QuailAllocation
import NR53.QuailShares
import NR53.KeaProgram
import NR53.GrebeBook

/-! Physical arguments, row allotments, and child specifications for one active page. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Upper
open Finset Substitute Substitute.Pool Branch NR53.Recovery.Labels
variable {m D m' D' n N : ℕ} {s B : ℝ}
open Pins
variable {F : Type} [Field F] [DecidableEq F] {J K : Type*}

structure Entry (F : Type) [Field F] [DecidableEq F] where
  raw : Book.Argument F
  data : Book.Log F
  claim : Return F → Prop
  rows : ℕ
  width : ℕ
  depth : ℕ
  prepaid : ℕ
  degree : ℕ
  V : Type
  [finite : Fintype V]
  [deq : DecidableEq V]
  c : Channels F IDs V data.2.2.2.1
  tip : V → Fin data.2.2.2.1
  amount : V → ℕ
  positive : 0 < depth
  limit : depth ≤ initial raw
  job : Pins.Job data.1 c tip data.2.1 (count raw) data.2.2.2.2 claim
  actual : Groups.Distributes data.1 c tip data.2.1 (count raw) degree
  fits : ∑ i, amount i ≤ rows

attribute [instance] Entry.finite Entry.deq

structure EndPoint (F : Type) [Field F] [DecidableEq F] where
  raw : Book.Argument F
  result : Return F
  bill : ℝ

namespace Entry
variable (x : Entry F)

def zoneOf := zone (initial x.raw) x.depth (x.positive.trans_le x.limit) x.limit

def slot (a : x.V) (v : Mem F) : Book.Argument F :=
  (x.data.2.2.1 (x.c.pin a).val,v)

def due (s B : ℝ) (j : ℕ) :=
  transfer s x.width B x.depth (shares x.tip x.amount j)

end Entry

end NR53.Recovery.Upper
