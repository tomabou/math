import NR53.QuailEntry
import NR53.BookArrive
import NR53.KeaSearch

/-! Bounds on physical storage and the dimensions used for full-page search. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Upper
open Finset Substitute Substitute.Pool Branch NR53.Recovery.Labels
variable {m D m' D' n N : ℕ} {s B : ℝ}
open Pins
variable {F : Type} [Field F] [DecidableEq F] {J K : Type*}

namespace Entry
variable (x : Entry F)

def pool (b : Bool) := x.data.1.pool b F
def localBill (s : ℝ) := own s x.rows x.width (max x.prepaid x.degree)

structure Fit : Prop where
  shape : Shape x.rows x.width (x.pool true) (x.pool false)
  labels : count x.raw ≤ x.width
  span : x.data.1.1 ≤ x.width+2
  axes : x.data.2.2.2.1 ≤ x.width
  rank : (x.pool true).n ≤ 8*initial x.raw
  degree : (x.pool true).n ≤ max x.prepaid x.degree + 1

open Book in
structure Loaded : Prop where
  get : x.data = shortData (loadPage x.raw)
  area : pending x.raw = true → Packing.area (partitionOf x.raw) ≤ 16*((x.rows:ℝ)*x.width)
  size : Book.size (loadPage x.raw) ≤ x.width
  span : (sheet (loadPage x.raw)).1 ≤ x.width+2
  exact : Force.Heavy.FullSize (Book.heavy (loadPage x.raw))
  height : (Book.heavy (loadPage x.raw)).fullRows ≤ 8*x.rows
  width : (Book.heavy (loadPage x.raw)).fullWidth ≤ 10*x.width

end Entry

end NR53.Recovery.Upper
