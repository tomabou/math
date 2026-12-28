import GMP.Records.Gather
import GMP.Records.Revision
import GMP.Queries.Bounds.Poly

/-!
# A single polynomial budget for the local procedures

All constants below are obtained from scalar expression derivations.
Only the per-token lookup uses a variable bound.
-/

namespace GMP.Records

open GMP.Queries.Digit (Bit)
open GMP.Cost GMP.Near.Fixed GMP.Tour GMP.Reduction.ArrayCode
open GMP.Queries GMP.Cords
open GMP.Queries.Anchor (Tuple tokens)
open GMP.Queries.Tracks (Pairs)
open GMP.Panels.Dispatch (Request Keys)
open GMP.Plugs (Record)

variable {i j n m c d k L : ℕ} {p q : Pairs} {v : Tracks.Rays}
  {a b : Bool} {pos rot : ℕ → ℕ} {G : Instance (Fin n) (Fin m)}
  {E W X Y Z U V : Type} {reader : E → Digit} {f : Digit}

open GMP.Panels.Short (Issue)
open GMP.Queries.Tracks (Badge)

open GMP.Structures (Poly)
open GMP.Tour.History (travelCost)

structure Fees where
  entries : Rays.Charges
  read : ℕ
  where_read : ∀ x, (prepareCode.run x).2 ≤ read
  compare : ℕ
  where_compare : ∀ x, (routeCode.run x).2 ≤ compare
  signal : ℕ
  where_signal : ∀ x, (requestCode.run x).2 ≤ signal
  mode : ℕ
  where_mode : ∀ x, (choiceCode.run x).2 ≤ mode
  amend : ℕ
  where_amend : ∀ x, (revisionCode.run x).2 ≤ amend
  finish : ℕ
  where_finish : ∀ x, (afterCode.run x).2 ≤ finish
  register : ℕ
  where_register : ∀ x, (depositCode.run x).2 ≤ register

theorem fees : Nonempty Fees := by
  obtain ⟨e⟩ := Rays.charges
  obtain ⟨a,ha⟩ := prepareCode.bounded
  obtain ⟨b,hb⟩ := routeCode.bounded
  obtain ⟨c,hc⟩ := requestCode.bounded
  obtain ⟨d,hd⟩ := choiceCode.bounded
  obtain ⟨l,hl⟩ := revisionCode.bounded
  obtain ⟨r,hr⟩ := afterCode.bounded
  obtain ⟨s,hs⟩ := depositCode.bounded
  exact ⟨e,a,ha,b,hb,c,hc,d,hd,l,hl,r,hr,s,hs⟩

namespace Fees

variable (bill : Fees)

def supply := source bill.where_signal
def visit (w : ℕ) := travelCost (Bounds.bits w)+3
def inquiry (w : ℕ) := reportCost bill.read (entryCost bill.entries (visit w)) (checkCost (visit w))
def edit (w : ℕ) := repairCost bill.amend bill.finish (checkCost (visit w))
def rate (w : ℕ) := bill.inquiry w + bill.edit w + (bill.mode+1) + (bill.compare+1)

theorem visit_poly : Poly visit :=
  (Bounds.comp Tracks.travel_poly Bounds.bits_poly).add (.const 3)

theorem tests_poly : Poly (fun w => checkCost (visit w)) :=
  (((Poly.const 12).mul visit_poly).add (.const 24)).add (.const _)

theorem entries_poly : Poly (fun w => entryCost bill.entries (visit w)) := by
  have small : Poly (fun w => Rays.fee bill.entries.arc (visit w)) :=
    ((Poly.const _).add ((Poly.const 2).mul visit_poly)).add (.const 3)
  have pair := (small.add small).add (.const 2)
  exact (((Poly.const 2).mul pair).add (.const _)).add (.const 4)

theorem poly : Poly bill.rate := by
  have hit : Poly bill.inquiry :=
    (((Poly.const _).add ((Poly.const 2).mul bill.entries_poly)).add tests_poly).add (.const 7)
  have rev : Poly bill.edit :=
    (((Poly.const _).add tests_poly).add (.const _)).add (.const 3)
  exact ((hit.add rev).add (.const _)).add (.const _)

end Fees
end GMP.Records
