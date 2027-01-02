import NR15.Wake.Story
import NR15.Shore.Evidence
import NR15.Delta.Cancel
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bay

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
variable {x : Attempt F c}

open NR15.Root.High.Logbook
open NR53.Repair.Actual.Forest
variable {a : Return δ k x} {key : Mem ℕ} {fare : ℕ}



namespace Return
variable (a : Return δ k x)
abbrev shift := changeOf a.q.z.τ a.table (Middle.slips a.b.state)
abbrev tags := Bar.picking (wide₁ x) a.b.state a.table
abbrev vector := Repair.transport a.q.D a.q.u.matrix
end Return

namespace Run
variable (q : Run x)

theorem prior_order : Reel.Orderly (wide₁ x) q.out.2.1 := by
  obtain ⟨_,_,_,_,_,p,l,_⟩ := (q.trip.witness (printer F) (hot_solves F)).overlap
  exact Reel.orderly p.taped l

theorem register : Registry (wide₁ x) q.landing.state q.out.2.1 :=
  Logbook.book (shape_of_reel q.prior_order q.origin.lawful) q.origin.lawful q.trip.file.high

theorem upright : Bands.Level.Sound (wide₁ x) q.landing.state := by
  have w := q.trip.floor.good 0 (fun _ _ => 0)
  exact typed_first w (q.trip.floor.output 0 (fun _ _ => 0)).2.2.2.2

end Run

theorem Proof.course (h : Proof a key fare) :
    ∃ L, Crown.Course a.q.goal.color (Ridge.deck (wide₁ x) a.q.landing.state)
      (Ridge.deck (wide₁ x) a.b.state) L (leafPrice (wide₁ x) a.q.landing.state)
      (leafPrice (wide₁ x) a.b.state) ∧ Journal.Stores (Ridge.deck (wide₁ x) a.b.state) L key := by
  obtain ⟨L,_,_,_,r,g,_⟩ := h.steps.steps
  have j := (r.backwards (Deposit.final r.top)).course
  rw [List.append_nil] at j
  exact ⟨_,j,g⟩

theorem Proof.registry (h : Proof a key fare) :
    Floors a.q.out.2.1 (slips a.b.state) (fun i : Fin (wide₁ x) => key i.val) 2 := by
  obtain ⟨L,r,g⟩ := h.course
  rw [show (fun i : Fin (wide₁ x) => key i.val) = _ from funext g]
  exact floors a.q.register (rows_at a.r.receipt).1 a.q.upright (typed a.r.receipt) r.trail r.stable

theorem Proof.shifted (h : Proof a key fare) :
    Twist a.shift (rank₁ x) a.tags (fun i => key i.val) :=
  picked (twist a.r.receipt h.registry a.q.origin.wide)


end NR15.Bay
