import NR15.Delta.Pair
import NR15.Delta.Location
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



namespace Run
variable (q : Run x)
theorem landing_leaf :
    leafPrice (wide₁ x) q.landing.state = leafValues (wide₁ x) q.out.1 :=
  (q.trip.location (printer F) (hot_solves F)).1
end Run

theorem Proof.common (h : Proof a key fare) :
    Floors a.q.out.2.1 a.board.2.1 (fun i : Fin (wide₁ x) => key i.val) 3 := by
  apply region_pass a.r.receipt a.q.origin (a.q.trip.earlier (printer F) (hot_solves F)) h.registry
  intro i m
  obtain ⟨L,e,s⟩ := h.course
  have y := e.save (i:=i) (m.trans_eq (s i))
  rw [a.q.landing_leaf,←a.r.receipt.leaf] at y
  exact y.symm

namespace Return
variable (a : Return δ k x)

theorem board_order : Reel.Orderly (wide₁ x) a.board.2.1 :=
  orderly_last a.r.receipt

theorem direct :
    readable (wide₁ x) a.board.1 = Repair.transport a.shift
      (Uncut.change a.vector (Old.basis (wide₁ x) a.q.out.2.1 a.q.out.2.1.1)) := by
  have e : readable (wide₁ x) a.board.1 = Repair.transport a.shift (readable (wide₁ x) a.q.out.1) :=
    (stripped a.r.receipt).1
  rw [e,(a.q.trip.location (printer F) (hot_solves F)).2] <;> rfl
end Return

theorem Proof.recover (h : Proof a key fare) (μ : Fin (wide₁ x) → Prop)
    (W : Matrix (Fin (wide₁ x)) (Fin (wide₁ x)) F)
    (e : residual a.board.2.1 μ (fun i => key i.val) * W =
      a.shift * residual a.q.out.2.1 μ (fun i => key i.val)) :
    readable (wide₁ x) a.board.1 =
      Uncut.change (Repair.transport W a.vector) (Old.basis (wide₁ x) a.board.2.1 a.board.2.1.1) :=
  a.direct.trans (readable_again a.q.prior_order a.board_order h.common h.shifted μ e _)


end NR15.Bay
