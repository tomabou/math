import NR15.Cascade.Inputs
import NR15.Cut.Room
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

open NR15.Root.High.Logbook NR15.Cut
open NR53.Repair.Actual.Forest
variable {a : Return δ k x} {key : Mem ℕ} {fare : ℕ}

open NR15.Cascade


theorem sized (x : Attempt F c) : Rudder.Sized (wide₁ x) (rank₁ x) (scale₁ x) := by
  refine ⟨?_,?_,rfl⟩
  · apply (saved x).span.trans
    change 2*((t₁ x).pairs+(t₁ x).rows) ≤ Root.High.wide (t₁ x)
    unfold Root.High.wide;omega
  apply (saved x).rows.trans
  change 2*(t₁ x).rows ≤ Root.High.high (t₁ x)
  unfold Root.High.high;omega

abbrev Return.heavy (a : Return δ k x) (key : Mem ℕ) :=
  Cut.size (scale₁ x) a.board.2.1 a.q.z.hit (fun i => key i.val)

abbrev Return.toll (a : Return δ k x) (fare : ℕ) := 16 * (fare + a.q.fee)

namespace Proof
variable (pf : Proof a key fare)
include pf
theorem forward :
    Rudder.Scheduled (wide₁ x) (rank₁ x) (fund x) (Run.panel x) (rate₁ x)
      (scale₁ x) a.q.out.2.1 a.q.out.2.2.1 a.q.out.2.2.2 (mask x) key true (a.toll fare) := by
  refine ⟨inferInstance,a.q.z.hit,a.q.before,pf.common.start,sized x,?_⟩
  exact (Cut.first_fee (scale₁ x) a.q.out.2.1 a.q.z.hit (fun i => key i.val)).trans_le
    ((Nat.le_add_right ..).trans pf.billing)

theorem backward :
    Rudder.Scheduled (wide₁ x) (rank₁ x) (fund x) (block x) (rate₁ x)
      (scale₁ x) a.board.2.1 a.board.2.2.1 a.board.2.2.2 (mask x) key false (a.toll fare) := by
  refine ⟨inferInstance,a.q.z.hit,a.later,pf.common.last,sized x,?_⟩
  exact le_trans (Cut.light_fee ..) ((Nat.le_add_left ..).trans pf.billing)

theorem blocks :
    Spur.RoutePermit (wide₁ x) (rank₁ x) (fund x) (block x) (a.heavy key)
      (Cut.packed (Fathom.setup (wide₁ x) (rank₁ x) (scale₁ x) a.board.2.1
        a.board.2.2.1 a.board.2.2.2 (mask x) key false true)) (fun _ => true) :=
  Cut.allowed a.later pf.common.last (a.short _)

theorem count :
    a.heavy key * (scale₁ x).2.2 ≤ a.toll fare :=
  le_trans (Cut.dark_fee (scale₁ x) a.board.2.1 a.q.z.hit (fun i => key i.val))
    ((Nat.le_add_left ..).trans pf.billing)
end Proof


end NR15.Bay
