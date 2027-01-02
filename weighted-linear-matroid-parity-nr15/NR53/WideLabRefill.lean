import NR53.WideLabWindow
import NR53.SparsePressFlight

/-! A refill already computes the old stack directory for its own output. Retain its projected version for the next shift and charge the strict copy. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart.Wide
open Finset Front Phys Phys.Uncut Refill
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ} {y : Sheet F}

def seed (y : Sheet F) : Archive.Wide.Seed F :=
  Fast.Frozen.projected (directory y)

theorem seed_primitive (q : Supported y) (n : ℕ) :
    Archive.Wide.Primitive (seed y) n (fun i => thinPile ((resume y).1.1.2 i)) :=
  Archive.Wide.Primitive.of_projected (Fast.from_sheet q.valid) n

theorem seed_paid (h : 0 < δ) (a : I → Sheet F) (g : ∀ i, Supported (a i)) :
    Paid F a (fun i => seed (a i)) (fun i => afterTime δ (a i)) := by
  have b := paid_stack_directory h a (fun i => (g i).ready) (fun i => (g i).runs)
    (fun i => (g i).valid)
  exact b.seq ((Fast.Frozen.pay_projected _).mono (fun i =>
    (Fast.time_le (component (a i))).trans
      ((Contacts.Remap.Runs.Short.tape_room _ _).2.1.trans (tape_room_after h (g i).ready.1))))

end NR53.Branched.Restart.Wide
