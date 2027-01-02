import NR15.Firth.Record

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Firth

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Branched
open NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Postorder NR53.Postorder.Split
open NR53.Postorder.Split.Pages.Compressed NR53.Phys.Reader.Collect.Balance
open NR53.Phys.Reader.Collect.Splitter (probe_thin)
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {a : I → Branched.Sheet F} {m N H D R : I → ℕ} {T : I → ℝ}
  {u : Branched.Sheet F} {n c h k : ℕ} {t : ℝ}
variable {s : ℕ}


variable {δ : ℝ} {G K Q : I → ℕ} {B : I → ℝ}

theorem handles_eq (u : Branched.Sheet F) :
    Contact.handles (Restart.limited u) = Contact.handles u := by
  unfold Contact.handles Restart.sent Restart.press
  rw [Restart.control_normal]
  rfl

variable (ok : ∀ i, Measures (a i)) (g : ∀ i, Press.Covered (Press.rev (a i)) (T i))
include ok g

theorem room :
    Restart.Room (fun i => Contact.header (Restart.limited (a i))) T := by
  refine ⟨fun i => (g i).one,?_,fun i => (g i).pairs,fun i => (g i).rows⟩
  intro i
  change (width (a i):ℝ) ≤ _
  rw [show width (a i) = (a i).2.1.1.2.2 from (ok i).symm]
  exact (g i).size

theorem handles :
    Paid F (fun i => Restart.limited (a i))
      (fun i => (Contact.feed (a i),Contact.order (Restart.sent (a i)))) T := by
  have u := room ok g
  have q := fun i => (g i).size
  have c := Contact.paid_handles _ u q (fun i => (g i).span)
  exact (Contact.paid_feed _ u q).pair (c.congr (fun i => handles_eq (a i))).fst


end NR15.Firth
