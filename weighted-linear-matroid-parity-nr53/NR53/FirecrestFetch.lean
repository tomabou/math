import NR53.FirecrestBook
import NR53.BookFixed

/-! Build the test strip, find the shortest augmentation once and write the variable slots in the physical deck. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Book
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
variable {a : Argument F} {r : Panel.Reply} {P : Page F}
open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins
variable {U H : Type} {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ}
  {b : Bool}
variable {d : Fan (Fin (size a)) (Fin (input a).count) (Fin (input a).h)}
  {f : Fin (input a).p × Bool → Fin (size a)}
  {ι : Fin (input a).p ⊕ Fin (input a).h → Fin (size a)}
variable {i j : Axis a}
variable [Fintype U] {G : R.Resolution} {k : H}
    {pin : Fin (size a)} {w g : ℤ}
    {A : Form F (Fin (size a) → F)} {v : Fin (size a) → F}
    {Q : H → Tagged F (Fin (size a)) (Fin (count a))}

def shortBill (a : Argument F) : ℝ :=
  ((size a+(sheet a).1:ℕ):ℝ) + (heavy a).fullRate

theorem shortSpace (a : Argument F) : Space a (shortBill a) := by
  have w : 0 < (heavy a).fullRows := Nat.succ_pos _
  have l : (heavy a).fullWidth ≤ (heavy a).fullRate := by
    have p : 0 < 81*(heavy a).fullRows := by positivity
    have z := Nat.le_mul_of_pos_left (heavy a).fullWidth p
    rw [mul_assoc] at z
    exact z.trans (Nat.le_mul_of_pos_right _ (logFactor_pos _))
  change (input a).c+(input a).a+1+(input a).d+(input a).b ≤ _ at l
  unfold shortBill
  constructor <;> norm_cast <;> omega

theorem short_paid (u : J → Argument F) (s : ∀ i, Heavy.FullSize (heavy (u i))) :
    Paid F u (shortData ∘ u) (shortBill ∘ u) := by
  have a := paid_heavy u (fun i => shortSpace (u i))
  have r := (Heavy.fullPaid _ s).mono (U:=shortBill ∘ u)
    (fun i => le_add_of_nonneg_left (Nat.cast_nonneg _))
  exact (Paid.input.pair (a.seq r)).seq
    (paid_data u (fun i => shortSpace (u i)) (fun i => (heavy (u i)).base.answer))

end NR53.Recovery.Book
