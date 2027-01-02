import NR53.Registry
import NR53.HistoryTop

/-! At the last root the forest can be closed, and every child of the terminal query has a live entry in the actual directory. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Stages Wedge
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} 
  {x x' : Packet F} {a : Desk F} {P : H → FamilyOut F (Fin n)} {i j : Fin n}
  {y : Drive F} {z : MapData F} {A : (startHubs R y).Resolution}
  {g : Guide A} {t : ℕ}
variable {v : Fin n → F} {r u : ℤ}
variable {f : Fin n → Prop} {m : Fin n → Fin n}
open Wedge.Recover
variable {p : ℕ} {Q : H → Tagged F (Fin n) (Fin p)}
  {bits : H → Set (Fin p)} {pay : Fin p → ℤ} {Z : Finset (Fin n)} {J : Finset (Fin p)}
open Packing Packing.Sample Packing.JourneyData Inspection
open scoped Classical
variable {l : Ledger F} {Y : H → Finset (Sample (Fin n))}

structure DirectoryAt (R : Hubs D H) [Fintype H] (y : Drive F) (f : Fin n → Prop)
    (Q : H → Tagged F (Fin n) (Fin p)) (l : Ledger F) : Prop where
  valid : ∃ Y : H → Finset (Sample (Fin n)),
    ∃ q : Model (small n y.1.1.1.2) (gather (others R f) Y),
      Entries q R (others R f) (side (small n y.1.1.1.2)) Q (evalAt n y.1.2)
        (paint n y) Y (fun j => l.2.1 (R.hub j).val) l.2.2 (takenPages l)
  star : ∀ j, Realizes (evalAt n y.1.2) (paint n y) (forget (Q j))
    (stars F (R.hub j) {i | R.ofAxis i = j})

end NR53.Front
