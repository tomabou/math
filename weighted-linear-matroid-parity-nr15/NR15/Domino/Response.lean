import NR15.Domino.Data
import NR15.Domino.Input
import NR15.Boat.Fare
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jet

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
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}
variable {B : I → Mem ℕ} {U : I → ℕ}


open NR15.Boat
theorem respond {y : I → Attempt F c} {v : I → Y} {s : I → Boat.Bundle F}
    {π : I → Aux.Table F} {H G : I → ℕ}
    (w : 0 < δ) (k : Paid F v (fun i => limited (Bay.entry (y i))) T)
    (l : Paid F v s T) (f : Paid F v π T)
    (r : ∀ i, Contact.Limits (Bay.entry (y i)) (π i) (H i) (G i))
    (b : ∀ i, Contact.toll δ (H i) (G i) (Bay.entry (y i)) (π i) ≤ T i)
    (p : ∀ i, Boat.Fare (s i).1.1 (s i).1.2 (π i) (T i)) :
    Paid F v (fun i => Bay.send (y i) (s i) (π i)) T := by
  have u := ((k.pair f).seq ((Contact.paid_out _ _ H G w
    (fun i => (r i).compact)).mono b)).fst.congr
      (fun i => Contact.limited_out (Bay.entry (y i)) (π i))
  exact Boat.paid_dispatch l u p


end NR15.Jet
