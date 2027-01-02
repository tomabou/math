import NR15.Bay.Return
import NR15.Dues.Main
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

open NR15.Flag.Aux
theorem give (x : Attempt F c) (h : 0 ≤ δ) (p : 4352 ≤ k) :
    Nonempty (Return δ k x) := by
  obtain ⟨q⟩ := active x
  have i := (sized (t₁ x)).cost h k
  obtain ⟨b,z,T,r,s,w,c₀,e,d⟩ := Regrade.simulate q.trip h q.shape q.window.1 q.window.2
    (le_trans zero_le_one i) (Dues.exp (t₁ x) h x.room p)
  exact ⟨⟨q,b,z,T,r,s,w,c₀,e,d⟩⟩


end NR15.Bay
