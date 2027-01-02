import NR15.Jet.Trip
import NR15.Run.Compile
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

abbrev parts (x : Attempt F c) :=
  (((t₁ x).rows,(t₁ x).pairs),x.v.j,(Nat.sqrt (t₁ x).rows,rank₁ x))

abbrev draw (u : (ℕ × ℕ) × ℕ × ℕ × ℕ) : Mouth.Scale × ℕ :=
  let w := 1048576*(u.1.2 + u.1.1 + 1)
  let r := 1048576*(u.1.1 + 1)
  let b := u.2.2.1 + 1 + (u.2.1+1)
  (((w,r),u.2.2.2,2*w*b),min (16*b) r)

theorem draw_fixed : Fixed F draw := by unfold draw; circuit

theorem hear : Fixed F (fun u : Flag.Aux.Epoch.Size => 64*u.2.2) := by circuit
theorem enlarge : Fixed F (fun u : ℕ => 6*u) := by circuit

theorem shape :
    Paid F (fun i => parts (X i)) (fun i => (scale₁ (X i),limit (X i)))
      (fun i => (fund (X i):ℝ)) :=
  draw_fixed.paid _ (fun i => Nat.one_le_cast.mpr
    ((high_pos _).trans ((high_le _).trans ((wide_total _).trans (buffer_N _)))))


end NR15.Jet
