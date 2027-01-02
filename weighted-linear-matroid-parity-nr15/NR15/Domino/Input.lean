import NR15.Domino.Range
import NR15.Cascade.Screen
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


theorem incoming_sheet (r : ∀ i, Fits (A i) (T i) (E i)) (w : 0 < δ) :
    Paid F (instanceIn X) (fun i => limited (Bay.entry (X i))) T :=
  ((gate X).mono (fun i => (r i).space)).seq
    ((Press.pay_page (fun i => Pier.Item.press (X i) w)).mono (fun i => (r i).pre))

theorem input_size (x : Attempt F c) :
    (Contact.feed (Bay.entry x)).1.1 = wide₀ x := by
  obtain ⟨_,_,_,_,b⟩ := Mast.ports (x.v.marked.permitted x.correct) x.valid.clean
  exact b.correct.src.size

theorem width_in (x : Attempt F c) : wide₀ x ≤ fund x :=
  le_trans (by change wide₀ x ≤ 13 * (wide₀ x + 1);omega) (Pier.Item.room x)


end NR15.Jet
