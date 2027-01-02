import NR15.Jet.Trip
import NR15.Firth.Seal
import NR15.Press.Rank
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

abbrev liftIn (x : Attempt F c) := Renew.input (t₁ x) (s₁ x) (reply x)
abbrev front (x : Attempt F c) := (Digit.bare (ground x),(Renew.order (t₁ x) (s₁ x) (reply x)).2)
abbrev ticket (δ : ℝ) (x : Attempt F c) := Press.bill δ (block x) (G₁ x) (fund x)
abbrev checkIn (x : Attempt F c) := (liftIn x,block x,x.v.K)
abbrev fee (δ : ℝ) (x : Attempt F c) :=
  Firth.fee δ (fund x) (block x) (G₁ x) (Firth.amount (t₁ x) x.o)

variable (X : I → Attempt F c)
theorem gate :
    Paid F (fun i => (X i).input) (fun i => liftIn (X i)) (fun i => fund (X i)) := by
  have e := Paid.input (F:=F) (a:=fun i => (X i).input) (T:=fun i => fund (X i))
  have w := e.fst.snd.fst.snd.fst
  have g := Root.paid_apply (fun i => Nat.one_le_cast.mpr
    (show 1 ≤ fund (X i) from (high_pos _).trans ((high_le _).trans ((wide_total _).trans (buffer_N _)))))
    (fun i => Nat.cast_le.mpr (show (t₁ (X i)).pairs ≤ fund (X i) from by
      have := (width_floor (t₁ (X i))).trans (buffer_N _)
      unfold fund; omega)) w.fst.fst.fst.snd w.snd.fst.fst.fst e.snd.snd
  exact w.pair g

theorem enter (p : 0 < δ) :
    Paced F (fun i => liftIn (X i)) (fun i => front (X i))
      (fun i => ticket δ (X i)) (fun i => logFactor (fund (X i))) :=
  Press.pay_start p (fun i => Item.press (X i) p)

theorem opened (p : 0 < δ) :
    Paid F (fun i => checkIn (X i)) (fun i => Bay.Run.start (X i))
      (fun i => fee δ (X i)) :=
  Firth.pay_start p (fun i => Item.start (X i) p)


end NR15.Jet
