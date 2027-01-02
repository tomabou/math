import NR15.Jet.Trip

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

variable (q : ∀ i, Bay.Run (X i))
abbrev box (q : Bay.Run x) := (((wide₁ x,rank₁ x),labels x,q.out),q.whole.2.1,q.whole.2.2)

theorem loaded :
    Paced F (fun i => box (q i)) (fun i => (q i).base)
      (fun i => readPrice (X i)) (fun i => logFactor (fund (X i))) := by
  have s := fun i => (q i).trip.setup (j₀:=fund (X i)) (by have := (Bay.room (X i)).wide;omega)
    (Bay.room (X i)).rank
  exact Snow.pay_loaded (fun i => (s i).1) (fun i => (s i).2.1) (fun i => labels (X i))
    (fun i => (s i).2.2) (fun i => (q i).whole.2.1) (fun i => (q i).whole.2.2)

abbrev bills (a : Return δ k x) := ((a.q.book,a.q.k),a.q.base)
def settling (a : Return δ k x) : ℝ := Bar.charge (fund x) (block x) (2*a.q.len)

variable (A : ∀ i, Return δ k (X i))
theorem climb (p : 0 < δ) :
    Paid F (fun i => bills (A i)) (fun i => (A i).z) (fun i => (A i).T) :=
  (Flake.pay_rebuild (F:=F) p).paid (fun i => (A i).bill)

abbrev slipsIn (a : Return δ k x) := ((wide₁ x,a.z.1),a.q.out.1)
theorem board :
    Paid F (fun i => slipsIn (A i)) (fun i => (A i).board) (fun i => settling (A i)) :=
  Snow.settle (fun i => (A i).skin) (x:= fun i => (A i).q.out.1) (fun i => (A i).read)


end NR15.Jet
