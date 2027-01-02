import NR15.Bay.Give
import NR15.Ice.Pay
import NR15.Ice.Batch
import NR15.Veil.Basic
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
abbrev lead (x : Attempt F c) : Descent.Opening F :=
  (((scale₁ x,mask x),limit x),Uncut.thin (field x))
abbrev bill (q : Bay.Run x) : ℝ := Descent.expense q.z.source
abbrev run (q : Bay.Run x) : Descent.Record F := (Veil.panel q.y,q.k,q.book)

theorem descent (q : ∀ i, Bay.Run (X i)) :
    Paid F (fun i => lead (X i)) (fun i => run (q i)) (fun i => bill (q i)) :=
  Descent.pay_openRun.paid (fun i => Veil.run (v:=((scale₁ (X i),mask (X i)),limit (X i)))
    (z:=field (X i)) (r:=((q i).y,(q i).k,(q i).book)) (q i).trip.script)

abbrev short (q : Bay.Run x) := Shoal.floor (rank₁ x) (Veil.panel q.y)
abbrev raw (q : Bay.Run x) := (short q,matrix x)
abbrev first (q : Bay.Run x) := (((wide₁ x,rank₁ x),(t₁ x).pairs,block x),
  (poi x,axis x,alloc x),raw q)
def readPrice (x : Attempt F c) : ℝ := Bar.charge (fund x) (block x) 0

theorem batch_paid (q : ∀ i, Bay.Run (X i)) :
    Paid F (fun i => first (q i)) (fun i => (q i).group) (fun i => readPrice (X i)) :=
  Ice.batch_run (fun i => Veil.match_floor (q i).y (rank₁ (X i))) (fun i => (q i).read)
    (fun i => (t₁ (X i)).pairs) (fun i => block (X i)) (fun i => poi (X i))
    (fun i => axis (X i)) (fun i => alloc (X i))

abbrev post (q : Bay.Run x) :=
  (((q.group,mask x),Bay.Run.panel x,raw q),Bay.Run.start x,limit x,q.y.2.2)
def fare (δ : ℝ) (q : Bay.Run x) :=
  Transmit.duration δ Review.Data.boundFee q.group (fund x) (Bay.Run.panel x)
    (reach₁ x) (fund x) x.count (limit x)

theorem whole_paid (q : ∀ i, Bay.Run (X i)) (p : 0 < δ) :
    Paced F (fun i => post (q i)) (fun i => (q i).whole)
      (fun i => fare δ (q i)) (fun i => (q i).group.delay) :=
  Ice.whole_paced Review.Data.boundFee_nonneg (printer F) (hot_solves F)
    (Review.service (printer F) (hot_solves F)) (fun i => (q i).trip.floor.smooth.gentle)
    (fun i => (q i).pass) (fun i => Veil.match_floor (q i).y (rank₁ (X i))) p
    (fun i => Bay.Run.start (X i)) (fun i => limit (X i)) (fun i => (q i).y.2.2)

end NR15.Jet
