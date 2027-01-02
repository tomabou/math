import NR15.Flag.InspectCost
import NR15.Flag.InspectRuns
import NR15.Flag.InspectExit
import NR15.Flag.InspectControl

/-! End-to-end repricing, with the solver provided once for a field.
The batch can be invoked at different scales within one run. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Inspect
open NR53 NR53.Branched NR53.Phys NR53.Phys.Uncut NR53.Front
open NR53.Substitute.Pool NR53.Ordinary NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR53.Branched.Rescan.Renew
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {t : Digit.Stage F} {s : Digit.Frame F} {u : Mem Bool}
  {V : Selection t.pairs} {k n h : ℕ} {δ : ℝ}
  {solver : Sparse.Input F → Sparse.Stage F} {issuer : Issuer F}

open Restart Refill Timeline.Track
variable {Y : I → Digit.Stage F} {X : I → Digit.Frame F} {U : I → Mem Bool}
  {V₀ : ∀ i, Selection (Y i).pairs} {K H N Q : I → ℕ} {W : I → ℝ} {L : I → ℕ}

def input (t : Digit.Stage F) (s : Digit.Frame F) (u : Mem Bool) (k : ℕ) :=
  (t.record s,u,k)

structure Invoice (solver : Sparse.Input F → Sparse.Stage F)
    (t : Digit.Stage F) (s : Digit.Frame F) (u : Mem Bool) (k : ℕ)
    (δ w : ℝ) (l : ℕ) : Prop where
  time : Renew.time δ t s ≤ w
  before : Feed.PreFee (sheet t s) δ w
  batch : (setup t s u k).charge 6 ≤ w
  delay : (setup t s u k).delay ≤ l
  afterFee : Feed.PostFee (sheet t s) ((setup t s u k).done solver) δ w
  lookup : logFactor ((setup t s u k).done solver).2.2.1.1 ≤ l

theorem invoice {q : ℕ} (a : Allowed t s u k V) (d : 0 < δ) (r : t.rows ≤ h*h)
    (p : t.pairs+h*h ≤ n) (z : Renew.Small s (200*n)) (b : h ≤ q*q)
    (j : Issuer F) (g : Solves solver) :
    Invoice solver t s u k δ (price δ h n q k) (logFactor (200*n)) := by
  have x := a.incoming d r p z b
  have y := a.outgoing d r p z b j g
  exact ⟨le_max_of_le_left (a.ready.rate r p z b d),
    ⟨le_max_of_le_left x.width,le_max_of_le_left x.press,le_max_of_le_left x.tape⟩,
    le_max_of_le_right (a.charge r p),a.delay r p,
    ⟨le_max_of_le_left y.dispatch,le_max_of_le_left y.rebuild⟩,a.short_read r p j g⟩

local notation "P" => (fun i => input (Y i) (X i) (U i) (K i))
local notation "B" => (fun i => setup (Y i) (X i) (U i) (K i))
local notation "M" => (fun i => sheet (Y i) (X i))

theorem paced (j : Issuer F) (v : Wide.Service j δ (Wide.price δ 6) logFactor)
    (d : 0 < δ) (q : δ ≤ 1/2) (g : Solves solver)
    (a : ∀ i, Allowed (Y i) (X i) (U i) (K i) (V₀ i))
    (w : ∀ i, Invoice solver (Y i) (X i) (U i) (K i) δ (W i) (L i)) :
    Paced F P (fun i => Digit.bare (send solver (Y i) (X i) (U i) (K i))) W L := by
  have z := Paid.input (F:=F) (a:=P) (T:=W)
  have e := z.fst.pair z.fst.snd.fst.fst
  have r := fun i => (a i).ready
  have y := e.seq ((Renew.read_page d r).mono (fun i => (w i).time))
  have x := e.seq ((Renew.paid_maps d r).mono (fun i => (w i).time))
  have l := z.fst.snd.fst.fst
  have p := (y.pair (z.fst.snd.snd.fst.pair z.snd)).seq
    (paid_setup _ _ _ d (m:=M) (fun i => (r i).supported) (fun i => (w i).before))
  have h := fun i => (a i).permitted
  have b := (p.paced L).seq (((Raise.paced (a:=B) h v d q g).mono
    (fun i => (w i).batch)).cap (fun i => (w i).delay))
  have c := ((p.pair (l.fst.pair x)).paced L).seq
    (((paced_revise (a:=B) _ _ h v d q g).mono (fun i => (w i).batch)).cap
      (fun i => (w i).delay))
  have f := ((y.paced L).pair b).seq (paced_exit (m:=M) d (fun i => ((a i).posted j g).sound)
    (fun i => (w i).afterFee) (fun i => (w i).lookup))
  exact ((l.paced L).pair ((z.fst.snd.fst.snd.fst.paced L).pair f)).pair
    ((z.snd.fst.paced L).pair c)

theorem run (j : Issuer F) (v : Wide.Service j δ (Wide.price δ 6) logFactor)
    (d : 0 < δ) (q : δ ≤ 1/2) (g : Solves solver)
    (a : ∀ i, Allowed (Y i) (X i) (U i) (K i) (V₀ i))
    (r : ∀ i, (Y i).rows ≤ H i * H i) (p : ∀ i, (Y i).pairs+H i*H i ≤ N i)
    (z : ∀ i, Renew.Small (X i) (200*N i)) (b : ∀ i, H i ≤ Q i * Q i) :
    Paced F P (fun i => Digit.bare (send solver (Y i) (X i) (U i) (K i)))
      (fun i => price δ (H i) (N i) (Q i) (K i)) (fun i => logFactor (200*N i)) :=
  paced j v d q g a (fun i => invoice (a i) d (r i) (p i) (z i) (b i) j g)

end NR15.Flag.Inspect
