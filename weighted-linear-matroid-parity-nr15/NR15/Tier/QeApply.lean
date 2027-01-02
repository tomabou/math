import NR15.Tier.QdTrials
import NR15.Tier.QcOutput
import NR15.Tier.MfRun
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Transmit
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset NR15.Log NR15.Ruler NR53.Phys.Uncut
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m l b r : ℕ} [NeZero n]
  {i j : Fin n} {x y : Fin n → F} {f g : Mem F}
  {A B G K D V₁ V₂ : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {z : Ledger F} {op : Sparse.Diagonal F} {X Y : Grid F}

open NR53.Branched NR53.Branched.Rescan.Renew.Raise NR53.Phys.Uncut.Timeline.Track
variable {domain : Review.Data F → Prop} {fees : Review.Data F → ℕ → ℝ}
  {a : ι → Batch F} {solver : Sparse.Input F → Sparse.Stage F}
  {s : Batch F} {j₀ : ι → Grid F × Grid F} {k₀ b₀ : ι → ℕ}

open NR53.Repair.Actual.Middle.Transit
variable {src : ι → Moves F} {R₀ : ι → ℕ} {X₀ : ι → Grid F}


def send (solver : Sparse.Input F → Sparse.Stage F)
    (s : Batch F) (src : Moves F) (R : ℕ) (Z : Grid F) :=
  trials s.width R (Review.hot_output solver s.run).2.2 (Review.woven src solver s.run) Z

variable (nn : ∀ D j, 0 ≤ fees D j)
  (iss : Issuer F) (hg : HotSolves solver) (q : Review.ComponentPaced solver domain fees)
  (o : ∀ i, domain (a i).run) (ok : ∀ i, Allowed (a i))
  (d : ∀ i, (src i).1.1 = (a i).width)

include nn iss hg q o ok d

theorem ready_paced : Paced F (fun i => (a i, src i))
    (fun i => Review.woven (src i) solver (a i).run)
    (fun i => (a i).hot_charge fees) (fun i => (a i).delay) := by
  have p := Paced.input (F:=F) (a:=fun i => (a i, src i))
    (T:=fun i => (a i).hot_charge fees) (Q:=fun i => (a i).delay)
  apply ((p.fst.thenPaid (hot_paid_run nn a)).pair p.snd).seq
  exact (Review.ComponentPaced.woven (src:=src) iss hg nn q o (fun i => (ok i).ready) d).mono
    (fun _ => le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem send_paced
    (h : ∀ i, Review.Shots (6*(a i).cap*(a i).width)
      (Review.woven (src i) solver (a i).run))
    (t : ∀ i, (a i).hot_charge fees ≤ T i)
    (c : ∀ i, trialsCost (a i).width (R₀ i) (a i).cap ≤ T i) :
    Paced F (fun i => ((a i, src i), R₀ i,X₀ i))
      (fun i => send solver (a i) (src i) (R₀ i) (X₀ i))
      T (fun i => (a i).delay) := by
  have e : Budget T := fun i => ((a i).hot_min nn).1.trans (t i)
  let b := fun i => ((a i,src i),R₀ i,X₀ i)
  have x := Paced.input (F:=F) (a:=b) (T:=T) (Q:=fun i => (a i).delay)
  have y := x.fst.seq ((ready_paced nn iss hg q o ok d).mono t)
  have w := x.fst.fst.seq ((hot_paced_run nn iss hg q o ok).mono t)
  have r := (x.fst.fst.fst.fst.fst.pair x.snd.fst).pair (w.snd.snd.pair (y.pair x.snd.snd))
  have p := Paid.input (F:=F) (T:=T) (a:=fun i =>
    (((a i).width,R₀ i),(Review.hot_output solver (a i).run).2.2,
      Review.woven (src i) solver (a i).run,X₀ i))
  exact r.thenPaid (paid_trials e p.fst.fst p.fst.snd p.snd.fst p.snd.snd.fst p.snd.snd.snd h c)

end NR15.Transmit

