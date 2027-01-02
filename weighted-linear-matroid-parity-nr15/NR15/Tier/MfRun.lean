import NR15.Tier.LhBatch
import NR15.Tier.MePaid
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Transmit
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset NR15.Log NR15.Ruler NR53.Phys.Uncut
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m l b r d : ℕ} [NeZero n]
  {i j : Fin n} {x y : Fin n → F} {f g : Mem F}
  {A B G K D V₁ V₂ : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {z : Ledger F} {op : Sparse.Diagonal F} {X Y : Grid F}

open NR53.Branched NR53.Branched.Rescan.Renew.Raise NR53.Phys.Uncut.Timeline.Track
variable {domain : Review.Data F → Prop} {fees : Review.Data F → ℕ → ℝ}
  {a : ι → Batch F} {solver : Sparse.Input F → Sparse.Stage F}
  {s : Batch F} {j₀ : ι → Grid F × Grid F} {k₀ b₀ : ι → ℕ}


def move (solver : Sparse.Input F → Sparse.Stage F) (s : Batch F) (U : Grid F × Grid F) :=
  revise s.rows s.width (Review.hot_output solver s.run).2.2 (Review.archiveAll solver s.run) U

variable (nn : ∀ D j, 0 ≤ fees D j)
  (iss : Issuer F) (hg : HotSolves solver) (q : Review.ComponentPaced solver domain fees)
  (o : ∀ i, domain (a i).run) (ok : ∀ i, Allowed (a i))

include nn iss hg q o ok

theorem move_paced
    (h : ∀ i, Review.Sizes (b₀ i * k₀ i) ((a i).cap * k₀ i)
      (Review.archiveAll solver (a i).run))
    (t : ∀ i, (a i).hot_charge fees ≤ T i)
    (c : ∀ i, charge (a i).width (a i).rows (a i).cap (b₀ i) (k₀ i) ≤ T i) :
    Paced F (fun i => (a i,j₀ i)) (fun i => move solver (a i) (j₀ i))
      T (fun i => (a i).delay) := by
  have e : Budget T := fun i => ((a i).hot_min nn).1.trans (t i)
  let b := fun i => (a i,j₀ i)
  have x := Paced.input (F:=F) (a:=b) (T:=T) (Q:=fun i => (a i).delay)
  have y := x.fst.seq ((hot_paced_archive nn iss hg q o ok).mono t)
  have w := x.fst.seq ((hot_paced_run nn iss hg q o ok).mono t)
  have r := (x.fst.fst.fst.pair w.snd.snd).pair (y.pair x.snd)
  have p := Paid.input (F:=F) (T:=T) (a:=fun i =>
    (((a i).1.1,(Review.hot_output solver (a i).run).2.2),
      Review.archiveAll solver (a i).run,j₀ i))
  exact r.thenPaid (pay_revise e p.fst.fst.fst p.fst.fst.snd p.fst.snd p.snd.fst p.snd.snd h c)

end NR15.Transmit
