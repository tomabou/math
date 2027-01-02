import NR15.Tier.ZgBuild
import NR15.Tier.ZdBatch
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ruler
open NR53 NR53.Branched NR53.Branched.Refill
variable {F : Type} [Field F] [DecidableEq F] {X S Y : Type} {ι : Type*}
  {T : ι → ℝ}


open NR15.Log NR53.Postorder.Split NR53.Repair.Actual
abbrev Spool (F : Type) := (Refill.File F × Fast.Ranges) × Mem Bool × ℕ

def feed (z : ((Spool F × ℕ) × Book F) × ℕ) (book : Book F) : Book F :=
  let x := z.1.1.1.1.1
  let vs := z.1.1.1.1.2
  let sel := z.1.1.1.2.1
  let k := z.1.1.2
  let i := z.2
  push (Fast.peak x (Contacts.Remap.Runs.tip vs.1 k)) i
    (term x vs sel k (blockSize vs.1 k) i) book

theorem feed_fixed : Fixed F (fun y : (((Spool F × ℕ) × Book F) × ℕ) × Book F => feed (F:=F) y.1 y.2) := by
  wireStep

theorem compact_paid (a : ι → Spool F) (t : Budget T)
    (b : ∀ i, ((a i).1.2.1.1:ℝ) * ((a i).2.2+1:ℝ) ≤ T i) :
    Paid F a (fun i => compact (a i).1.1 (a i).1.2 (a i).2.1 (a i).2.2) T := by
  let U := fun i => ((a i).2.2:ℝ)+1
  let n := fun i => (a i).1.2.1.1
  let s := fun i => make (a i).1.1 (a i).1.2 (a i).2.1 (a i).2.2
  have g : Budget U := by intro i;dsimp [U];linarith [Nat.cast_nonneg (α:=ℝ) (a i).2.2]
  apply Paid.loop (s:=s) (n:=n) t g 1 (by simpa [U,n] using b)
  · exact Paid.input.fst.snd.fst.fst
  · exact (show Fixed F (fun _ : Spool F => Log.empty F) by wireStep).paid _ t
  have h : Budget (fun j : Tick n => U j.1) := fun j => g j.1
  let x := fun j : Tick n => ((a j.1,j.2.val),s j.1 j.2.val)
  exact (show Fixed F (fun x : (Spool F × ℕ) × Book F => x.1.1.2.2) by wireStep).payScan
    Fixed.right feed_fixed x h (by intro i;dsimp [x,U];linarith)

end NR15.Ruler
