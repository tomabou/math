import NR15.Tier.StudyFresh
import NR53.WideLabCarry

/-! Use the ordinary full physical packet directly in the same
numerical kernels as the projected stationary reconstruction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chart
open NR53 Matrix Finset Skew NR53.Branched
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p h n m : ℕ} {A : Mat F r p}
  {J K V : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {B C : Matrix (Fin n) (Fin n) F} {D : Matrix (Fin m) (Fin m) F}

open Phys Front Restart

variable [DecidableEq F] {ι : Type*} {W : ι → ℝ}
theorem paid_whole (a : ι → Sheet F) (D : ι → Marks F)
    (g : ∀ i, runsReady (a i).1)
    (o : ∀ i, openTime (a i) ≤ W i)
    (p : ∀ i, ((a i).2.1.1.1:ℝ) ≤ W i) :
    Paid F (fun i => (a i,D i)) (fun i => renew (a i) (D i)) W := by
  let N := fun i => (a i).1.1.1.1.1.1
  let Q := fun i => Reduce.pack (N i) (initialArchive (a i).1)
  let P := fun i => (a i).2.2.2
  have b := fun i => open_bounds (a i)
  have u : Budget W := fun i => (b i).1.trans (o i)
  have y := Paid.input (F:=F) (a:=fun i => (a i,D i)) (T:=W)
  have r := y.fst.fst.seq ((compacted_paid (fun i => (a i).1) g).mono
    (fun i => (b i).2.1.trans (o i)))
  have d := y.fst.fst.fst.fst.fst.fst.fst
  have s := Reduce.Peel.paid_projection N Q P u
    (fun i => (Nat.cast_le.mpr (ticket_pack _)).trans ((b i).2.2.1.trans (o i)))
  have k := (d.pair (r.pair y.fst.snd.snd.snd)).seq s
  have z := y.fst.snd.fst
  have feed := z.fst.fst.pair (z.snd.fst.pair (z.snd.snd.fst.fst.pair (k.snd.fst.pair y.snd)))
  exact feed.seq (paid_adjusted _ u p)

end NR15.Chart
namespace NR53.Branched.Restart
open Finset Phys Phys.Uncut Front Refill
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}

theorem whole_seed (h : 0 < δ) (a : I → Sheet F) (g : ∀ i, Supported (a i)) :
    Paid F (fun i => a i) (fun i => Wide.seed (a i))
      (fun i => afterTime δ (a i)) := by
  have k := fun i => (g i).ready
  have p := paid_handed h a k (fun i => (g i).runs) (fun i => (g i).valid)
  have b : Paid F (fun i => a i) (fun i => directory (a i))
      (fun i => afterTime δ (a i)) :=
    p.seq ((Fast.paid_ready (fun i => component (a i))).mono
      (fun i => tape_room_after h (k i).1))
  exact b.seq ((Fast.Frozen.pay_projected _).mono (fun i =>
    (Fast.time_le (component (a i))).trans
      ((Contacts.Remap.Runs.Short.tape_room _ _).2.1.trans (tape_room_after h (k i).1))))
end NR53.Branched.Restart

