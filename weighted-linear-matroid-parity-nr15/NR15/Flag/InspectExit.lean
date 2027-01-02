import NR15.Flag.Inspect

/-! A projection of repricing onto the bare physical interface, including
the new two-axis coefficients. -/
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


variable {m : I → Sheet F} {b : I → Raise.Done F} {T : I → ℝ} {Q : I → ℕ}


open Feed Contacts.Remap
theorem paced_exit (d : 0 < δ) (g : ∀ i, PostOK (m i) (b i))
    (f : ∀ i, PostFee (m i) (b i) δ (T i))
    (l : ∀ i, logFactor (b i).2.2.1.1 ≤ Q i) :
    Paced F (fun i => (limited (m i),b i))
      (fun i => reduced (result (m i) (b i)).1) T Q := by
  have r := paced_station (m:=fun i => limited (m i)) (b:=b) (T:=T) d g (fun i => ⟨(f i).dispatch,(f i).rebuild⟩) l
  have u := Fast.Frozen.thin_towers (fun i => Fast.parts (hand (m i) (b i)))
    (fun i => (g i).good)
  have towers := r.snd.fst.seq ((u.cap l).mono (fun i => (Fast.time_le
    (profile (m i) (b i))).trans ((Runs.Short.tape_room _ _).2.1.trans ((f i).tape d))))
  have y := r.fst.fst.fst
  have w := Fixed.var (F:=F) (X:=Front.Data F)
  have x := y.fst.fst.thenPaid ((Fast.Frozen.fixed_thin w).paid _ (fun i => (f i).min d))
  exact (((x.pair y.fst.snd).pair y.snd).pair towers).pair r.fst.snd

end NR15.Flag.Inspect
