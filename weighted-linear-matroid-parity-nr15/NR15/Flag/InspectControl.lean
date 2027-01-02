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


theorem paid_layout_from {X : Type} {a : I → X}
    (r : ∀ i, Feed.PreFee (m i) δ (T i))
    (x : Paid F a (fun i => Feed.pressWidth (m i)) T)
    (p : Paid F a (fun i => (press (m i),clips (m i),exceptions (m i))) T) :
    Paid F a (fun i => (press (m i),Forest.spansOf (m i).2.2.1.2.1 (Feed.job (m i)))) T := by
  have w : Budget T := fun i => (r i).min
  have u := x.pair p.fst.snd
  have v := u.seq (Observed.paid_layout w
    (fun i => (le_add_of_nonneg_right zero_le_one).trans (r i).width)
    (fun i => (press (m i)).2))
  exact p.fst.pair ((v.pair p.snd).seq ((Fast.paid_spans _).mono (fun i => (r i).tape)))

theorem dispatch_read (a : Sheet F) :
    (along a).1.2 = press a ∧ (along a).2 = clips a := ⟨rfl,rfl⟩

theorem width_limited (a : Sheet F) :
    Feed.pressWidth (limited a) = Feed.pressWidth a := by
  unfold Feed.pressWidth Feed.job
  rw [control_normal]

theorem paid_layout (d : 0 < δ) (g : ∀ i, Supported (m i))
    (r : ∀ i, Feed.PreFee (m i) δ (T i)) :
    Paid F (fun i => limited (m i))
      (fun i => (press (m i),Forest.spansOf (m i).2.2.1.2.1 (Feed.job (m i)))) T := by
  have w : Budget T := fun i => (r i).min
  have p := (control_full d m (fun i => (g i).ready) (fun i => (g i).runs)).mono
    (fun i => (r i).press)
  refine paid_layout_from r ?_ ?_
  · exact (Feed.fixed_pressWidth.paid (fun i => limited (m i)) w).congr (fun _ => width_limited _)
  have p₁ := p.fst.fst.snd.congr (fun i => (dispatch_read (m i)).1)
  have p₂ := p.fst.snd.congr (fun i => (dispatch_read (m i)).2)
  exact p₁.pair (p₂.pair p.snd)

theorem paid_setup (old next : I → Mem Bool) (k : I → ℕ) (d : 0 < δ)
    (g : ∀ i, Supported (m i)) (r : ∀ i, Feed.PreFee (m i) δ (T i)) :
    Paid F (fun i => (limited (m i),old i,next i,k i))
      (fun i => Feed.supply (m i) (old i) (next i) (k i)) T := by
  have z := Paid.input (F:=F) (a:=fun i => (limited (m i),old i,next i,k i)) (T:=T)
  have p := z.fst.seq (paid_layout d g r)
  have h := z.fst.fst.fst.fst.fst
  have a := (z.fst.snd.fst.fst.snd.snd.pair h.fst.snd).pair (z.fst.snd.fst.fst.fst.pair z.snd.snd.snd)
  have u := z.fst.snd.fst.snd.fst.pair (z.snd.fst.pair (z.snd.snd.fst.pair p.fst.fst.snd))
  exact a.pair ((u.pair h.snd.fst).pair (p.fst.fst.fst.pair (p.fst.snd.pair p.snd)))

end NR15.Flag.Inspect
