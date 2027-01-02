import NR15.Tier.VeFile
import NR15.Tier.VdIssue
import NR15.Tier.FoldPlanCost
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Mini
open NR53 NR53.Phys NR53.Skew NR53.Front Classical Matrix Finset
open NR53.Phys.Bands NR53.Phys.Bands.Level NR53.Phys.Bands.Level.Print
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  (n : I → ℕ) (x : I → Cabinet F) (p : ∀ t, Level.Sound (n t) (x t))

open Wire.Reader
open NR15.Tier.Fold

def blank (u : Cabinet F) : Image F := (slab (Print.file u),pointers (Print.file u),0,0)

theorem scrub (u : Cabinet F) : clean (Uncut.thin u) = Uncut.thin (clean u) := by
  refine Prod.ext rfl ?_
  funext i
  change tab (blankPile F) (width u) (fun j => prune (Uncut.thinPile (u.2 j))) i =
    Uncut.thinPile (tab (blankPile F) (width u) (fun j => prune (u.2 j)) i)
  by_cases h : i < width u
  · rw [tab_in _ _ h,tab_in _ _ h]
    unfold prune
    rw [show (Uncut.thinPile (u.2 i)).2.1 = (u.2 i).2.1 from rfl]
    split <;> rfl
  rw [tab_out _ _ (le_of_not_gt h),tab_out _ _ (le_of_not_gt h)]
  rfl

theorem ptr_same (z : Print.File F) : pointers (slab z) = pointers z := by
  have e : Wire.Reader.candidate (slab z) = Wire.Reader.candidate z := rfl
  have d : Wire.Reader.pick (slab z) = Wire.Reader.pick z := by
    funext i
    rw [Wire.Reader.pick,e]
    rfl
  unfold Wire.Reader.pointers
  rw [d]
  rfl

theorem time_same (z : Print.File F) : Wire.Reader.time (slab z) = Wire.Reader.time z := rfl

include p
theorem pay_shell :
    Paid F (fun t => Uncut.thin (x t)) (fun t => blank (x t))
      (fun t => intake (x t)) := by
  have b : Budget (fun t => intake (x t)) := fun _ => budget_intake _
  have r := (pay_file n x p).mono (U:=fun t => intake (x t)) (fun i => lookup_le _)
  have d := (pay_pointers.pull (fun t => slab (Print.file (x t)))).mono
    (U:=fun t => intake (x t)) (fun t => (time_same _).le.trans (read_le (p t)))
  have z := ((Fixed.lit (F:=F) 0).empty.empty).paid (fun t => Uncut.thin (x t)) b
  exact r.pair (((r.seq d).congr (fun _ => ptr_same _)).pair (z.pair z))

theorem pay_page (K : I → Grid F) :
    Paid F (fun t => (Uncut.thin (x t),K t)) (fun t => page (x t) (K t))
      (fun t => Level.rate (x t)) := by
  have z := Paid.input (F:=F) (a:=fun t => (Uncut.thin (x t),K t)) (T:=fun t => Level.rate (x t))
  have b := z.fst.seq (Fold.pay_book p)
  have c := b.seq (Wave.pay_time p)
  have q := c.seq (Wave.pay_queue p)
  have u := (b.pair q).seq (Wave.pay_schedule p)
  exact (b.pair (q.pair (c.snd.pair (u.pair z.snd)))).pair
    ((b.seq (Fold.pay_extras p)).pair (b.seq (Wave.pay_departures p)))

end NR15.Tier.Deal.Mini
