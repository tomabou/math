import NR15.Tier.VcTree
import NR15.Tier.SliceFront
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Mini
open NR53 NR53.Phys NR53.Skew NR53.Front Classical Matrix Finset
open NR53.Phys.Bands NR53.Phys.Bands.Level NR53.Phys.Bands.Level.Print
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  (n : I → ℕ) (x : I → Cabinet F) (p : ∀ t, Level.Sound (n t) (x t))


theorem memo_eq (u : Cabinet F) :
    memo (Uncut.thin u) (directory u) = slab (Print.file u) := by
  have q : Level.apart (Uncut.thin u) = Level.apart u := by
    funext i j d
    simp only [Level.apart,Fold.thin_depth,Fold.thin_label]
    rfl
  have a : participates (Uncut.thin u) = participates u := by
    funext y i k
    rw [participates,q]
    rfl
  simp only [Print.file,memo,slab,latest,lowSlot,a,Fold.thin_boundary,
    Fold.thin_depth,Fold.thin_width]
  rfl

include p
theorem pay_memo :
    Paid F (fun t => Fold.book (x t)) (fun t => memo (Uncut.thin (x t)) (directory (x t))) (fun t => rate (x t)) := by
  let a := fun t => Fold.book (x t)
  let m := fun t => width (x t)
  let l := fun t => (directory (x t)).1
  let X := Cabinet F × Index
  have g := Fixed.var (F:=F) (X:=X)
  have w := Fixed.var (F:=F) (X:=X × ℕ)
  have b : Budget (fun t => rate (x t)) := fun _ => rate_ge _
  have h : Budget (fun t => perAxis (x t)) := fun _ => per_pos _
  have u : Paid F a (fun t => (memo (Uncut.thin (x t)) (directory (x t))).2.2.2.1) (fun t => rate (x t)) := by
    let z := fun j : Tick m => (a j.1,j.2.val)
    have d := h.pull (fun j : Tick m => j.1)
    have q : ∀ j : Tick m, (l j.1:ℝ) ≤ perAxis (x j.1) := fun _ => record_per (p _)
    have ar := paid_low w.fst.fst w.fst.snd w.snd z d q
    have ac := paid_latest w.fst.fst w.fst.snd w.snd z d q (fun i => i.2.isLt) (fun _ => per_ge _)
    have aw := paid_lag w.fst.snd w.snd ((fixed_depth w.fst.fst w.snd).inc (.num 2)) z d q
    refine Paid.tabulate (n:=m) (f:=fun t i => (lowSlot (Uncut.thin (x t)) (directory (x t)) i,
        latest (Uncut.thin (x t)) (directory (x t)) i,
        lag (directory (x t)) i (depth (x t) i+2))) b h 1 ?_
      ((fixed_width g.fst).paid a b)
      (((Fixed.num 0).pair ((Fixed.num 0).pair (.num 0))).paid a b) (ar.pair (ac.pair aw))
    exact fun t => by rw [Nat.cast_one,one_mul];exact axis_part _
  have v : Paid F a (fun t => (memo (Uncut.thin (x t)) (directory (x t))).2.2.2.2) (fun t => rate (x t)) := by
    let z := fun j : Tick l => (a j.1,j.2.val)
    have d := h.pull (fun j : Tick l => j.1)
    have r := w.fst.snd.snd.get w.snd
    have aw := paid_lag w.fst.snd r.snd.snd.snd r.snd.snd.fst z d
      (fun j => record_per (p _))
    refine Paid.tabulate (n:=l) (f:=fun t e => lag (directory (x t)) (pivotOf (x t) e)
      (Level.endAt (x t) e)) b h 4 ?_ (g.snd.fst.paid a b) ((Fixed.num 0).paid a b) aw
    intro t
    simpa only [Nat.cast_ofNat] using record_part (p t)
  exact ((g.snd.fst.inc (.num 1)).paid a b).pair
    ((g.fst.paid a b).pair ((g.snd.paid a b).pair (u.pair v)))


theorem pay_file :
    Paid F (fun t => Uncut.thin (x t)) (fun t => slab (Print.file (x t)))
      (fun t => Level.rate (x t)) :=
  ((Fold.pay_book p).seq (pay_memo n x p)).congr (fun _ => memo_eq _)

end NR15.Tier.Deal.Mini
