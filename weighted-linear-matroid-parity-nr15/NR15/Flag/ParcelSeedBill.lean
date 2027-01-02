import NR15.Flag.ParcelSourceBill

/-! The second replay seeds the script interpreter on the
level just about to be processed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Parcel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Sight Echo
variable {δ : ℝ} {u : Bool}

variable {n i j k t b l : ℕ}

variable {a : ι → Source F} (pos : 0 < δ) (ok : ∀ i, Ready δ (a i))
    (pay : ∀ i, dueCost δ (a i).1.2.1 (a i).1.2.2.1 (a i).1.1.2 ≤ T i)

include pos ok pay

theorem paid_again (u : Bool) : Paid F a (fun i => Echo.reply (again (a i) u)) T := by
  have b := available pos pay
  have f : Fixed F (fun z : Source F => params z u) :=
    Fixed.var.fst.snd.fst.pair (Fixed.var.fst.snd.snd.fst.pair (Fixed.bit u))
  have v := f.paid a b
  have g : Fixed F (Echo.W) := by unfold Echo.W dim; circuit
  have z := ((paid_bankAt pos ok pay u).pair (v.thenFixed g b)).seq (paid_cut b
    (fun i => area_covers ((covers (p:=params (a i) u) pos).trans (afford pay i))))
  have t := Paid.input (F:=F) (a:=a) (T:=T)
  have p : Paid F a (fun i => again (a i) u) T :=
    (v.pair (t.fst.fst.pair z)).pair t.snd
  exact p.seq (paid_reply pos (fun i => ((ok i).2 u).2.1)
    (fun i => (included pos u).trans (afford pay i)))

theorem paid_seed (u : Bool) : Paid F a (fun i => prefill (trayAt (a i) u)) T := by
  have b := available pos pay
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have y := (Fixed.bit (F:=F) (X:=Source F) u).paid a b
  have p : Paid F a (fun i => trayAt (a i) u) T :=
    (x.fst.fst.pair y).pair ((x.fst.snd.fst.pair x.fst.snd.snd.snd).pair
      ((paid_bankAt pos ok pay u).pair (paid_again pos ok pay u)))
  exact p.seq (paid_prefill b (fun i => (Echo.charge (p:=params (a i) u)
    ((ok i).2 u).2.2).trans ((covers pos).trans (afford pay i))))

end NR15.Flag.Ordered.Bottom.Pass.Parcel
