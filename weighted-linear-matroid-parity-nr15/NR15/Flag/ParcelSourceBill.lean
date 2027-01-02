import NR15.Flag.ParcelDelivery

/-! Charge the reusable schedule and both orientations of
the bank-building replay. -/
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

theorem budget (N R ℓ : ℕ) (pos : 0 < δ) : 1 ≤ dueCost δ N R ℓ :=
  (floor _ _).trans (le_add_of_nonneg_right (zero_le_one.trans (enough pos _ _ _)))

include pos pay
theorem available : Budget T := fun i => (budget _ _ _ pos).trans (pay i)
omit pos in
theorem afford (i : ι) :
    tax δ (a i).1.2.1 (a i).1.2.2.1 (a i).1.1.2 ≤ T i :=
  (le_add_of_nonneg_left (zero_le_one.trans (floor _ _))).trans (pay i)

include ok
theorem paid_arrange : Paid F a (build ∘ arrange ∘ a) T := by
  have f : Fixed F (arrange (F:=F)) := by unfold arrange; circuit
  exact (f.paid a (available pos pay)).seq ((paid_build (fun i => (ok i).1)).mono
    (fun i => (le_add_of_nonneg_right
      (zero_le_one.trans (enough pos _ _ _))).trans (pay i)))

theorem paid_bankAt (u : Bool) : Paid F a (fun i => bankAt (a i) u) T := by
  have f : Fixed F (fun z : Source F × Layout => (((z.1.1.1,z.2),params z.1 u,z.1.2) :
    Port F)) := by
    unfold params
    exact ((Fixed.var.fst.fst.fst.pair Fixed.var.snd).pair
      ((Fixed.var.fst.fst.snd.fst.pair (Fixed.var.fst.fst.snd.snd.fst.pair
        (Fixed.bit u))).pair Fixed.var.fst.snd))
  have b := (Paid.input.pair (paid_arrange pos ok pay)).thenFixed f (available pos pay)
  exact b.seq (paid_output pos (fun i => ((ok i).2 u).1)
    (fun i => (ok i).1.1) (fun i => afford pay i))

end NR15.Flag.Ordered.Bottom.Pass.Parcel
