import NR15.Flag.Summit

/-! Cost of the rectangular output table and the rank data. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Summit
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Course Sight Vault Atlas Echo
variable {δ : ℝ} {u : Bool}

variable {i j k h l t : ℕ}



variable {a : ι → Pack F} (pos : 0 < δ) (w : ∀ i, Fits δ (a i) (T i))

include w
theorem paid_book : Paid F a (book ∘ a) T :=
  ((show Fixed F (fun z : Pack F => read z) by circuit).paid a (fun i => (w i).1)).seq
    (Vault.paid_deliver (fun i => (w i).2.1))

include pos in
theorem paid_rows : Paid F a (fun i => (Atlas.joined (all (a i)),Atlas.trial (all (a i)))) T := by
  have b : Budget T := fun i => (w i).1
  have ok := fun i => (w i).2.2.1
  have u := fun i => (w i).2.2.2.1
  have k : Fixed F (fun z : Pack F => all z) := by circuit
  have h := k.paid a b
  have q := h.seq (Atlas.paid_pairs pos b ok u)
  have y := h.seq (Atlas.paid_single pos b ok u)
  have o := Paid.input (F:=F) (a:=a) (T:=T)
  refine (((o.snd.fst.pair o.snd.snd.fst).pair q).seq
    (Atlas.paid_square b (fun i => (w i).2.2.2.2.1))).pair ?_
  exact (y.pair o.snd.snd.fst).seq ((show Fixed F (fun a : Grid F × ℕ => a.1 a.2)
    by circuit).paid _ b)

theorem paid_ids : Paid F a (fun i => (Palette.series (a i).2.1,ink (a i),boss (a i))) T := by
  have b : Budget T := fun i => (w i).1
  have h := fun i => (Atlas.area_bounds (w i).2.2.2.2.1).1
  have o := Paid.input (F:=F) (a:=a) (T:=T)
  have f : Fixed F (fun z : Pack F × ℕ => decide (z.2 < z.1.2.2.1)) := by circuit
  exact (o.snd.fst.seq (Atlas.paid_series b h)).pair
    ((Fixed.var.snd.fst.payTab (Fixed.bit false) f a b h).pair
      ((show Fixed F (fun a : Pack F => boss a) by circuit).paid a b))

include pos
theorem paid_panel : Paid F a (panel ∘ a) T := by
  have b : Budget T := fun i => (w i).1
  have u := paid_book w
  have t := (show Fixed F (fun z : Pack F => trial z) by circuit).paid a b
  have l := (Fixed.num (F:=F) (X:=Pack F) 0).paid a b
  exact (paid_rows pos w).pair ((paid_ids w).pair
    ((u.fst.pair (u.snd.fst.pair t)).pair l))

theorem paid_output : Paid F a (output ∘ a) T := by
  have u := (paid_panel pos w).seq (Panel.pay_code (fun i => (w i).2.2.2.2.2))
  exact u.fst.pair (u.snd.pair (paid_book w).snd.snd)

end NR15.Flag.Ordered.Bottom.Pass.Summit
