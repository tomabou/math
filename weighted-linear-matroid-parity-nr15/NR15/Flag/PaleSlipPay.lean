import NR15.Flag.PaleSlipCost

/-! Tabulate just the visible positions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale.Slip
open NR53 NR15.Run NR15.Tier NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
    {X : Type} {t : X → Ticket F} {y : X → ArrayIn F}
    {i j : X → ℕ}


theorem fixed_item : Fixed F (fun x : ArrayIn F × ℕ => item x.1 x.2) := by
  let t := fun x : ArrayIn F × ℕ => x.1.1
  have b : Fixed F t := Fixed.var.fst.fst
  have c : Fixed F (fun x : ArrayIn F × ℕ => x.2) := Fixed.var.snd
  have n : Fixed F (fun x => step (t x) x.2) := by circuit
  have f : Fixed F (fun x => head (t x)) := by circuit
  have l : Fixed F (fun x => left (t x) x.2) := by circuit
  have r : Fixed F (fun x => right (t x) x.2) := by circuit
  have k : Fixed F (fun x => token (t x) x.2) := by circuit
  have q := n.dec (Fixed.num 1)
  have j := (Fixed.num 3).times c
  exact ((fixed_response Fixed.var.fst j).pair
    (((Probe.fixed_trialAt b.fst.fst q l f).pair (fixed_response Fixed.var.fst (j.inc (.num 1)))).pair
    ((Probe.fixed_trialAt b.fst.fst q r f).pair (fixed_response Fixed.var.fst (j.inc (.num 2)))))).pair
      ((l.pair (r.pair k)).pair ((fixed_wage b n f).pair ((fixed_wage b n l).pair (fixed_wage b n r))))

theorem paid_plan {a : ι → ArrayIn F} (u : Budget T)
    (c : ∀ i, ((a i).1.2.2.1:ℝ) ≤ T i) : Paid F a (plan ∘ a) T := by
  have b := Fixed.var (F:=F) (X:=ArrayIn F)
  have k : Fixed F (fun x : ArrayIn F => head x.1) := by circuit
  have q : Fixed F (fun x : ArrayIn F => firstDepth x.1) := by circuit
  have y : Fixed F (fun x : ArrayIn F => lastDepth x.1) := by circuit
  have l := b.fst.snd.snd.fst
  exact ((b.snd.fst.paid a u).pair ((l.paid a u).pair
    (l.payTab (show Fixed F (fun _ : ArrayIn F => blank F) by circuit)
      fixed_item a u c))).pair ((((fixed_wage b.fst y k).pair (fixed_wage b.fst q k)).pair
        b.snd.snd.snd).paid a u)

end NR15.Flag.Ordered.Pale.Slip

