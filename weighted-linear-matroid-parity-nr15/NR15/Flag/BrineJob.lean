import NR15.Flag.BrinePay
/-! The white-stage request is a public ticket with an empty
contact slot, the UID map, the probe table, and the trials. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Brine
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered NR15.Flag.Ordered.Pale NR15.Flag.Ordered.Bundle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Tier NR53.Phys.Bands

abbrev Request (F : Type) := Slip.ArrayIn F × Mem ℕ × Grid F × Mem F
def upper (t : Slip.Ticket F) := Slip.wage t (Slip.firstDepth t) (Slip.head t)
def ceiling (t : Slip.Ticket F) := upper t + upper t - Slip.low t
def input (x : Request F) : Data F := ((x.1.2.1.1,ceiling x.1.1),x.2.2.2)
def pass (x : Request F) : Ticket F :=
  ((Fold.fringe (Slip.shelf x.1.1),x.2.1,x.2.1 (Slip.head x.1.1)),input x,x.2.2.1)
def job (x : Request F) : Slip.ArrayIn F :=
  (x.1.1,x.1.2.1,table (pass x),x.1.2.2.2)
def trial (x : Request F) := coefficient (input x)
def capCost (x : Request F) := Tile.cells (pass x).1.1 (selected x.1.2.1.1)

theorem fixed_ceiling :
    Fixed F (fun x : Slip.Ticket F => ceiling x) := by
  have t := Fixed.var (X:=Slip.Ticket F) (F:=F)
  have e : Fixed F (Slip.head (F:=F)) := by circuit
  have a := Slip.fixed_wage t (show Fixed F Slip.firstDepth by circuit) e
  have b := Slip.fixed_wage t (show Fixed F Slip.lastDepth by circuit) e
  exact (a.plus a).minus b

theorem fixed_input : Fixed F (input (F:=F)) := by
  have k := Fixed.var (F:=F) (X:=Request F)
  exact (k.fst.snd.fst.fst.pair (k.fst.fst.seq fixed_ceiling)).pair k.snd.snd.snd

theorem fixed_pass : Fixed F (pass (F:=F)) := by
  have k := Fixed.var (F:=F) (X:=Request F)
  have p : Fixed F (fun x : Request F => Fold.fringe (Slip.shelf x.1.1)) := by circuit
  have q : Fixed F (fun x : Request F => Slip.head x.1.1) := by circuit
  exact (p.pair (k.snd.fst.pair (k.snd.fst.get q))).pair
    (fixed_input.pair k.snd.snd.fst)

variable {x : ι → Request F} (h₀ : Budget T)
    (e : ∀ i, (Bundle.count (x i).1.2.1.1:ℝ) ≤ T i)
    (v : ∀ i, (capCost (x i):ℝ) ≤ T i)
include h₀ e
theorem paid_trial : Paid F x (trial ∘ x) T :=
  (fixed_input.paid x h₀).seq (paid_coefficient (a:=input ∘ x) h₀ e)

include v in
theorem paid_job : Paid F x (job ∘ x) T := by
  have p := (Fixed.var (F:=F) (X:=Request F)).paid x h₀
  exact p.fst.fst.pair (p.fst.snd.fst.pair
    (((fixed_pass.paid x h₀).seq (paid_table (x:=pass ∘ x) h₀ e v)).pair p.fst.snd.snd.snd))

end NR15.Flag.Aux.Brine
