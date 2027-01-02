import NR15.Tier.StudyStep

/-! Carry a real-pair covector through the terminal orientation.
New or old private addresses have zero test coefficient. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Matrix Finset Classical
open NR53.Branched NR53.Branched.Terminal NR15.Digit NR53.Phase
open NR15.Trace NR53.Phys.Bands NR53.Phys.Bands.Level
open SignedTerminal
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}

abbrev Params (F : Type) := (ℕ × ℕ) × Addr × Mem Bool × Chart.Marks F × Depot F × Mem F

def params (t : Stage F) (x : Digit.Frame F) (a : Mem F) : Params F :=
  ((t.x.pairs,t.pairs),addr x,x.1.1.1,x.2.2,depot x,a)
def pivotCell (y : Params F) (i : ℕ) :=
  let u := y.2.2.2.1 i
  if y.2.2.1 i then dualCell u else u
def entry (y : Params F) (l : ℕ) :=
  if l < 2*y.1.1 then
    let a := y.2.2.2.2.2
    let i := l/2
    Chart.run (dualCell (pivotCell y i)) (a (2*i)) (a (2*i+1)) (decide (l%2 ≠ 0))
  else 0
def request (y : Params F) : Ticket F :=
  (y.2.2.2.2.1,partner y.1.2 y.2.1,scatter 0 y.1.2 y.2.1 (entry y))
def extract (y : Params F) (m : Mem F) :=
  tab 0 (2*y.1.1) (fun i => m (index y.2.1 i))
def next (y : Params F) := extract y (passed (request y))

namespace Witness
variable (b : Witness t x) (a : Mem F)
abbrev seed := request (params t x a)
abbrev src := fetch b.n (seed (t:=t) (x:=x) a).2.2
abbrev small := src b a ∘ Report.keep b
abbrev labelAt := trial t.x.pairs (next (params t x a))

theorem entry_eq {U : Chart.Change F t.x.pairs} (v : Chart.Shows x.2.2 U) :
    b.small a = (change v (after t x)).cov (trial t.x.pairs a) := by
  funext i
  let j := Chart.up (extra t.a) i
  change scatter 0 t.pairs (addr x) (entry (params t x a)) (b.legs j).val = _
  refine (written b.env.names 0 (entry (params t x a)) j).trans ?_
  have w : order j < 2*t.x.pairs := by
    change 2*i.1.val + leg i.2 < _
    unfold leg;split <;> omega
  rw [entry,ite_eq_left (show order j < 2*(params t x a).1.1 from w),quotient,parity]
  change Chart.run (dualCell (pivotCell (params t x a) i.1.val))
    (a (2*i.1.val)) (a (2*i.1.val+1)) i.2 =
      Chart.run (dualCell (adjust (after t x) x.2.2 i.1))
      (trial t.x.pairs a (i.1,false)) (trial t.x.pairs a (i.1,true)) i.2
  simp [pivotCell,params,adjust,after,Input.decode,trial,leg] <;> rfl

theorem extra_zero (i : Fin (extra t.a)) (k : Bool) :
    b.src a (b.legs (Fin.natAdd t.x.pairs i,k)) = 0 := by
  let j := ((Fin.natAdd t.x.pairs i,k) : Chart.Axis t.pairs)
  change scatter 0 t.pairs (addr x) (entry (params t x a)) (b.legs j).val = 0
  refine (written b.env.names 0 (entry (params t x a)) j).trans ?_
  rw [entry,ite_eq_right]
  change ¬ 2*(t.x.pairs+i.val)+leg k < 2*t.x.pairs
  omega

include b in
theorem paid : Issued (seed (t:=t) (x:=x) a) := by
  obtain ⟨d⟩ := b.report
  exact issue d.exact (fun i => (b.q.filed.trace.depth i).below) (matched _)
    (partner_eq b.env.names) (b.cert.full.reader_ready b.cert.sums) _

namespace Report
variable {b} (d : b.Report)
include d

theorem advanced : labelAt (t:=t) (x:=x) a = d.shift.cov (b.small a) := by
  have u := passed_eq d.exact (fun i => (b.q.filed.trace.depth i).below) (matched _)
    (partner_eq b.env.names) d.model (seed (t:=t) (x:=x) a).2.2
  rw [small,d.column,← u]
  funext i
  change extract (params t x a) (passed (seed (t:=t) (x:=x) a)) (order i) = _
  rw [extract,tab_in _ _ (show order i < 2*(params t x a).1.1 by change order i < 2*t.x.pairs; unfold order leg;split <;> omega)]
  let j := Chart.up (extra t.a) i
  change passed _ (index (addr x) (order j)) = _
  rw [name_eq b.env.names j]
  rfl

end Report
end Witness
end NR15.Tier.Study
