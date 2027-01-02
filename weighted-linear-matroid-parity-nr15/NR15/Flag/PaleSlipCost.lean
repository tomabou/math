import NR15.Flag.PaleSlip

/-! Constant-time random access to a filtered pale row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale.Slip
open NR53 NR15.Run NR15.Tier NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
    {X : Type} {t : X → Ticket F} {y : X → ArrayIn F}
    {i j : X → ℕ}


theorem fixed_query (b : Fixed F t) (r : Fixed F j) (a : Fixed F i) :
    Fixed F (fun x => query (t x) (j x) (i x)) := by
  have c : Fixed F (fun x => j x / 3) := by circuit
  have n : Fixed F (fun x => step (t x) (j x / 3) - 1) := by circuit
  have f : Fixed F (fun x => head (t x)) := by circuit
  have l : Fixed F (fun x => if j x % 3 = 1 then left (t x) (j x/3) else right (t x) (j x/3)) :=
    by circuit
  exact Fixed.by_test (t:=fun x => j x % 3 = 0) (by circuit)
    (Probe.fixed_trialAt b.fst.fst n a f) (Probe.fixed_pairAt b.fst.fst n a l)

theorem fixed_response (b : Fixed F y) (r : Fixed F j) :
    Fixed F (fun x => response (y x) (j x)) := by
  have c := fixed_query b.fst r (show Fixed F (fun x => head (y x).1) by circuit)
  exact (b.snd.snd.fst.get r).put b.snd.fst.snd c

theorem fixed_wage (b : Fixed F t) (r : Fixed F j) (a : Fixed F i) :
    Fixed F (fun x => wage (t x) (j x) (i x)) :=
  Slice.fixed_wage b.fst.fst.fst r a

end NR15.Flag.Ordered.Pale.Slip

