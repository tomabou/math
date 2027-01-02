import NR15.Flag.Lane

/-! Constant-time decoding and admission tests. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lane
open NR53 NR15.Run Roster Finset
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t a b L : ℕ}


abbrev Address (F : Type) := Meta F × ℕ × ℕ × ℕ × ℕ
abbrev Request (F : Type) := Meta F × ℕ × ℕ × Mem F × F

def answer (x : Address F) :=
  event x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
def tap (x : Request F) :=
  ask x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

private theorem order_test (z : Meta F) (L i : ℕ) :
    decide (orderHit z L i) =
      (let j := slot z.1 i
       decide (z.1.2.2.1 i = j+1) && decide (j < count z) &&
       decide (L ≤ Ratio.height (count z) j) && decide (Ratio.height (count z) j < 2*L) &&
       !(decide (Ratio.edge (count z) j = 0) &&
         (decide (grade z j = z.2.2.1) || decide (grade z j = z.2.2.2.1)))) := by
  apply Bool.eq_iff_iff.mpr
  simp [orderHit,priced,Ratio.ready,Ratio.priced,and_assoc]

private theorem price_test (z : Meta F) (k i : ℕ) :
    decide (priceHit z k i) =
      (let j := which (count z) k
       decide (j < count z) && decide (Ratio.keyed (count z) j = k) &&
       decide (Ratio.edge (count z) j = 0) &&
       (decide (grade z j = z.2.2.1) || decide (grade z j = z.2.2.2.1)) &&
       decide (rate z.1 i = grade z j)) := by
  apply Bool.eq_iff_iff.mpr
  simp [priceHit,priced,Ratio.priced,and_assoc]

private theorem range_test (z : Meta F) (i : ℕ) :
    decide (rangeHit z i) =
      (decide (z.2.2.1 ≤ rate z.1 i) && decide (rate z.1 i ≤ z.2.2.2.2)) := by
  apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]; simp [rangeHit]

set_option maxHeartbeats 600000 in
theorem fixed_answer : Fixed F (answer (F:=F)) := by
  unfold answer
  simp only [event,orderEvent,pivotEvent,priceEvent,order_test,range_test,price_test]
  circuit

theorem fixed_tap : Fixed F (tap (F:=F)) := by circuit

end NR15.Flag.Lane
