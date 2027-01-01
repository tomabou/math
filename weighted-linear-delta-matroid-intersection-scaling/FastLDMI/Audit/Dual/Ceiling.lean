import FastLDMI.Audit.Dual.Digit
import FastLDMI.Audit.Signed.Ruler

/-!
# The signed intermediates at a numeric boundary

The cutoff calculation is the existing charged Ruler.scale. Here its
inputs are bounded by the frame from the same digit. The zero test for a
gap can likewise use the difference of two bounded scalar subtotals.
-/

open Finset LDMI LDMI.Check
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Dispatch.Engine Signed

variable {I K X : Type} {t m : ℕ} {l : Limits}
    {E : Engine t m I K X} {x y u v : Node t m X} {a c : Clock}
    {P : Mask m} {d : Fin m → ℕ} {z : Zone} {w : Window} {r : Route m}

variable {b : I → ℤ}

theorem Frame.mark (h : Frame l E x) :
    Box (fun i => ((E.face x).marks i).z) ((base l.rounds : ℤ) + l.rounds) := by
  intro i
  have e := abs_le.mp (h.marks i)
  change |(E.snap x).z i| ≤ _
  exact abs_le.mpr (by constructor <;> omega)

theorem Frame.live_sum (h : Frame l E x) (u : Finset (Fin t)) :
    |total (E.snap x).dual u| ≤ (t : ℤ) * l.top := by
  have e := h.safe.cells
  have le : (u.card : ℤ) ≤ t := by exact_mod_cast (by simpa using card_le_univ u : u.card ≤ t)
  have pos : 0 ≤ l.top := (Int.natCast_nonneg l.dual).trans l.top_ge
  have a := sum_le_sum (s:=u) (f:=fun _ => -l.top) (g:=(E.snap x).dual)
    (fun i _ => (abs_le.mp (e i)).1)
  have c := sum_le_sum (s:=u) (f:=(E.snap x).dual) (g:=fun _ => l.top)
    (fun i _ => (abs_le.mp (e i)).2)
  rw [sum_const,nsmul_eq_mul,mul_neg] at a
  rw [sum_const,nsmul_eq_mul] at c
  exact (abs_le.mpr ⟨a,c⟩).trans (mul_le_mul_of_nonneg_right le pos)

variable [Fintype I]

theorem Frame.gap (h : Frame l E x) (budget : DataBound l b)
    (u : Finset (Fin t)) (f : Finset I) :
    |(E.face x).chart.gap u f| ≤ l.mass + (t : ℤ) * l.top :=
  (abs_sub _ _).trans (add_le_add (h.fee_sum budget f) (h.live_sum u))

open Gliding.Ruler

theorem Frame.threshold [DecidableEq I] (h : Frame l E x) (budget : DataBound l b)
    (ai : Axis I) (at₀ : Axis (Fin t)) :
    let r := scale ai at₀ b (E.face x).marks (E.snap x).dual
    r.value = ceiling b (E.face x).marks (E.snap x).dual ∧
      r.cost ≤ 40*(ai.len+at₀.len+1) ∧
      (r.value : ℤ) ≤ ai.len*l.unit + at₀.len*l.top + 1 := by
  obtain ⟨e,k,w⟩ := Signed.threshold ai at₀ budget.weight h.mark h.safe.cells
  refine ⟨e,k,?_⟩
  simpa only [Limits.unit,add_assoc] using w

end FastLDMI.Audit.Dual
