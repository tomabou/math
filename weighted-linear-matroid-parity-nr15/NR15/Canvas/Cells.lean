import NR15.Canvas.Access
import NR53.BranchesPaid
import NR53.SumTab
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canvas

open NR53 NR53.Nested NR53.Nested.Grove Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F}
variable {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ}

def reach (w : Grove) (h : ℕ) := #w.live+2*h
def fieldCost (w : Grove) (h i j : ℕ) : ℝ :=
  1 + if w.mask i j then (reach w h:ℝ) else 0
def rowCost (w : Grove) (h i : ℕ) : ℝ :=
  (w.width:ℝ)+1 + (#(w.area i):ℝ) * (reach w h:ℝ)

theorem field_min (w : Grove) (h i j : ℕ) : 1 ≤ fieldCost w h i j :=
  le_add_of_nonneg_right (by split <;> positivity)
theorem row_min (w : Grove) (h i : ℕ) : 1 ≤ rowCost w h i :=
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

theorem fields (w : Grove) (h i : ℕ) :
    ∑ j ∈ range w.width, fieldCost w h i j ≤ rowCost w h i := by
  simp only [fieldCost,rowCost,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,
    card_range,mul_one,area]
  gcongr <;> simp

variable {H : ι → ℕ}

theorem pay_cell (d : ∀ a, Short (z a).1 (H a)) (i j : ι → ℕ)
    (u : ∀ a, i a < (z a).1.count) :
    Paid F (fun a => ((placed (z a),i a),j a))
      (fun a => take (placed (z a)) (i a) (j a))
      (fun a => fieldCost (z a).1 (H a) (i a) (j a)) := by
  let X := (Panel F × ℕ) × ℕ
  have b : Budget (fun a => fieldCost (z a).1 (H a) (i a) (j a)) := fun a => field_min ..
  have f : Fixed F (fun x : X => x.1.1.1.1.1.mask x.1.2 x.2) := by circuit
  have e : Fixed F (fun x : X => aim x.1.1 x.1.2 x.2) := by circuit
  refine Paid.split b (f.paid _ b) ?_ ?_
  · let Y := {a // (z a).1.mask (i a) (j a) = true}
    have r := b.pull (Subtype.val : Y → ι)
    refine ((e.paid _ r).seq (pay_val _ r ?_)).congr ?_
    · intro a
      have g := cap (C:=(z a).2.1) (G:=(z a).2.2) (d a) (u a)
      dsimp [fieldCost]
      rw [ite_eq_left a.property]
      exact (Nat.cast_le.mpr g).trans (le_add_of_nonneg_left zero_le_one)
    · intro a
      exact (ite_eq_left a.property).symm
  · refine ((Fixed.lit 0).paid _ (b.pull Subtype.val)).congr ?_
    exact fun a => (ite_eq_right a.property).symm


end NR15.Canvas
