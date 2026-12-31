import NR53.GroveMass
import NR53.GroveCost

/-! The total price of all enumerations and matrix products on a laminar family. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Nested
open Finset

namespace Grove
variable {w : Grove} {r t i j k m : ℕ}
variable {s : ℝ}

def bill (s : ℝ) (w : Grove) :=
  WideChoice.tariff s w.mass w.breadth * ((logFactor w.width:ℝ)+1)

def item (s : ℝ) (w : Grove) (t : ℕ) :=
  (w.piece t).fee s + ((w.count:ℝ)+1)

theorem mass_pos (w : Grove) : 0 < w.mass := by unfold mass;omega

theorem enough_item (s : ℝ) (w : Grove) (t : ℕ) : 1 ≤ w.item s t :=
  (Strip.enough_fee _ _).trans (le_add_of_nonneg_right (by positivity))

theorem raw_le (w : Grove) (hs : 2 ≤ s) : (w.mass:ℝ)*w.breadth ≤ w.bill s :=
  (WideChoice.cover w.mass_pos hs).trans
    (le_mul_of_one_le_right (WideChoice.nonneg ..) (by simp))

theorem overhead_le (w : Grove) (hs : 2 ≤ s) : w.overhead ≤ w.bill s := by
  refine le_trans ?_ (w.raw_le hs)
  unfold overhead
  gcongr
  · exact_mod_cast (by unfold mass;omega : w.count+1 ≤ w.mass)
  · exact_mod_cast (by unfold breadth;omega : w.width+w.count+1 ≤ w.breadth)

theorem charges (w : Grove) :
    (∑ t ∈ range w.roots.1, (w.piece t).load) ≤ (w.mass:ℝ)*w.breadth := by
  calc
    _ ≤ ∑ t ∈ range w.roots.1, ((w.piece t).len+1:ℝ)*w.breadth := by
      apply sum_le_sum
      intro t _
      rw [mul_comm,Strip.load]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast w.flat t) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast w.loads) (by positivity)

theorem Sound.products (g : w.Sound) (hs : 2 ≤ s) :
    (∑ t ∈ range w.roots.1, WideChoice.tariff s (w.piece t).d (w.piece t).size) ≤ w.bill s := by
  let b := WideChoice.unit s w.mass w.breadth
  calc
    _ ≤ ∑ t ∈ range w.roots.1, ((w.piece t).d:ℝ)*b := by
      apply sum_le_sum
      exact fun t _ => WideChoice.per_row hs (g.small t) (Nat.le_of_succ_le (w.flat t))
    _ ≤ w.mass * ((logFactor w.width:ℝ)+1) * b := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (WideChoice.unit_nonneg ..)
      exact_mod_cast g.degrees
    _ = w.bill s := by
      unfold b bill
      rw [mul_right_comm,WideChoice.times_unit hs]

theorem Sound.total (g : w.Sound) (hs : 2 ≤ s) :
    (∑ t ∈ range w.roots.1, w.item s t) ≤ 3*w.bill s := by
  simp only [item,Strip.fee,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have u : (w.roots.1:ℝ)*(w.count+1) ≤ w.overhead := by
    unfold overhead
    gcongr
    · exact (Nat.cast_le.mpr (w.roots_le)).trans (le_add_of_nonneg_right zero_le_one)
    · linarith [show (0:ℝ) ≤ w.width by positivity]
  linarith [w.charges,w.raw_le hs,w.overhead_le hs,g.products hs]

end Grove
end NR53.Nested
