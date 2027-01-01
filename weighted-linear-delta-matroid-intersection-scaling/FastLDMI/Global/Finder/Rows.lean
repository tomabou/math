import FastLDMI.Global.Finder.Single
import FastLDMI.Global.Finder.Coordinates

/-! # Physical representatives of shadow labels at the current prices -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

namespace Shadow
open Heavy
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {k h p i j : V} {s : Slots V} {B : Matrix V V K} {f : V → K}
    {q r : V → ℤ} {a l : ℤ} {n b γ L : ℕ} {v : Axis V}
    {E X A D T : Matrix V V K} {φ η : V → K} {t : V → ℤ}
    {u : Record V K} {m : Heavy.Machine V K}

/-- E changes ordinary rows at prices q into shadow rows at prices r.
X is the induced matrix on the graded pieces. -/
structure Rows (r q : V → ℤ) (E X : Matrix V V K) : Prop where
  order : Respects (-r) (-q) E
  leading : lead (-r) (-q) E = X

namespace Rows
variable (e : Rows r q E X)
include e

theorem below (n : E i j ≠ 0) : q j ≤ r i := neg_le_neg_iff.mp (e.order n)

theorem at_grade (z : r i = q j) : E i j = X i j := by
  rw [← e.leading,lead_apply]
  simp [z]

theorem same (n : X i j ≠ 0) : r i = q j := by
  rw [← e.leading] at n
  simpa using (lead_weight n)

theorem sequence (d : Rows t r D T) : Rows t q (D*E) (T*X) :=
  ⟨d.order.mul e.order,by rw [Respects.lead_mul d.order e.order,d.leading,e.leading]⟩

theorem table (z : Respects (-q) q A) :
    tight r (gram E A) = gram X (tight q A) := by
  have w : Respects q r Eᵀ := by simpa using e.order.transpose
  have y : lead q r Eᵀ = Xᵀ := by simpa [e.leading] using lead_transpose (-r) (-q) E
  rw [gram_eq,gram_eq,tight,Respects.lead_mul e.order (z.mul w),Respects.lead_mul z w,e.leading,y,tight]

theorem dot {a : ℤ} (p : ∀ j, φ j ≠ 0 → a ≤ q j)
    (n : E i ⬝ᵥ φ ≠ 0) : a ≤ r i := by
  obtain ⟨j,_,w⟩ := exists_ne_zero_of_sum_ne_zero n
  exact (p j (right_ne_zero_of_mul w)).trans (e.below (left_ne_zero_of_mul w))

theorem read_at (o : Ready q k φ) (z : r i = q k) :
    E i ⬝ᵥ φ = X i ⬝ᵥ exactRow q k φ := by
  refine sum_congr rfl fun j _ => ?_
  rw [exactRow]; split
  · rename_i w; rw [e.at_grade (z.trans w)]
  rename_i w
  rw [mul_zero]
  by_contra n
  exact w (le_antisymm (o.downward _ (right_ne_zero_of_mul n))
    ((e.below (left_ne_zero_of_mul n)).trans_eq z))

end Rows

end Shadow

end
end FastLDMI.Global.Finder
