import GMP.Near.Scale.Mask

/-!
# A common allowance for every numerical epoch

The factor b multiplying the whole charge pays for b successive
epochs. No extra factor b is needed on the registration count.
-/

namespace GMP.Near.Scale

open GMP.Near.Bins

def weight (r : Rates) (A d T : ℕ) := A+d*(A+d)+T+r.state*factor d+2

variable {b d A B W P T : ℕ} {z : Depot} {c : Cuts} {U : Short.Menu}

private theorem add {u v w t n X Y Z : ℕ}
    (hu : n*u ≤ X*t) (hv : n*v ≤ Y*t) (hw : n*w ≤ Z*t) (le : n ≤ t) :
    n*(u+v+w+2) ≤ (X+Y+Z+2)*t := by
  simp only [Nat.mul_add,Nat.add_mul]
  omega

theorem state (r : Rates) (ordered : Short.Ordered U z c)
    (sizes : Sizes (z,c) b d U.copies) (picker : B ≤ d*b) (gate : P+1 ≤ d*b)
    (localBound : b*W ≤ T*mass b (owners (file z)) (Bins.length z)) :
    b*Catalog.statePrice r z U c A B W P ≤ weight r A d T *
      mass b (owners (file z)) (Bins.length z) := by
  have cuts : U.width ≤ d*b := ordered.table.width.symm.le.trans sizes.cuts
  have slots := sizes.linear_work ordered.table.correct gate
  have entries := lines (N := owners (file z)) (Z := Bins.length z) sizes.positive cuts picker A
  refine add entries localBound ?_ (lower sizes.positive)
  rw [Nat.mul_left_comm b r.state,Nat.mul_assoc r.state]
  exact Nat.mul_le_mul_left _ slots

theorem tiny (r : Rates) (t : Tiny.Rates) (shape : Tiny.Shape)
    (ordered : Short.Ordered U z c) (sizes : Sizes (z,c) b d U.copies)
    (picker : B ≤ d*b) (gate : P+1 ≤ d*b) (slots : shape.2 ≤ d*b) :
    b*Catalog.statePrice r z U c A B (Tiny.statePrice t shape z U P) P ≤
      weight r A d (t.masks*((d+1)^6+1))*mass b (owners (file z)) (Bins.length z) := by
  apply state r ordered sizes picker gate
  rw [Tiny.statePrice,Nat.mul_left_comm b t.masks,Nat.mul_assoc t.masks]
  exact Nat.mul_le_mul_left _ (masks sizes.positive slots gate sizes.copies)

end GMP.Near.Scale
