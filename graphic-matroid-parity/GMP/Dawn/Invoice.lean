import GMP.Dawn.Press

/-!
# Startup fee, including both independent supplies of table data
-/

namespace GMP.Dawn

open GMP.Cost GMP.Panels GMP.Search GMP.Search.Ordered.Input GMP.Queries
open GMP.Panels.FrozenChart
open GMP.Tour.History (Data)

variable {W : Type}

def amount (F : Thick.Device W Data) (T b q c : ℕ) :=
  T + 2*Press.initial q c + 2*F.coefficient + Press.rate b q c + 7

theorem bound (F : Thick.Device W Data) (T b q c : ℕ) {n m k p s i d : ℕ}
    (sh : Budget.Shape n m k)
    (terrain : p ≤ T*(m*Time.width n))
    (stock : s ≤ Press.initial q c*(m*Time.width n))
    (init : i ≤ F.coefficient*(Time.width n+1)*m)
    (reg : d ≤ Press.rate b q c*(m*Time.width n)) :
    p + (s+2+1 + (s+i+1+d+1) + 1) + 1 ≤ amount F T b q c * (m*Time.width n) := by
  have w := Time.width_pos sh.vertices
  have pos := Nat.mul_pos sh.pairs w
  have fixed : i ≤ (2*F.coefficient)*(m*Time.width n) := by
    calc
      _ ≤ F.coefficient*(2*Time.width n)*m := init.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      _ = _ := by ring
  simp only [amount,Nat.add_mul,Nat.mul_assoc 2] at fixed ⊢
  omega

end GMP.Dawn
