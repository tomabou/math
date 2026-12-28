import GMP.Queries.Bounds.Pass

/-!
# Total space charged to a phase

Separate the row-dependent fee from the cost of initializing and scanning
the grids. All factors that involve only the width are kept as functions,
so their exponents do not depend on a batch, a length or a graph.
-/

namespace GMP.Queries.Bounds

open GMP.Cost GMP.Structures GMP.Shell.Meta Levels Classes Posts
open Keys (Bit)

variable {n m ℓ p w b c d A : ℕ} {v : Kind} {R Y V : Type}
  {f : System R Y} {P : Log V R Y}

def total (n m ℓ p : ℕ) (v : Kind) :=
  let s := t n m ℓ p
  m*s.A*s.factor v + ℓ*s.A^21*s.volume v

def poolRate (z b : ℕ) := 46*(2*b)*Levels.factor (digits z)^8192
def gridRate (k b : ℕ) := 12*(2*(2*b)+1)*(k+2)^4
def spaceRate (b : ℕ) := poolRate exponent b + gridRate arity b

theorem grid_le (w ℓ p : ℕ) (pos : 0 < ℓ) (v : Kind) :
    (frame w ℓ p).fixed v ≤ ℓ*(frame w ℓ p).A^21*(frame w ℓ p).volume v*gridRate arity (bits w) := by
  let s := frame w ℓ p
  have h : s.C+1 ≤ ℓ*(2*(2*bits w)+1) := by
    change 2*ℓ*(2*bits w)+1 ≤ _
    rw [Nat.mul_add ℓ,Nat.mul_one,Nat.mul_comm 2 ℓ,Nat.mul_assoc]
    omega
  change 12*(s.C+1)*(arity+2)^4*s.A^21*s.volume v ≤ _
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 12 h)))).trans_eq ?_
  unfold gridRate
  change _ = ℓ*s.A^21*s.volume v*_
  ac_rfl

theorem pool_le {r : ℕ} (h : r ≤ 46*m) (z b : ℕ) :
    Schedule.pools z (r*(2*b)) ≤ m*poolRate z b := by
  unfold Schedule.pools slots poolRate
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)).trans_eq ?_
  rw [Nat.mul_comm 46 m,Nat.mul_assoc m,Nat.mul_assoc m]

theorem base_le (h : Input n m ℓ p) (v : Kind) : m ≤ total n m ℓ p v :=
  ((Nat.le_mul_of_pos_right m (t n m ℓ p).posA).trans
    (Nat.le_mul_of_pos_right _ (positive h v))).trans (Nat.le_add_right _ _)

theorem rows_le (h : Input n m ℓ p) : numRows n m ≤ 46*m :=
  (Nat.le_add_right _ 2).trans h.size

theorem space_le (h : Input n m ℓ p) (v : Kind) :
    Schedule.budget (t n m ℓ p) v exponent (entries n m (Time.width n)) ≤
      total n m ℓ p v * spaceRate (bits (Time.width n)) := by
  unfold spaceRate
  rw [Nat.mul_add]
  exact Nat.add_le_add ((pool_le (rows_le h) _ _).trans
    (Nat.mul_le_mul_right _ (base_le h v))) ((grid_le _ _ _ h.positive v).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))

theorem charge_le (h : Input n m ℓ p) (v : Kind) :
    numRows n m*(t n m ℓ p).A*(t n m ℓ p).factor v ≤ total n m ℓ p v * 46 := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (rows_le h))).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right 46 (Nat.le_add_right _ _))
  exact le_of_eq (by ac_rfl)

end GMP.Queries.Bounds
