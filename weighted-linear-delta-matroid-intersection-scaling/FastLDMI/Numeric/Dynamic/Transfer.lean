import FastLDMI.Numeric.Dynamic.Ledger

/-!
# Charging retrievals and rebuilds to receipt creation

The two physical cost terms are the number of stored columns plus
headers, and the sum of squared orders. We keep them separately until
taking an actual clock estimate for an expansion.
-/

namespace FastLDMI.Numeric.Dynamic.Ledger

open Dispatch

variable {I : Type} {n M c α H k r p : ℕ} {xs ys spent fresh : List (Receipt I)}

def reserve (α n M : ℕ) (xs : List (Receipt I)) :=
  α*n*M * amount slots xs + α * amount square xs

@[simp] theorem reserve_nil (α n M : ℕ) :
    reserve (I:=I) α n M [] = 0 := by simp [reserve,amount]

theorem reserve_append (α n M : ℕ) (xs ys : List (Receipt I)) :
    reserve α n M (xs++ys) = reserve α n M xs + reserve α n M ys := by
  simp only [reserve,append,Nat.mul_add]
  omega

/-- The equation permits retrieval of old records in any order and
immediate use of newly created records, but rules out double billing. -/
def Transfer (xs ys spent fresh : List (Receipt I)) := (xs ++ fresh).Perm (spent ++ ys)

theorem Transfer.amount_eq (h : Transfer xs ys spent fresh) (f : Receipt I → ℕ) :
    amount f xs + amount f fresh = amount f spent + amount f ys := by
  rw [← append,← append]
  exact (List.Perm.map f h).sum_eq

theorem Transfer.equation (h : Transfer xs ys spent fresh) (α n M : ℕ) :
    reserve α n M xs + reserve α n M fresh =
      reserve α n M spent + reserve α n M ys := by
  rw [← reserve_append,← reserve_append,reserve]
  have a := h.amount_eq slots
  have b := h.amount_eq square
  simp only [reserve,append,a,b]

theorem quadratic (α : ℕ) (cover : n ≤ M^2) : α*n^2 ≤ α*n*M*M := by
  calc
    _ = α*n*n := by ring
    _ ≤ α*n*M^2 := Nat.mul_le_mul_left _ cover
    _ = _ := by ring

theorem Issue.deposit [Fintype I] (h : Issue M c fresh) (α : ℕ)
    (size : Fintype.card I ≤ n) (cover : n ≤ M^2) (pos : 0 < M) :
    α * amount square fresh + reserve α n M fresh ≤ (3+c)*(α*n*M*M) := by
  have w := h.count.2.trans (Nat.mul_le_mul_left _ (h.length_le size cover pos))
  have sq := (tables fresh).trans (Nat.pow_le_pow_left (h.mass_le size) 2)
  have sq' := (Nat.mul_le_mul_left α sq).trans (quadratic α cover)
  have sl := Nat.mul_le_mul_left (α*n*M) w
  unfold reserve
  calc
    _ ≤ α*n*M*M + (α*n*M*((1+c)*M) + α*n*M*M) :=
      Nat.add_le_add sq' (Nat.add_le_add sl sq')
    _ = _ := by ring

/-- DT3 plus the cost of preserving the new internal tables. -/
def expansion (α n M H k r : ℕ) (spent fresh : List (Receipt I)) :=
  α*n^2*root H + α*n*M*(k+r) + reserve α n M spent + α*amount square fresh

theorem charge [Fintype I] (size : Fintype.card I ≤ n)
    (cover : n ≤ M^2) (pos : 0 < M) (split : Transfer xs ys spent fresh)
    (issue : Issue M c fresh) (children : r ≤ M)
    (cost : p ≤ expansion α n M H k r spent fresh) :
    p + reserve α n M ys ≤ reserve α n M xs + (5+c)*(α*n*M)*(M*root H+k) := by
  have a := split.equation α n M
  have b := issue.deposit α size cover pos
  have e := Nat.mul_le_mul_right (root H) (quadratic α cover)
  have f := Nat.mul_le_mul_left (α*n*M) children
  have h : α*n*M*M ≤ α*n*M*M*root H := Nat.le_mul_of_pos_right _ (root_pos _)
  unfold expansion at cost
  rw [Nat.mul_add] at cost
  calc
    _ ≤ reserve α n M xs + (α*n*M*M*root H + α*n*M*k +
          α*n*M*M + (3+c)*(α*n*M*M)) := by omega
    _ ≤ reserve α n M xs + (α*n*M*M*root H + α*n*M*k +
          α*n*M*M*root H + (3+c)*(α*n*M*M*root H)) := by
      exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left h _)
        (Nat.mul_le_mul_left _ h)) _
    _ ≤ _ := by ring_nf; omega

theorem release (split : Transfer xs ys spent [])
    (cost : p ≤ reserve α n M spent + α*n*M*n) :
    p + reserve α n M ys ≤ reserve α n M xs + α*n*M*n := by
  have e := split.equation α n M
  rw [reserve_nil,Nat.add_zero] at e
  omega

end FastLDMI.Numeric.Dynamic.Ledger
