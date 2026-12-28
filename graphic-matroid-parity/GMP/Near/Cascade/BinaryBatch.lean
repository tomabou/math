import GMP.Near.Cascade.Binary
import GMP.Near.Fixed.Map

/-!
# A fixed number of independent predecessor searches
-/

namespace GMP.Near.Cascade.Binary

open GMP.Cost GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev Goal := ℕ × ℕ × ℕ

variable {F E : Type} [Field F] [DecidableEq F]
  {g : E × ℕ → Goal} {f : (E × ℕ) × ℕ → ℕ}

def batch (n : ℕ) (a : Formula F g) (b : Formula F f) :=
  Fixed.map n (Fixed.pass a.run (binary b))

theorem checkedBatch (n : ℕ) (a : Formula F g) (b : Formula F f) :
    Checked F (fun x => keep x (batch n a b x)) :=
  checkedMap n (checkedCompute a (checkedBinary b))

def Valid (g : E × ℕ → Goal) (f : (E × ℕ) × ℕ → ℕ) (x : E) (h i : ℕ) :=
  let y := g (x,i)
  let key := fun j => f ((x,i),j)
  MonotoneKeys key y.2.1 ∧ y.2.1 < 2^y.2.2 ∧ y.2.2 ≤ h

def Hit (g : E × ℕ → Goal) (f : (E × ℕ) × ℕ → ℕ) (x : E) (i p : ℕ) :=
  Prefix (fun j => f ((x,i),j)) (g (x,i)).2.1 (g (x,i)).1 p

theorem batch_spec (n : ℕ) (a : Formula F g) (b : Formula F f) :
    ∃ C : ℕ, ∀ x h, (∀ i < n, Valid g f x h i) →
      let z := batch n a b x
      (∀ i < n, Hit g f x i (load z.1 i)) ∧ z.2 ≤ C*(h+1) := by
  obtain ⟨A,bound⟩ := a.bounded
  obtain ⟨B,work⟩ := binary_spec b
  refine ⟨3+n*(A+B+9),?_⟩
  intro x h all
  have cost (i) (hi : i < n) :
      let y := Fixed.pass a.run (binary b) (x,i)
      Hit g f x i y.1 ∧ y.2 ≤ A+(1+B*h)+1 := by
    obtain ⟨sorted,small,high⟩ := all i hi
    obtain ⟨cut,cost⟩ := work (x,i) _ (g (x,i)).1 _ sorted small
    simp only [Fixed.pass,Cost.bind,a.value]
    exact ⟨cut,Nat.add_le_add_right (Nat.add_le_add (bound _) (cost.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ high) _))) _⟩
  obtain ⟨_,yes,c⟩ := map_spec (p := Fixed.pass a.run (binary b)) (x := x) (Hit g f x) cost
  refine ⟨yes,c.trans ?_⟩
  have le : A+(1+B*h)+1+7 ≤ (A+B+9)*(h+1) := by
    rw [Nat.mul_succ]
    have := Nat.mul_le_mul_right h (show B ≤ A+B+9 by omega)
    omega
  rw [Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left n le)

end GMP.Near.Cascade.Binary
