import NR15.Sparse.Panel
import NR15.Sparse.Sweeps
import NR15.Sparse.Cost
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shuttle

open NR53 Matrix Finset Module NR53.Wedge NR53.Skew Spin Spin.Deferred
open NR53.Branched Spin.Deferred.Ledger Wedge.Recover
open Spin.Deferred.Circuit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y : Type}
  {m n r k j o i h : ℕ} {T U : I → ℝ} {a : I → X}
  {V : Type} [Fintype V] [DecidableEq V] {g : V} {B : Base V n} {D : V → Act F n}
  {e : Fin m ↪ Fin n} {H : Form F (Fin m → F)} {σ : Fin m → Bool}
  {l : List V} {d : Desk F} {b : Flip.Board F} {x : Flank F}

def rate (n r j : ℕ) := stageBudget n r * ((j:ℝ)+1)

theorem funds (n r j : ℕ) : stageBudget n r ≤ rate n r j :=
  le_mul_of_one_le_right (zero_le_one.trans (stageBudget.one ..)) (by simp)

theorem one (n r j : ℕ) : 1 ≤ rate n r j := (stageBudget.one ..).trans (funds ..)

theorem scale (n j : ℕ) (p : 1 ≤ r) :
    rate n r j ≤ 6 * (((n+1:ℕ):ℝ)*r*((j:ℝ)+1)) := by
  have a : (span n:ℝ)+1 ≤ 3*((n+1:ℕ):ℝ) := by
    exact_mod_cast (by unfold span;omega : span n+1 ≤ 3*(n+1))
  have b : (r:ℝ)+1 ≤ 2*r := by exact_mod_cast (by omega : r+1 ≤ 2*r)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul a b (by positivity) (by positivity))
    (by positivity : 0 ≤ (j:ℝ)+1)).trans_eq (by ring)

theorem room (a : i ≤ r) (n j : ℕ) :
    (i:ℝ)*(((span n:ℝ)+1)*((j:ℝ)+1)) ≤ rate n r j := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (stageBudget.rows a n) (by positivity)

theorem available (a : i ≤ r) (n j : ℕ) :
    (i:ℝ) ≤ rate n r j ∧ (span n:ℝ) ≤ rate n r j ∧ (i:ℝ)*span n ≤ rate n r j := by
  have z := (stageBudget.rows a n).trans (funds n r j)
  exact ⟨(le_mul_of_one_le_right (by positivity) (by simp)).trans z,
    (stageBudget.lower n r).trans (funds n r j),
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)).trans z⟩

theorem Panel.count (u : Panel d n r j) (i : ℕ) (w : i < span n) :
    count d i ≤ j := by
  obtain ⟨V,_,B,D,k,σ,H,q,_,p⟩ := u
  exact count_le q p ⟨i,w⟩


end NR15.Shuttle
