import UAuxBounds
import UMatrix

/-! # Uniform coefficient arithmetic and zero tests

The shifted coefficient view supplies zeros outside the stored range.
Multiplication tabulates every coefficient by one inner product and
every zero test inspects at most b+1 numerator coefficients.
-/

set_option autoImplicit false
open Fintype
namespace SymbolicRank.Uniform

variable {F : Type} [Field F] {b : ℕ} {s : Tape F}
    {p q : Coeffs b} {P Q : Polynomial F} {x : Representation b} {u : Aux F}

def Job.auxTest (x : Representation b) : Job Bool :=
  Job.every (fun i => Job.isZero (x.num i))

namespace FractionOps

/-- Coefficient i of the input multiplied by the jth power of t. -/
def shifted (p : Coeffs b) (i j : ℕ) : Slot :=
  if j ≤ i then
    if h : i-j < b+1 then p ⟨i-j,h⟩ else 0
  else 0

def product (p q : Coeffs b) : Job (Coeffs (2*b)) :=
  Job.tab (fun i : Fin (2*b+1) =>
    Job.dot (fun j : Fin (b+1) => shifted q i j) p)

def combine (plus : Bool) (p q : Coeffs (2*b)) : Job (Coeffs (2*b)) :=
  Job.tab fun i => if plus then Job.add (p i) (q i) else Job.sub (p i) (q i)

end FractionOps

open FractionOps
variable [Height F]

theorem Tape.Pol.shifted (a : s.Pol p P) (flat : ∀ z : F, ht z = 0) (i j : ℕ) :
    s.Val (FractionOps.shifted p i j) (AuxPoly.shift P i j) 0 := by
  unfold FractionOps.shifted AuxPoly.shift
  by_cases le : j ≤ i
  · rw [if_pos le,if_pos le]
    by_cases h : i-j < b+1
    · rw [dif_pos h]
      exact a.vec flat ⟨i-j,h⟩
    · rw [dif_neg h,Polynomial.coeff_eq_zero_of_natDegree_lt
        (show P.natDegree < i-j by have := a.deg; omega)]
      exact s.zero.flatHeight flat
  · rw [if_neg le,if_neg le]
    exact s.zero.flatHeight flat

variable [DecidableEq F]

theorem Checks.auxTest (a : s.Rep x u) (flat : ∀ z : F, ht z = 0) :
    Checks s (Job.auxTest x) (auxFee b) 0 (fun _ out => out = true ↔ u = 0) := by
  obtain ⟨P,Q,n,_,nz,eq⟩ := a
  unfold Job.auxTest
  refine ((Checks.every (s := s) (c := 4) (H := 0)
    (P := fun i : Fin (b+1) => P.coeff i = 0) ?_).mono (test_fee b) le_rfl).map ?_
  · exact fun i _ st => Checks.isZero ((n.vec flat i).use st) 0
  · intro _ _ out h
    rw [eq,AuxPoly.frac_zero_iff nz,AuxPoly.zero_iff n.deg]
    exact h

namespace FractionOps

theorem product_checked (a : s.Pol p P) (a' : s.Pol q Q) (flat : ∀ z : F, ht z = 0) :
    Checks s (product p q) (polyFee b) 0 (fun t v => t.Pol v (P * Q)) := by
  let h := 1 + card (Fin (b+1)) * (0 + 0 + 2)
  unfold product
  refine (((Checks.vec (s := s) (v := fun i : Fin (2*b+1) => (P*Q).coeff i)
    (c := card (Fin (b+1))*48+4) (b := h) (H := h)
    ?_).flatHeight flat).mono (product_fee b) le_rfl).map ?_
  · intro i t st
    refine (Checks.dot (s := t) (b := 0) (b' := 0)
      (v := fun j : Fin (b+1) => AuxPoly.shift Q i j)
      (w := fun j => P.coeff j)
      (fun j => (a'.shifted flat i j).use st) ((a.vec flat).use st)).map ?_
    exact fun _ _ _ out => out.congr (AuxPoly.coeff_prod P Q a.deg i).symm
  · intro _ _ _ out
    exact Tape.Pol.ofVec out ((Polynomial.natDegree_mul_le_of_le a.deg a'.deg).trans
      (by rw [two_mul]))

theorem combine_checked {p q : Coeffs (2*b)} (plus : Bool) (a : s.Pol p P) (a' : s.Pol q Q)
    (flat : ∀ z : F, ht z = 0) :
    Checks s (combine plus p q) (polyFee b) 0
      (fun t v => t.Pol v (AuxPoly.combine plus P Q)) := by
  unfold combine
  refine (((Checks.vec (s := s) (v := fun i : Fin (2*b+1) =>
      (AuxPoly.combine plus P Q).coeff i)
    (c := 6) (b := 1) (H := 1) ?_).flatHeight flat).mono (sum_fee b) le_rfl).map ?_
  · intro i t st
    have x := (a.vec flat i).use st
    have y := (a'.vec flat i).use st
    cases plus
    · exact (Checks.sub x y).map (fun _ _ _ out => out.congr (by simp [AuxPoly.combine]))
    · exact (Checks.add x y).map (fun _ _ _ out => out.congr (by simp [AuxPoly.combine]))
  · exact fun _ _ _ out => Tape.Pol.ofVec out (AuxPoly.combine_deg plus a.deg a'.deg)

end FractionOps
end SymbolicRank.Uniform
