import Rank2.Certificate
import Rank2.Stack

/-! Reversing in every variable with a factor of two per label. All coefficient
identities are proved by clearing one common finite denominator in the fraction field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Exponent
open Pencil Matrix MvPolynomial Finset

variable {n p m r : ℕ} {K : Type} [Field K] {a : Data n p m K}
  {s t : Support m} {P Q : Pol m K} {d e : Degree m}

abbrev Fld (m : ℕ) (K : Type) [Field K] := FractionRing (Pol m K)

def frac : Pol m K →+* Fld m K := algebraMap _ _

def coord (K : Type) [Field K] (i : Fin m) : Fld m K := frac (X i)

theorem coord_ne (K : Type) [Field K] (i : Fin m) : coord K i ≠ 0 := by
  intro he
  exact X_ne_zero (R := K) i (IsFractionRing.injective (Pol m K) (Fld m K)
    (he.trans (map_zero frac).symm))

def invert : Pol m K →+* Fld m K :=
  eval₂Hom (liftHom m K) fun i => (coord K i)⁻¹

def twice (m : ℕ) : Degree m := Finsupp.equivFunOnFinite.symm fun _ => 2

@[simp] theorem twice_apply (i : Fin m) : twice m i = 2 := by
  simp [twice]

def Reversed (P Q : Pol m K) : Prop :=
  frac Q = (∏ i : Fin m, coord K i ^ 2) * invert P

theorem frac_mono (d : Degree m) (c : K) :
    frac (monomial d c) = liftHom m K c * ∏ i, coord K i ^ d i := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod]
  simp only [map_pow]
  rfl

theorem invert_mono (d : Degree m) (c : K) :
    invert (monomial d c) = liftHom m K c * ∏ i, (coord K i)⁻¹ ^ d i := by
  rw [invert,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]

theorem combine (h : d ≤ e) (c : K) :
    (∏ i, coord K i ^ e i) * invert (monomial d c) =
      frac (monomial (e-d) c) := by
  rw [invert_mono,frac_mono,mul_left_comm,← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun i _ => ?_)
  rw [Finsupp.tsub_apply,inv_pow]
  have he := pow_add (coord K i) (e i - d i) (d i)
  rw [Nat.sub_add_cancel (h i)] at he
  rw [he,mul_inv_cancel_right₀ (pow_ne_zero _ (coord_ne K i))]

def boundary (P : Pol m K) := ∑ d ∈ P.support, d

theorem le_boundary (h : d ∈ P.support) : d ≤ boundary P + twice m := by
  have hw : d ≤ boundary P := single_le_sum (f := id) (fun _ _ => bot_le) h
  exact hw.trans (le_add_of_nonneg_right bot_le)

theorem Reversed.polynomial (h : Reversed P Q) :
    monomial (boundary P) 1 * Q =
      ∑ d ∈ P.support, monomial (boundary P + twice m - d) (P.coeff d) := by
  apply IsFractionRing.injective (Pol m K) (Fld m K)
  change frac _ = frac _
  rw [map_mul,frac_mono,map_one,one_mul,h,← mul_assoc,← prod_mul_distrib,map_sum]
  have hp := congrArg invert P.as_sum
  rw [map_sum] at hp
  rw [hp,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simpa only [Finsupp.add_apply,twice_apply,pow_add] using combine (le_boundary hd) (P.coeff d)

end Rank2.Exponent

