import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Rat.Lemmas
import WeightedEdmonds.Model.PolynomialRing

/-
Intrinsic height on K(Z). Monic normalization never raises numerator
or denominator degree. The embedded polynomial subring therefore has
the required sharp addition bound for long sums.
-/

noncomputable section
namespace RCost.Physical
open Polynomial

variable {K : Type} [Field K]

abbrev embed : Polynomial K →+* RatFunc K := algebraMap _ _

def fraction (p q : Polynomial K) : RatFunc K := embed p / embed q

theorem fraction_neg (x : RatFunc K) : fraction (-x.num) x.denom = -x := by
  rw [fraction,map_neg,neg_div]
  exact congrArg Neg.neg (RatFunc.num_div_denom x)

theorem fraction_inv (x : RatFunc K) : fraction x.denom x.num = x⁻¹ := by
  rw [fraction,← inv_div]
  exact congrArg Inv.inv (RatFunc.num_div_denom x)

theorem fraction_add (x y : RatFunc K) :
    fraction (x.num * y.denom + x.denom * y.num) (x.denom * y.denom) = x + y := by
  rw [fraction,map_add,map_mul,map_mul,map_mul,
    ← div_add_div _ _ (RatFunc.algebraMap_ne_zero x.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero y.denom_ne_zero)]
  exact congrArg₂ (· + ·) x.num_div_denom y.num_div_denom

theorem fraction_mul (x y : RatFunc K) :
    fraction (x.num * y.num) (x.denom * y.denom) = x * y := by
  rw [fraction,map_mul,map_mul,← div_mul_div_comm]
  exact congrArg₂ (· * ·) x.num_div_denom y.num_div_denom

def height (x : RatFunc K) := max x.num.natDegree x.denom.natDegree + 2

theorem height_embed (p : Polynomial K) : height (embed p) = p.natDegree + 2 := by
  simp [height,embed]

theorem height_zero : height (0 : RatFunc K) ≤ 2 := by simp [height]
theorem height_one : height (1 : RatFunc K) ≤ 2 := by simp [height]

theorem height_fraction (p q : Polynomial K) :
    height (fraction p q) ≤ max p.natDegree q.natDegree + 2 := by
  by_cases hq : q = 0
  · simp [hq,fraction,height]
  by_cases hp : p = 0
  · simp [hp,fraction,height]
  exact Nat.add_le_add_right (max_le_max
    (natDegree_le_of_dvd (RatFunc.num_div_dvd p hq) hp)
    (natDegree_le_of_dvd (RatFunc.denom_div_dvd p q) hq)) _

theorem height_neg (x : RatFunc K) : height (-x) ≤ height x := by
  rw [← fraction_neg]
  exact (height_fraction ..).trans (by rw [natDegree_neg]; exact le_rfl)

theorem height_inv (x : RatFunc K) : height x⁻¹ ≤ height x := by
  rw [← fraction_inv]
  exact (height_fraction ..).trans (by rw [max_comm]; exact le_rfl)

theorem height_add (x y : RatFunc K) :
    height (x+y) ≤ height x + height y + 1 := by
  rw [← fraction_add]
  refine (height_fraction ..).trans ?_
  let mx := max x.num.natDegree x.denom.natDegree
  let my := max y.num.natDegree y.denom.natDegree
  have ha : (x.num * y.denom).natDegree ≤ mx + my :=
    natDegree_mul_le.trans (Nat.add_le_add (le_max_left ..) (le_max_right ..))
  have hb : (x.denom * y.num).natDegree ≤ mx + my :=
    natDegree_mul_le.trans (Nat.add_le_add (le_max_right ..) (le_max_left ..))
  have hc : (x.denom * y.denom).natDegree ≤ mx + my :=
    natDegree_mul_le.trans (Nat.add_le_add (le_max_right ..) (le_max_right ..))
  exact (Nat.add_le_add_right (max_le ((natDegree_add_le ..).trans (max_le ha hb)) hc) 2).trans
    (show mx + my + 2 ≤ mx + 2 + (my + 2) + 1 by omega)

theorem height_mul (x y : RatFunc K) : height (x*y) ≤ height x + height y := by
  rw [← fraction_mul]
  refine (height_fraction ..).trans ?_
  let mx := max x.num.natDegree x.denom.natDegree
  let my := max y.num.natDegree y.denom.natDegree
  have ha : (x.num * y.num).natDegree ≤ mx + my :=
    natDegree_mul_le.trans (Nat.add_le_add (le_max_left ..) (le_max_left ..))
  have hb : (x.denom * y.denom).natDegree ≤ mx + my :=
    natDegree_mul_le.trans (Nat.add_le_add (le_max_right ..) (le_max_right ..))
  exact (Nat.add_le_add_right (max_le ha hb) 2).trans
    (show mx + my + 2 ≤ mx + 2 + (my + 2) by omega)

def Integral (x : RatFunc K) := ∃ p, embed p = x

theorem integral_add {x y : RatFunc K} (hx : Integral x) (hy : Integral y) :
    Integral (x+y) := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  exact ⟨p+q,map_add ..⟩

theorem integral_mul {x y : RatFunc K} (hx : Integral x) (hy : Integral y) :
    Integral (x*y) := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  exact ⟨p*q,map_mul ..⟩

theorem integral_neg {x : RatFunc K} (hx : Integral x) : Integral (-x) := by
  obtain ⟨p,rfl⟩ := hx
  exact ⟨-p,map_neg ..⟩

theorem integral_add_bound {x y : RatFunc K} (hx : Integral x) (hy : Integral y) :
    height (x+y) ≤ max (height x) (height y) + 1 := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  rw [← map_add,height_embed,height_embed,height_embed]
  have := natDegree_add_le p q
  omega

theorem clear (x : RatFunc K) : ∃ p q : RatFunc K,
    Integral p ∧ Integral q ∧ q ≠ 0 ∧ x = p/q ∧ height p ≤ height x ∧ height q ≤ height x := by
  refine ⟨embed x.num,embed x.denom,⟨_,rfl⟩,⟨_,rfl⟩,
    RatFunc.algebraMap_ne_zero x.denom_ne_zero,x.num_div_denom.symm,?_,?_⟩
  · rw [height_embed]
    exact Nat.add_le_add_right (le_max_left ..) _
  · rw [height_embed]
    exact Nat.add_le_add_right (le_max_right ..) _

def node (n : ℕ) : RatFunc K := embed (Polynomial.X ^ n)

theorem height_node (n : ℕ) : height (node (K := K) n) ≤ n+2 := by
  rw [node,height_embed,natDegree_X_pow]

theorem node_injective : Function.Injective (node (K := K)) := by
  intro i j h
  have h' := RatFunc.algebraMap_injective K h
  have h'' := congrArg Polynomial.natDegree h'
  simpa only [natDegree_X_pow] using h''

end RCost.Physical

end

/-
The physical height of a rational counts the larger binary length
of its reduced numerator magnitude and its positive denominator.
A sign bit is unnecessary for this upper bound convention.
-/

noncomputable section
namespace RCost.Rational
open Cost (nb ib)
open Cost (nb_mono nb_le nb_mul nb_add)

def height (x : ℚ) := max (nb x.num.natAbs) (nb x.den)

theorem height_zero : height 0 ≤ 2 := by decide
theorem height_one : height 1 ≤ 2 := by decide

theorem height_int (a : ℤ) : height (a : ℚ) = nb a.natAbs := by
  unfold height
  rw [Rat.num_intCast,Rat.den_intCast]
  exact max_eq_left (show 1 ≤ nb a.natAbs by unfold nb; omega)

theorem height_nat (a : ℕ) : height (a : ℚ) = nb a := by
  rw [← Int.cast_natCast,height_int,Int.natAbs_natCast]

theorem height_grid (a : ℕ) : height (a : ℚ) ≤ a + 2 := by
  rw [height_nat]
  exact (nb_le _).trans (Nat.le_succ _)

theorem height_neg (x : ℚ) : height (-x) ≤ height x := by
  simp [height]

theorem height_fraction (a b : ℤ) :
    height (Rat.divInt a b) ≤ max (nb a.natAbs) (nb b.natAbs) := by
  by_cases hb : b = 0
  · subst b
    rw [Rat.divInt_eq_div,Int.cast_zero,div_zero]
    exact (show height 0 ≤ nb (0 : ℤ).natAbs by decide).trans (le_max_right ..)
  by_cases ha : a = 0
  · subst a
    rw [Rat.zero_divInt]
    exact (show height 0 ≤ nb (0 : ℤ).natAbs by decide).trans (le_max_left ..)
  have hu := Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd a hb) ha
  have hv := Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd a b) hb
  rw [Int.natAbs_natCast] at hv
  exact max_le_max (nb_mono hu) (nb_mono hv)

theorem height_inv (x : ℚ) : height x⁻¹ ≤ height x := by
  have he : x⁻¹ = Rat.divInt x.den x.num := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, ← inv_div, Rat.num_div_den]
  rw [he]
  refine (height_fraction ..).trans ?_
  rw [Int.natAbs_natCast, max_comm]
  exact le_rfl

theorem height_mul (x y : ℚ) : height (x*y) ≤ height x + height y := by
  have he : x*y = Rat.divInt (x.num*y.num) (x.den*y.den : ℤ) := by
    rw [Rat.divInt_eq_div,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      ← div_mul_div_comm,Rat.num_div_den,Rat.num_div_den]
  rw [he]
  refine (height_fraction ..).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  exact max_le ((nb_mul ..).trans (Nat.add_le_add (le_max_left ..) (le_max_left ..)))
    ((nb_mul ..).trans (Nat.add_le_add (le_max_right ..) (le_max_right ..)))

theorem height_add (x y : ℚ) : height (x+y) ≤ height x + height y + 1 := by
  rw [Rat.add_num_den]
  refine (height_fraction ..).trans (max_le ?_ ?_)
  · refine (nb_mono (Int.natAbs_add_le _ _)).trans ((nb_add ..).trans ?_)
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact Nat.add_le_add_right
      (max_le ((nb_mul ..).trans (Nat.add_le_add (le_max_left ..) (le_max_right ..)))
        ((nb_mul ..).trans (Nat.add_le_add (le_max_right ..) (le_max_left ..)))) _
  · rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (nb_mul ..).trans
      ((Nat.add_le_add (le_max_right ..) (le_max_right ..)).trans (Nat.le_succ _))

def Integral (x : ℚ) := ∃ a : ℤ, (a : ℚ) = x

theorem integral_add {x y : ℚ} (hx : Integral x) (hy : Integral y) : Integral (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,Int.cast_add ..⟩

theorem integral_mul {x y : ℚ} (hx : Integral x) (hy : Integral y) : Integral (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,Int.cast_mul ..⟩

theorem integral_neg {x : ℚ} (hx : Integral x) : Integral (-x) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨-a,Int.cast_neg ..⟩

theorem integral_bound {x y : ℚ} (hx : Integral x) (hy : Integral y) :
    height (x+y) ≤ max (height x) (height y) + 1 := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  rw [← Int.cast_add,height_int,height_int,height_int]
  exact (nb_mono (Int.natAbs_add_le ..)).trans (nb_add ..)

theorem clear (x : ℚ) : ∃ p q : ℚ, Integral p ∧ Integral q ∧ q ≠ 0 ∧ x = p/q ∧
    height p ≤ height x ∧ height q ≤ height x := by
  refine ⟨x.num,x.den,⟨_,rfl⟩,⟨↑x.den,Int.cast_natCast _⟩,?_,x.num_div_den.symm,?_,?_⟩
  · exact Nat.cast_ne_zero.mpr x.den_ne_zero
  · rw [height_int]
    exact le_max_left ..
  · rw [height_nat]
    exact le_max_right ..

end RCost.Rational

end

noncomputable section
namespace RCost.Physical
open Cost Polynomial GCDMonoid
open scoped Classical

variable {K : Type} [Field K]

def representation (a : RatFunc K) : Val K := .pair (vector a.num) (vector a.denom)

theorem cover (a : RatFunc K) :
    (representation a).height (fun _ => 0) ≤ height a :=
  max_le ((vector_height _).trans (Nat.add_le_add_right (le_max_left ..) _))
    ((vector_height _).trans (Nat.add_le_add_right (le_max_right ..) _))

end RCost.Physical

end

/-
The rational height law. Uniform arithmetic programs and the common
tagged encoding are constructed in Model.Realization.
-/

noncomputable section
namespace RCost.Rational
open Cost

instance work : Work height ℚ where
  repr := Val.fld
  ht := height
  node := Nat.cast
  integral := Integral
  injective := Nat.cast_injective
  cover _ := le_rfl
  zero := height_zero
  one := height_one
  grid := height_grid
  neg := height_neg
  inv := height_inv
  add := height_add
  mul := height_mul
  wz := ⟨0,Int.cast_zero⟩
  wo := ⟨1,Int.cast_one⟩
  wa := integral_add
  wm := integral_mul
  wn := integral_neg
  wbound := integral_bound
  clear := clear

/-- Explicit signed numerator plus denominator storage bound. -/
theorem signed_bits (x : ℚ) :
    ib x.num + nb x.den ≤ 2 * height x + 1 := by
  unfold ib height
  omega

end RCost.Rational

end

/-
Realization of the infinite auxiliary field by a physical machine
over any field K. No constants are supplied by an extension-field
oracle. The node Z^i is constructed by a program over K itself.
-/

noncomputable section
namespace RCost.Physical
open Cost

variable (K : Type) [Field K]

instance work : Work (fun _ : K => 0) (RatFunc K) where
  repr := representation
  ht := height
  node := node
  integral := Integral
  injective := node_injective
  cover := cover
  zero := height_zero
  one := height_one
  grid := height_node
  neg := height_neg
  inv := height_inv
  add := height_add
  mul := height_mul
  wz := ⟨0,map_zero _⟩
  wo := ⟨1,map_one _⟩
  wa := integral_add
  wm := integral_mul
  wn := integral_neg
  wbound := integral_add_bound
  clear := clear

def scalarMap : K →+* RatFunc K := embed.comp Polynomial.C

end RCost.Physical

end
