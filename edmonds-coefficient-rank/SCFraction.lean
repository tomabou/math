import SCHeight
import Mathlib.Data.Fintype.Perm
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

/-!
# Heights of fractions

For a ring element the size bound means a degree bound on a polynomial or a
power-of-two bound on the absolute value of an integer. A fraction has height
at most H if it has *some* representation with both entries of size at most H.

The determinant bound clears a common denominator and estimates the Leibniz
sum. This argument controls cancellation independently of how an inverse is
computed.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank

/-- Rules shared by integer magnitudes and polynomial degrees. -/
class Magnitude (R : Type) [CommRing R] where
  fits : R → ℕ → Prop
  mono {x : R} {h k : ℕ} : fits x h → h ≤ k → fits x k
  total (x : R) : ∃ h, fits x h
  zero : fits 0 0
  one : fits 1 0
  neg {x : R} {h : ℕ} : fits x h → fits (-x) h
  add {x y : R} {h : ℕ} : fits x h → fits y h → fits (x+y) (h+1)
  mul {x y : R} {h k : ℕ} : fits x h → fits y k → fits (x*y) (h+k)
  sum {ι : Type} [Fintype ι] {a : ι → R} {h k : ℕ} :
    (∀ i, fits (a i) h) → Fintype.card ι ≤ 2^k → fits (∑ i, a i) (h+k)

namespace Magnitude

variable {R : Type} [CommRing R] [Magnitude R]

theorem prod {ι : Type} (s : Finset ι) {a : ι → R} {h : ℕ}
    (ha : ∀ i, fits (a i) h) : fits (∏ i ∈ s, a i) (s.card*h) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (R := R))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact mul (ha i) ih

theorem pow {x : R} {h : ℕ} (hx : fits x h) (m : ℕ) : fits (x^m) (m*h) := by
  induction m with
  | zero => simpa using (one (R := R))
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul ih hx

private theorem card_perm_bound (ι : Type) [Fintype ι] [DecidableEq ι] :
    Fintype.card (Equiv.Perm ι) ≤ 2 ^ (Fintype.card ι ^ 2) := by
  rw [Fintype.card_perm, sq, Nat.pow_mul]
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

theorem det {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R} {h : ℕ}
    (hM : ∀ i j, fits (M i j) h) :
    fits M.det (Fintype.card ι * h + Fintype.card ι ^ 2) := by
  rw [Matrix.det_apply]
  refine sum (fun σ => ?_) (card_perm_bound ι)
  have hp : fits (∏ i, M (σ i) i) (Fintype.card ι * h) :=
    prod Finset.univ (fun i => hM (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using hp
  · simpa [hs, Units.smul_def] using neg hp

end Magnitude

namespace FractionSize

open Magnitude
variable (R : Type) [CommRing R] [IsDomain R] [Magnitude R]
variable {F : Type} [Field F] [Algebra R F] [IsFractionRing R F]

def Fits (x : F) (h : ℕ) : Prop :=
  ∃ a b : R, b ≠ 0 ∧ fits a h ∧ fits b h ∧
    algebraMap R F a / algebraMap R F b = x

theorem total (x : F) : ∃ h, Fits R x h := by
  obtain ⟨a,b,hb,eq⟩ := IsFractionRing.div_surjective (A := R) x
  obtain ⟨s,hs⟩ := Magnitude.total a
  obtain ⟨t,ht'⟩ := Magnitude.total b
  exact ⟨max s t,a,b,nonZeroDivisors.ne_zero hb,mono hs (le_max_left _ _),
    mono ht' (le_max_right _ _),eq⟩

open scoped Classical in
def size (x : F) : ℕ := Nat.find (total R x)

theorem spec (x : F) : Fits R x (size R x) := by
  classical
  exact Nat.find_spec (total R x)

theorem size_le {x : F} {h : ℕ} : size R x ≤ h ↔ Fits R x h := by
  classical
  constructor
  · intro he
    obtain ⟨a,b,hb,ha,hb',eq⟩ := spec R x
    exact ⟨a,b,hb,mono ha he,mono hb' he,eq⟩
  · exact Nat.find_min' (total R x)

theorem size_zero : size R (0 : F) = 0 := by
  exact Nat.eq_zero_of_le_zero ((size_le _).mpr ⟨0,1,one_ne_zero,zero,one,by simp⟩)

theorem size_one : size R (1 : F) = 0 := by
  exact Nat.eq_zero_of_le_zero ((size_le _).mpr ⟨1,1,one_ne_zero,one,one,by simp⟩)

theorem size_neg_le (x : F) : size R (-x) ≤ size R x := by
  obtain ⟨a,b,hb,ha,hb',eq⟩ := spec R x
  exact (size_le _).mpr ⟨-a,b,hb,neg ha,hb',by rw [map_neg, neg_div, eq]⟩

theorem size_neg (x : F) : size R (-x) = size R x :=
  le_antisymm (size_neg_le R x) (by simpa only [neg_neg] using size_neg_le R (-x))

theorem size_inv (x : F) : size R x⁻¹ ≤ size R x := by
  obtain ⟨a,b,hb,ha,hb',eq⟩ := spec R x
  by_cases haz : a = 0
  · subst a
    simp at eq
    rw [← eq, inv_zero]
  exact (size_le _).mpr ⟨b,a,haz,hb',ha,by rw [← eq, inv_div]⟩

theorem size_mul (x y : F) : size R (x*y) ≤ size R x + size R y := by
  obtain ⟨a,b,hb,ha,hb',ex⟩ := spec R x
  obtain ⟨c,d,hd,hc,hd',ey⟩ := spec R y
  exact (size_le _).mpr ⟨a*c,b*d,mul_ne_zero hb hd,mul ha hc,mul hb' hd',
    by rw [← ex, ← ey, div_mul_div_comm, map_mul, map_mul]⟩

theorem size_add (x y : F) : size R (x+y) ≤ size R x + size R y + 1 := by
  obtain ⟨a,b,hb,ha,hb',ex⟩ := spec R x
  obtain ⟨c,d,hd,hc,hd',ey⟩ := spec R y
  have hb0 : algebraMap R F b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hb
  have hd0 : algebraMap R F d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hd
  refine (size_le _).mpr ⟨a*d+b*c,b*d,mul_ne_zero hb hd,add (mul ha hd') (mul hb' hc),
    mono (mul hb' hd') (Nat.le_succ _),?_⟩
  rw [← ex, ← ey, div_add_div _ _ hb0 hd0, map_add, map_mul, map_mul, map_mul]

theorem size_det {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι F} {H : ℕ}
    (h : ∀ i j, size R (A i j) ≤ H) :
    size R A.det ≤ (Fintype.card ι + 1)^3 * (H+1) := by
  choose a b hb ha hb' eq using (fun i j => (size_le R).mp (h i j))
  let n := Fintype.card ι
  let f : ι × ι → R := fun p => b p.1 p.2
  let D := ∏ p, f p
  let B := Matrix.of fun i j => a i j * ∏ p ∈ Finset.univ.erase (i,j), f p
  have hf : ∀ p, fits (f p) H := fun _ => hb' _ _
  have hD : fits D (n^2*H) := by
    simpa only [n, sq, Finset.card_univ, Fintype.card_prod] using prod Finset.univ hf
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => hb _ _)
  have hB : ∀ i j, fits (B i j) (H + n^2*H) := by
    intro i j
    refine mul (ha i j) (mono (prod (Finset.univ.erase (i,j)) hf) (Nat.mul_le_mul_right H ?_))
    simpa only [n,sq,Finset.card_univ,Fintype.card_prod] using
      (Finset.card_erase_le (s := Finset.univ) (a := (i,j)))
  have scale : (algebraMap R F).mapMatrix B = algebraMap R F D • A := by
    ext i j
    have hd : algebraMap R F (b i j) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (hb i j)
    have de : D = (∏ p ∈ Finset.univ.erase (i,j), f p) * b i j :=
      (Finset.prod_erase_mul Finset.univ f (Finset.mem_univ (i,j))).symm
    rw [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
      de,map_mul,← eq i j,mul_assoc,mul_div_cancel₀ _ hd]
    simp only [B,Matrix.of_apply,map_mul,mul_comm]
  have hD' : algebraMap R F D ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hD0
  refine (size_le _).mpr ⟨B.det,D^n,pow_ne_zero _ hD0,mono (det hB) ?_,mono (pow hD n) ?_,?_⟩
  · dsimp [n]
    ring_nf
    omega
  · dsimp [n]
    ring_nf
    omega
  · rw [RingHom.map_det, scale, Matrix.det_smul, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ hD')]

/-- A genuine scalar height on the fraction field. -/
def height (F : Type) [Field F] [Algebra R F] [IsFractionRing R F] : Height F where
  ht := size R
  ht_zero := size_zero R
  ht_one := size_one R
  ht_neg := size_neg R
  ht_inv := size_inv R
  ht_add := size_add R
  ht_mul := size_mul R
  ht_det := size_det R

end FractionSize
end BoundedRank
