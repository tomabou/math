import Height
import Extension

/-! # Degree height in the auxiliary field

Over an arbitrary coefficient field F, represent a scalar in F(t) by two
coefficient arrays. The height is the least common degree bound on the
numerator and the nonzero denominator. This definition permits *any*
short representation and does not require a choice of normalization.
-/

set_option autoImplicit false
noncomputable section
namespace SymbolicRank
open Polynomial

variable {F : Type} [Field F] {x : Aux F} {B : ℕ}

/-- The new indeterminate used for a grid over any field. -/
def auxGen (F : Type) [Field F] : Aux F :=
  algebraMap (Polynomial F) (Aux F) Polynomial.X

def AuxRepr (x : Aux F) (B : ℕ) : Prop :=
  ∃ P Q : Polynomial F, Q ≠ 0 ∧
    x = algebraMap (Polynomial F) (Aux F) P / algebraMap (Polynomial F) (Aux F) Q ∧
    P.natDegree ≤ B ∧ Q.natDegree ≤ B

theorem aux_repr_exists (x : Aux F) : ∃ B, AuxRepr x B := by
  obtain ⟨P,Q,nz,eq⟩ := IsFractionRing.div_surjective (A := Polynomial F) x
  exact ⟨max P.natDegree Q.natDegree,P,Q,mem_nonZeroDivisors_iff_ne_zero.mp nz,
    eq.symm,le_max_left _ _,le_max_right _ _⟩

def auxDeg (x : Aux F) : ℕ := by
  classical
  exact Nat.find (aux_repr_exists x)

theorem auxDeg_le : auxDeg x ≤ B ↔ AuxRepr x B := by
  classical
  constructor
  · intro le
    obtain ⟨P,Q,nz,eq,dp,dq⟩ := Nat.find_spec (aux_repr_exists x)
    exact ⟨P,Q,nz,eq,dp.trans le,dq.trans le⟩
  · exact Nat.find_min' (aux_repr_exists x)

theorem aux_map_ne {P : Polynomial F} (nz : P ≠ 0) :
    algebraMap (Polynomial F) (Aux F) P ≠ 0 :=
  mt IsFractionRing.to_map_eq_zero_iff.mp nz

namespace auxDeg

theorem parts (x : Aux F) : AuxRepr x (auxDeg x) := auxDeg_le.mp le_rfl

theorem poly (P : Polynomial F) :
    auxDeg (algebraMap (Polynomial F) (Aux F) P) ≤ P.natDegree :=
  auxDeg_le.mpr ⟨P,1,one_ne_zero,by rw [map_one,div_one],le_rfl,by simp⟩

theorem zero : auxDeg (0 : Aux F) = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [map_zero,natDegree_zero] using poly (0 : Polynomial F)

theorem one : auxDeg (1 : Aux F) = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [map_one,natDegree_one] using poly (1 : Polynomial F)

theorem neg (x : Aux F) : auxDeg (-x) ≤ auxDeg x := by
  obtain ⟨P,Q,nz,eq,dp,dq⟩ := parts x
  refine auxDeg_le.mpr ⟨-P,Q,nz,?_,by rwa [natDegree_neg],dq⟩
  rw [map_neg,neg_div,← eq]

theorem inv (x : Aux F) : auxDeg x⁻¹ ≤ auxDeg x := by
  obtain ⟨P,Q,_,eq,dp,dq⟩ := parts x
  by_cases hp : P = 0
  · simp [eq,hp]
  · refine auxDeg_le.mpr ⟨Q,P,hp,?_,dq,dp⟩
    rw [eq,inv_div]

theorem add (x y : Aux F) : auxDeg (x + y) ≤ auxDeg x + auxDeg y := by
  obtain ⟨P,Q,nq,eq,dp,dq⟩ := parts x
  obtain ⟨R,S,ns,es,dr,ds⟩ := parts y
  refine auxDeg_le.mpr ⟨P * S + Q * R,Q * S,mul_ne_zero nq ns,?_,
    natDegree_add_le_of_degree_le (natDegree_mul_le_of_le dp ds) (natDegree_mul_le_of_le dq dr),
    natDegree_mul_le_of_le dq ds⟩
  rw [eq,es,map_add,map_mul,map_mul,map_mul,div_add_div _ _ (aux_map_ne nq) (aux_map_ne ns)]

theorem sub (x y : Aux F) : auxDeg (x - y) ≤ auxDeg x + auxDeg y := by
  rw [sub_eq_add_neg]
  exact (add x (-y)).trans (Nat.add_le_add_left (neg y) _)

theorem mul (x y : Aux F) : auxDeg (x * y) ≤ auxDeg x + auxDeg y := by
  obtain ⟨P,Q,nq,eq,dp,dq⟩ := parts x
  obtain ⟨R,S,ns,es,dr,ds⟩ := parts y
  refine auxDeg_le.mpr ⟨P * R,Q * S,mul_ne_zero nq ns,?_,
    natDegree_mul_le_of_le dp dr,natDegree_mul_le_of_le dq ds⟩
  rw [eq,es,map_mul,map_mul,div_mul_div_comm]

theorem div (x y : Aux F) : auxDeg (x / y) ≤ auxDeg x + auxDeg y := by
  rw [div_eq_mul_inv]
  exact (mul x y⁻¹).trans (Nat.add_le_add_left (inv y) _)

open Finset

private theorem sum_deg {I : Type} (s : Finset I) (f : I → Polynomial F)
    (h : ∀ i, (f i).natDegree ≤ B) : (∑ i ∈ s, f i).natDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact natDegree_add_le_of_degree_le (h i) ih

theorem prod_deg {I : Type} (s : Finset I) (f : I → Polynomial F)
    (h : ∀ i, (f i).natDegree ≤ B) : (∏ i ∈ s, f i).natDegree ≤ s.card * B := by
  apply (natDegree_prod_le s f).trans
  simpa only [smul_eq_mul] using sum_le_card_nsmul s (fun i => (f i).natDegree) B
    (fun i _ => h i)

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The Leibniz expansion adds degrees only within each product. -/
theorem poly_det (A : Matrix J J (Polynomial F)) (h : ∀ i j, (A i j).natDegree ≤ B) :
    A.det.natDegree ≤ Fintype.card J * B := by
  rw [Matrix.det_apply]
  apply sum_deg
  intro σ
  have p := prod_deg univ (fun j => A (σ j) j) (fun j => h (σ j) j)
  rw [card_univ] at p
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with sign | sign <;>
    simp only [sign,Units.smul_def,Units.val_neg,Units.val_one,neg_smul,one_smul,natDegree_neg] <;>
    exact p

/-- Clear denominators column by column. Each resulting entry has degree
at most n B and the full determinant has degree at most n² B. -/
theorem det (A : Matrix J J (Aux F)) (B : ℕ) (h : ∀ i j, auxDeg (A i j) ≤ B) :
    auxDeg A.det ≤ Fintype.card J ^ 2 * B := by
  choose p q nq eq dp dq using fun i j => auxDeg_le.mp (h i j)
  let d (j : J) := ∏ k, q k j
  let e (i j : J) := ∏ k ∈ univ.erase i, q k j
  let M : Matrix J J (Polynomial F) := Matrix.of (fun i j => p i j * e i j)
  let φ := algebraMap (Polynomial F) (Aux F)
  have split (i j : J) : d j = q i j * e i j :=
    (mul_prod_erase univ (fun k => q k j) (mem_univ i)).symm
  have nz : (∏ j, d j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ =>
    prod_ne_zero_iff.mpr fun k _ => nq k j
  have deg (j : J) : (d j).natDegree ≤ Fintype.card J * B := by
    rw [← card_univ]
    exact prod_deg univ _ (fun k => dq k j)
  have dm (i j : J) : (M i j).natDegree ≤ Fintype.card J * B := by
    change (p i j * e i j).natDegree ≤ _
    have de : (e i j).natDegree ≤ (univ.erase i).card * B :=
      prod_deg _ _ (fun k => dq k j)
    rw [← card_univ,← card_erase_add_one (mem_univ i),Nat.succ_mul,add_comm]
    exact natDegree_mul_le_of_le (dp i j) de
  rw [pow_two,mul_assoc]
  refine auxDeg_le.mpr ⟨M.det,∏ j, d j,nz,?_,poly_det M dm,?_⟩
  · have matrix_eq : φ.mapMatrix M = Matrix.of (fun i j => φ (d j) * A i j) := by
      ext i j
      change φ (p i j * e i j) = φ (d j) * A i j
      rw [eq,split,map_mul,map_mul]
      change φ (p i j) * φ (e i j) = φ (q i j) * φ (e i j) * (φ (p i j) / φ (q i j))
      rw [mul_right_comm (φ (q i j)),mul_div_cancel₀ _ (aux_map_ne (nq i j))]
    have cast := φ.map_det M
    rw [matrix_eq, Matrix.det_mul_row, ← map_prod] at cast
    rw [eq_div_iff (aux_map_ne nz), mul_comm]
    exact cast.symm
  · simpa only [card_univ] using prod_deg univ d deg

end auxDeg

instance auxHeight (F : Type) [Field F] : Height (Aux F) where
  ht := auxDeg
  zero := by rw [auxDeg.zero]; exact Nat.zero_le _
  one := by rw [auxDeg.one]; exact Nat.zero_le _
  neg := auxDeg.neg
  inv x := (auxDeg.inv x).trans (Nat.le_succ _)
  add x y := (auxDeg.add x y).trans (Nat.le_succ _)
  sub x y := (auxDeg.sub x y).trans (Nat.le_succ _)
  mul x y := (auxDeg.mul x y).trans (Nat.le_succ _)
  div x y := (auxDeg.div x y).trans (Nat.le_succ _)
  det {J} _ _ A B h := by
    let n := Fintype.card J
    apply (auxDeg.det A B h).trans
    refine Nat.mul_le_mul ?_ (Nat.le_succ _)
    calc
      n^2 ≤ (n+1)^2 := Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ (n+1)^4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      _ ≤ 8 * (n+1)^4 := Nat.le_mul_of_pos_left _ (by decide)

theorem aux_ht_le_iff :
    ht x ≤ B ↔ ∃ P Q : Polynomial F, Q ≠ 0 ∧
      x = algebraMap (Polynomial F) (Aux F) P / algebraMap (Polynomial F) (Aux F) Q ∧
      P.natDegree ≤ B ∧ Q.natDegree ≤ B :=
  auxDeg_le

theorem constants_ht (F : Type) [Field F] (a : F) : ht (constants F a) ≤ 1 :=
  (auxDeg.poly (Polynomial.C a)).trans (by simp)

theorem auxGen_ht (F : Type) [Field F] : ht (auxGen F) ≤ 1 :=
  (auxDeg.poly (Polynomial.X : Polynomial F)).trans natDegree_X_le

theorem auxGen_pow_ht (F : Type) [Field F] (n : ℕ) : ht (auxGen F ^ n) ≤ n := by
  rw [auxGen,← map_pow]
  exact (auxDeg.poly _).trans (natDegree_X_pow n).le

/-- Over finite fields too, different exponents produce different grid nodes. -/
theorem auxGen_pow_injective (F : Type) [Field F] :
    Function.Injective (fun n : ℕ => auxGen F ^ n) := by
  intro n m h
  dsimp only [auxGen] at h
  rw [← map_pow,← map_pow] at h
  have eq := (IsFractionRing.injective (Polynomial F) (Aux F)) h
  simpa only [natDegree_X_pow] using congrArg Polynomial.natDegree eq

end SymbolicRank
