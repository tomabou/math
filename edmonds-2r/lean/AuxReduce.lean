import HeightAux
import Elim

/-! # Recovering short rational functions by linear algebra

After an arithmetic gate, the unreduced quotient P/Q has degrees at most
2b, and the supplied height guarantee promises degrees at most b. Recover
a short pair N,D from N Q − D P = 0 by coefficient comparison through
degree 3b. Every nonzero solution has D nonzero. A single unselected column
of the right projection from rectangular elimination gives such a solution.
-/

set_option autoImplicit false
noncomputable section
namespace SymbolicRank

variable {F : Type} [Field F] {b : ℕ}

namespace AuxPoly

section Convolution
open Polynomial Finset

/-- One shifted column of a convolution matrix. -/
def shift (P : Polynomial F) (i j : ℕ) := if j ≤ i then P.coeff (i-j) else 0

theorem coeff_prod (P Q : Polynomial F) (hp : P.natDegree ≤ b) (i : ℕ) :
    (P * Q).coeff i =
    ∑ j : Fin (b+1), shift Q i j * P.coeff j := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun j => shift Q i j * P.coeff j)]
  calc
    _ = ∑ j ∈ range (i+1), shift Q i j * P.coeff j := by
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      simp only [shift,if_pos (Nat.le_of_lt_succ hj),mul_comm]
    _ = ∑ j ∈ range (max i b + 1), shift Q i j * P.coeff j := by
      apply sum_subset (range_mono (Nat.succ_le_succ (le_max_left i b)))
      intro j _ hj
      rw [mem_range] at hj
      rw [shift,if_neg (by omega),zero_mul]
    _ = _ := by
      symm
      apply sum_subset (range_mono (Nat.succ_le_succ (le_max_right i b)))
      intro j _ hj
      rw [mem_range] at hj
      rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by omega),mul_zero]

theorem zero_iff {P : Polynomial F} (hp : P.natDegree ≤ b) :
    P = 0 ↔ ∀ i : Fin (b+1), P.coeff i = 0 := by
  constructor
  · intro h i
    rw [h,coeff_zero]
  · intro h
    ext j
    rw [coeff_zero]
    by_cases le : j ≤ b
    · exact h ⟨j,Nat.lt_succ_of_le le⟩
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem frac_zero_iff {P Q : Polynomial F} (hq : Q ≠ 0) :
    algebraMap (Polynomial F) (Aux F) P / algebraMap (Polynomial F) (Aux F) Q = 0 ↔ P = 0 := by
  rw [div_eq_zero_iff,or_iff_left (aux_map_ne hq),IsFractionRing.to_map_eq_zero_iff]

def combine (plus : Bool) (P Q : Polynomial F) := if plus then P + Q else P - Q

theorem combine_deg (plus : Bool) {P Q : Polynomial F} (hp : P.natDegree ≤ b)
    (hq : Q.natDegree ≤ b) : (combine plus P Q).natDegree ≤ b := by
  cases plus
  · exact (Polynomial.natDegree_sub_le _ _).trans (max_le hp hq)
  · exact Polynomial.natDegree_add_le_of_degree_le hp hq

end Convolution

open Polynomial Matrix

abbrev Col (b : ℕ) := Fin (b+1) ⊕ Fin (b+1)
abbrev Row (b : ℕ) := Fin (3*b+1)

def assemble (v : Fin (b+1) → F) : Polynomial F :=
  ∑ j : Fin (b+1), monomial (j : ℕ) (v j)

theorem assemble_deg (v : Fin (b+1) → F) : (assemble v).natDegree ≤ b := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [assemble,finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_monomial,if_neg (show (j : ℕ) ≠ i by omega)]

theorem read (v : Fin (b+1) → F) (i : Fin (b+1)) : (assemble v).coeff i = v i := by
  rw [assemble,finset_sum_coeff,Finset.sum_eq_single i]
  · rw [coeff_monomial,if_pos rfl]
  · intro j _ ne
    rw [coeff_monomial,if_neg (show (j : ℕ) ≠ (i : ℕ) from fun h => ne (Fin.ext h))]
  · simp

theorem rebuild (P : Polynomial F) (h : P.natDegree ≤ b) :
    assemble (fun i : Fin (b+1) => P.coeff i) = P := by
  apply sub_eq_zero.mp
  apply (zero_iff ((natDegree_sub_le _ _).trans (max_le (assemble_deg _) h))).mpr
  intro i
  rw [coeff_sub,read,sub_self]

def num (v : Col b → F) := assemble (fun i => v (.inl i))

def den (v : Col b → F) := assemble (fun i => v (.inr i))

def encode (b : ℕ) (N D : Polynomial F) (j : Col b) : F :=
  Sum.elim (fun i : Fin (b+1) => N.coeff i) (fun i : Fin (b+1) => D.coeff i) j

def system (b : ℕ) (P Q : Polynomial F) : Matrix (Row b) (Col b) F :=
  .of fun i j => Sum.elim (fun k : Fin (b+1) => shift Q i k) (fun k : Fin (b+1) => -shift P i k) j

theorem system_eval (P Q : Polynomial F) (v : Col b → F) (i : Row b) :
    (system b P Q *ᵥ v) i = (num v * Q - den v * P).coeff i := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,coeff_sub,
    coeff_prod (num v) Q (assemble_deg _) i,coeff_prod (den v) P (assemble_deg _) i]
  simp only [system,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,num,den,read,
    neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem cross {P Q N D : Polynomial F} (hq : Q ≠ 0) (hd : D ≠ 0) :
    algebraMap (Polynomial F) (Aux F) P / algebraMap (Polynomial F) (Aux F) Q =
      algebraMap (Polynomial F) (Aux F) N / algebraMap (Polynomial F) (Aux F) D ↔
      N * Q = D * P := by
  rw [div_eq_div_iff (aux_map_ne hq) (aux_map_ne hd),← map_mul,← map_mul,
    (IsFractionRing.injective (Polynomial F) (Aux F)).eq_iff]
  rw [mul_comm P,eq_comm]

/-- Existence uses the semantic height bound. No representative or
coefficient from this proof is used as an input wire. -/
theorem exists_solution {P Q : Polynomial F} (hq : Q ≠ 0)
    (small : ht (algebraMap (Polynomial F) (Aux F) P / algebraMap (Polynomial F) (Aux F) Q) ≤ b) :
    ∃ v : Col b → F, v ≠ 0 ∧ system b P Q *ᵥ v = 0 := by
  obtain ⟨N,D,hd,eq,dn,dd⟩ := aux_ht_le_iff.mp small
  refine ⟨encode b N D,?_,?_⟩
  · intro z
    exact hd ((zero_iff dd).mpr (fun i => congrFun z (.inr i)))
  · have n : num (encode b N D) = N := rebuild N dn
    have d : den (encode b N D) = D := rebuild D dd
    funext i
    rw [system_eval,n,d,(cross hq hd).mp eq,sub_self,coeff_zero]
    rfl

theorem den_ne {P Q : Polynomial F} (hq : Q ≠ 0) {v : Col b → F}
    (nz : v ≠ 0) (eq : num v * Q = den v * P) : den v ≠ 0 := by
  intro z
  rw [z,zero_mul] at eq
  have n := (mul_eq_zero.mp eq).resolve_right hq
  apply nz
  funext j
  cases j with
  | inl i =>
    rw [← read (fun i => v (.inl i)) i]
    exact congrArg (fun p : Polynomial F => p.coeff i) n |>.trans (coeff_zero i)
  | inr i =>
    rw [← read (fun i => v (.inr i)) i]
    exact congrArg (fun p : Polynomial F => p.coeff i) z |>.trans (coeff_zero i)

/-- Every nonzero solution represents the intended quotient. -/
theorem recover {P Q : Polynomial F} (hq : Q ≠ 0)
    (dp : P.natDegree ≤ 2*b) (dq : Q.natDegree ≤ 2*b)
    {v : Col b → F} (nz : v ≠ 0) (sol : system b P Q *ᵥ v = 0) :
    den v ≠ 0 ∧
    algebraMap (Polynomial F) (Aux F) P / algebraMap (Polynomial F) (Aux F) Q =
      algebraMap (Polynomial F) (Aux F) (num v) / algebraMap (Polynomial F) (Aux F) (den v) := by
  have deg : (num v * Q - den v * P).natDegree ≤ 3*b := by
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_mul_le_of_le (assemble_deg _) dq).trans (by omega))
      ((natDegree_mul_le_of_le (assemble_deg _) dp).trans (by omega))
  have eq : num v * Q = den v * P := by
    apply sub_eq_zero.mp
    apply (zero_iff deg).mpr
    intro i
    rw [← system_eval,sol]
    rfl
  have hd := den_ne hq nz eq
  exact ⟨hd,(cross hq hd).mpr eq⟩

end AuxPoly

open Matrix

variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    {r : ℕ} {f : Fin r → J} {g : Fin r → K}
    {M : Matrix J K F} {G : Matrix K J F}

theorem Elim.Valid.missing (v : Elim.Valid M G f g)
    (nontriv : ∃ x, x ≠ 0 ∧ M *ᵥ x = 0) : ∃ j, j ∉ Set.range g := by
  obtain ⟨x,nz,z⟩ := nontriv
  by_contra! all
  have right_zero : Elim.right M G = 0 := by
    ext i j
    obtain ⟨a,rfl⟩ := all j
    exact v.col a i
  have fixed : Elim.right M G *ᵥ x = x := by
    rw [Elim.right,Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,z,
      Matrix.mulVec_zero,sub_zero]
  rw [right_zero,Matrix.zero_mulVec] at fixed
  exact nz fixed.symm

theorem Elim.Valid.null_col (v : Elim.Valid M G f g) (eq : M * G * M = M)
    {j : K} (hj : j ∉ Set.range g) :
    (Elim.right M G).col j ≠ 0 ∧ M *ᵥ (Elim.right M G).col j = 0 := by
  constructor
  · intro z
    have u : Elim.right M G j j = 1 := by
      simp [Elim.right,Matrix.mul_apply,v.suppCol j hj]
    exact one_ne_zero (u.symm.trans (congrFun z j))
  · rw [Elim.mul_right_col,Elim.residual,eq,sub_self]
    rfl

end SymbolicRank
