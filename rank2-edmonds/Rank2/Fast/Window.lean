import Rank2.Fast.Newton

/-! The scaled remainder tree uses a suffix of the numerator series.
Moving to a child amounts to multiplying by the sibling polynomial and
retaining the upper half of the coefficient window. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
variable {p q r : K[X]}
variable {N : ℕ}

def line (x : K) : K[X] := 1-C x*X
def kernel (z : Fin n → K) : K[X] := ∏ i, line (z i)
def slice (N n : ℕ) (p : K[X]) : Fin n → K := fun i => p.coeff (N-n+i.val)
def back (a : Fin N → K) : K[X] := poly (fun i => a i.rev)

theorem kernel_one (z : Fin n → K) : (kernel z).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [kernel,eval_prod,line]

theorem kernel_deg (z : Fin n → K) : (kernel z).natDegree ≤ n := by
  apply (natDegree_prod_le ..).trans
  calc
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ =>
      (natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_mul_le ..).trans (by simp)))
    _ = _ := by simp

theorem kernel_half (z : Fin (2*n) → K) (i : Fin 2) :
    kernel z = kernel (fun j => z (half i j)) * kernel (fun j => z (half i.rev j)) := by
  rw [kernel,halve]
  fin_cases i
  · rfl
  · rw [mul_comm]; rfl

def tailIndex (n : ℕ) (i : Fin n) : Fin (2*(2*n)) := ⟨n+i.val,by omega⟩

theorem transfer_window (h : 2*n ≤ N) (i : Fin n) (p q : K[X]) (hq : q.natDegree ≤ n) :
    (cut (2*n) (poly (slice N (2*n) p)) * cut (2*n) q).coeff (n+i.val) =
      (p*q).coeff (N-n+i.val) := by
  rw [((agree_cut _ _).mul (agree_cut _ _)) _ (show n+i.val < 2*n by omega)]
  have hex : q = ∑ j : Fin (n+1), C (q.coeff j.val) * X^j.val := by
    exact (short_of_degree (Nat.lt_succ_of_le hq)).encode.symm
  rw [hex]
  rw [Finset.mul_sum,Finset.mul_sum,finsetSum_coeff,finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc,← mul_assoc,coeff_mul_X_pow',coeff_mul_X_pow',ite_eq_left (by omega),
    ite_eq_left (by omega),coeff_mul_C,coeff_mul_C,poly_peek,peek,dite_eq_left (by omega)]
  simp only [slice]
  congr 2
  omega

theorem leaf_coeff (z : K) (he : Agree N (p * line z) q) {i : ℕ} (hi : i < N) :
    p.coeff i = ∑ j ∈ Finset.range (i+1), q.coeff (i-j)*z^j := by
  induction i with
  | zero =>
    have hh := he 0 hi
    simpa [line,mul_sub,← mul_assoc] using hh
  | succ i ih =>
    have hh := he (i+1) hi
    rw [line,mul_sub,mul_one,← mul_assoc,coeff_sub,coeff_mul_X,coeff_mul_C] at hh
    rw [Finset.sum_range_succ',Nat.sub_zero,pow_zero,mul_one]
    simp only [Nat.add_sub_add_right,pow_succ,← mul_assoc,← Finset.sum_mul]
    rw [← ih (by omega)]
    exact (sub_eq_iff_eq_add.mp hh).trans (add_comm ..)

theorem last_value (z : K) (hn : 1 ≤ N) (a : Fin N → K)
    (he : Agree N (p * line z) (back a)) :
    p.coeff (N-1) = value a z := by
  rw [leaf_coeff z he (by omega), Nat.sub_add_cancel hn,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : N-1-i.val = i.rev.val := by simp [Fin.rev]; omega
  rw [hi,back,coeff_poly,Fin.rev_rev]

end Rank2.Fast

