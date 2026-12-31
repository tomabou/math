import Rank2.Fast.Vector

/-! Low precision identities. No division is needed for the Newton
doubling from a denominator with constant coefficient 1. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
variable {p q r : K[X]}

def Agree (m : ℕ) (p q : K[X]) := ∀ i, i < m → p.coeff i = q.coeff i

def cut (m : ℕ) (p : K[X]) := poly (vec m p)

theorem agree_cut (m : ℕ) (p : K[X]) : Agree m (cut m p) p :=
  fun i hi => coeff_poly _ ⟨i,hi⟩

theorem cut_short (m : ℕ) (p : K[X]) : Short m (cut m p) := poly_short _

theorem Agree.mono (h : Agree m p q) (hn : n ≤ m) : Agree n p q :=
  fun _ hi => h _ (hi.trans_le hn)

theorem Agree.trans (h : Agree m p q) (h' : Agree m q r) : Agree m p r :=
  fun i hi => (h i hi).trans (h' i hi)

theorem Agree.symm (h : Agree m p q) : Agree m q p := fun i hi => (h i hi).symm

theorem Agree.vec_eq (h : Agree m p q) : vec m p = vec m q :=
  funext fun i => h i.val i.isLt

theorem Agree.mul_right (h : Agree m p q) (r : K[X]) : Agree m (p*r) (q*r) := by
  intro i hi
  rw [coeff_mul,coeff_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have := Finset.mem_antidiagonal.mp ha
  rw [h _ (by omega)]

theorem Agree.mul_left (h : Agree m p q) (r : K[X]) : Agree m (r*p) (r*q) := by
  rw [mul_comm r p,mul_comm r q]
  exact h.mul_right r

theorem Agree.mul {s : K[X]} (h : Agree m p q) (h' : Agree m r s) : Agree m (p*r) (q*s) :=
  (h.mul_right r).trans (h'.mul_left q)

theorem Agree.sub_right (h : Agree m p q) (r : K[X]) : Agree m (r-p) (r-q) := by
  intro i hi
  rw [coeff_sub,coeff_sub,h _ hi]

theorem agree_double (h : Agree n (p*q) 1) :
    Agree (2*n) (p * (q * (1+1-p*q))) 1 := by
  let r := 1-p*q
  have he : p * (q * (1+1-p*q)) = 1-r*r := by unfold r; ring
  have hr (i : ℕ) (hi : i < n) : r.coeff i = 0 := by
    simp [r,h i hi]
  intro i hi
  rw [he,coeff_sub,coeff_mul,sub_eq_self]
  refine Finset.sum_eq_zero fun a ha => ?_
  have hsum := Finset.mem_antidiagonal.mp ha
  by_cases hl : a.1 < n
  · rw [hr _ hl,zero_mul]
  · rw [hr a.2 (by omega),mul_zero]

def improve (m : ℕ) (p q : K[X]) := cut m (q * cut m (1+1-cut m (p*q)))

theorem improved (h : Agree n (p*q) 1) :
    Agree (2*n) (p * improve (2*n) p q) 1 := by
  apply Agree.trans _ (agree_double h)
  apply Agree.mul_left
  apply (agree_cut _ _).trans
  apply Agree.mul_left
  apply (agree_cut _ _).trans
  exact (agree_cut _ _).sub_right _

theorem transfer (h : Agree n (p*q) 1) (g : Agree n (p*r) 1) : Agree n q r := by
  have hs := (g.mul_left q).symm.trans (show Agree n (q * (p*r)) (p*q*r) from by
    rw [← mul_assoc,mul_comm q p]
    exact fun _ _ => rfl)
  simpa using hs.trans (h.mul_right r)

end Rank2.Fast

