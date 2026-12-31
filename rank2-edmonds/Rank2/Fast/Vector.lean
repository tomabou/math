import Rank2.Fast.Contract

/-! Little-endian coefficient arrays, with all accesses to padding
represented explicitly. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
variable {p q : K[X]}

def poly (a : Fin n → K) : K[X] := ∑ i, C (a i) * X^i.val
def vec (n : ℕ) (p : K[X]) : Fin n → K := fun i => p.coeff i.val
def Short (n : ℕ) (p : K[X]) := ∀ j, n ≤ j → p.coeff j = 0
def peek (a : Fin n → K) (j : ℕ) := if h : j < n then a ⟨j,h⟩ else 0

theorem coeff_poly (a : Fin n → K) (i : Fin n) : (poly a).coeff i.val = a i := by
  simp only [poly,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj]
  simp

theorem poly_short (a : Fin n → K) : Short n (poly a) := by
  intro j hj
  rw [poly,finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => by rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]

theorem poly_peek (a : Fin n → K) (j : ℕ) : (poly a).coeff j = peek a j := by
  unfold peek
  split
  next h => exact coeff_poly a ⟨j,h⟩
  next h => exact poly_short a j (by omega)

@[simp] theorem vec_poly (a : Fin n → K) : vec n (poly a) = a := funext (coeff_poly a)

theorem Short.read (hp : Short n p) (j : ℕ) : peek (vec n p) j = p.coeff j := by
  unfold peek
  split
  · rfl
  · exact (hp _ (by omega)).symm

theorem Short.encode (hp : Short n p) : poly (vec n p) = p := by
  ext j
  rw [poly_peek,hp.read]

theorem Short.mono (hp : Short n p) (hn : n ≤ m) : Short m p :=
  fun _ h => hp _ (hn.trans h)

theorem Short.mul (hp : Short n p) (hq : Short m q) : Short (n+m) (p*q) := by
  intro j hj
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun r hr => ?_
  have h := Finset.mem_antidiagonal.mp hr
  by_cases ha : n ≤ r.1
  · rw [hp _ ha,zero_mul]
  · rw [hq _ (by omega),mul_zero]

theorem short_of_degree (h : p.natDegree < n) : Short n p :=
  fun _ hl => coeff_eq_zero_of_natDegree_lt (h.trans_le hl)

theorem eval_poly (a : Fin n → K) (x : K) : (poly a).eval x = value a x := by
  simp [poly,value,eval_finsetSum]

def block (a : Fin (k*n) → K) (i : Fin k) : Fin n → K :=
  fun j => a (finProdFinEquiv (i,j))

theorem blocks (a : Fin (k*n) → K) :
    poly a = ∑ i : Fin k, poly (block a i) * X^(n*i.val) := by
  unfold poly
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [block,finProdFinEquiv_apply_val,pow_add,mul_assoc]

def blend (a : Fin (k*n) → K) (z : K) : Fin n → K :=
  fun j => ∑ i : Fin k, z^i.val * block a i j

theorem poly_blend (a : Fin (k*n) → K) (z : K) :
    poly (blend a z) = ∑ i : Fin k, C (z^i.val) * poly (block a i) := by
  ext j
  rw [finsetSum_coeff]
  by_cases hj : j < n
  · rw [show j = (⟨j,hj⟩ : Fin n).val from rfl,coeff_poly]
    simp only [blend,coeff_C_mul,poly_peek,peek,hj,↓reduceDIte]
  · rw [poly_short _ _ (by omega)]
    exact (Finset.sum_eq_zero fun i _ =>
      by rw [coeff_C_mul,poly_short _ _ (by omega),mul_zero]).symm

end Rank2.Fast

