import Rank2.Eliminate.Cache

/-! Syntactic coefficient arithmetic, including convolution. -/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate.U
open Polynomial

def neg (p : U) : U := compress ⟨p.size, fun i => .neg (p.atD i)⟩
def add (p q : U) : U :=
  compress ⟨max p.size q.size, fun i => .add (p.atD i) (q.atD i)⟩

def total (f : ℕ → Tm) : ℕ → Tm
  | 0 => .zero
  | d+1 => .add (total f d) (f d)

def mul (p q : U) : U :=
  compress ⟨p.size + q.size, fun i =>
    total (fun j => .mul (p.atD j) (q.atD (i-j))) (i+1)⟩

def power (q : U) : ℕ → U
  | 0 => const .one
  | r+1 => (power q r).mul q

variable {K : Type} [Field K]

theorem sum (x : ℕ → K) (f : ℕ → Tm) (d : ℕ) :
    (total f d).eval x = ∑ i ∈ Finset.range d, (f i).eval x := by
  induction d with
  | zero => simp [total,Tm.eval]
  | succ d ih => rw [total,Tm.eval,ih,Finset.sum_range_succ]

@[simp] theorem poly_neg (x : ℕ → K) (p : U) :
    p.neg.poly x = -p.poly x := by
  rw [neg,poly_compress]
  apply pack
  · intro i
    simp only [Tm.eval,coeff_neg,coeff]
  · intro i hi
    rw [coeff_neg,gone hi,neg_zero]

@[simp] theorem poly_add (x : ℕ → K) (p q : U) :
    (p.add q).poly x = p.poly x + q.poly x := by
  rw [add,poly_compress]
  apply pack
  · intro i
    simp only [Tm.eval,coeff_add,coeff]
  · intro i hi
    rw [coeff_add,gone (max_le_iff.mp hi).1,gone (max_le_iff.mp hi).2,add_zero]

@[simp] theorem poly_mul (x : ℕ → K) (p q : U) :
    (p.mul q).poly x = p.poly x * q.poly x := by
  rw [mul,poly_compress]
  apply pack
  · intro i
    rw [sum,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (p.poly x).coeff a * (q.poly x).coeff b)]
    simp only [coeff,Tm.eval]
  · intro i hi
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ hab
    have he : a+b = i := Finset.mem_antidiagonal.mp hab
    by_cases ha : p.size ≤ a
    · rw [gone ha,zero_mul]
    · rw [gone (show q.size ≤ b by omega),mul_zero]

@[simp] theorem poly_power (x : ℕ → K) (p : U) (d : ℕ) :
    (p.power d).poly x = (p.poly x)^d := by
  induction d with
  | zero => simp [power,Tm.eval]
  | succ d ih => rw [power,poly_mul,ih,pow_succ]

end Rank2.Synth.Eliminate.U
