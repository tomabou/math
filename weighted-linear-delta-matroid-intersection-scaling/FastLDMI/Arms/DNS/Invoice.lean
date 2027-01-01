import FastLDMI.Arms.DNS.Layout
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Numerical budget for one split, including dynamic deletion -/

def rate (k : ℕ) := 10000000000*(k+1)

theorem rate_big (k : ℕ) : 10000000000 ≤ rate k := by unfold rate;omega

theorem raw_bill {M m r b t k : ℕ}
    (u : r ≤ m) (c : b+t = m) (n : 0 < b) (w : m ≤ M) :
    4*unit k m*b+(28+28*m+12*r)+(12+16*b+(14+12*b)*t) +
      (4+100*(M+1)*(k+2)*b)+30 ≤ rate k*M*b := by
  have M₀ : 0 < M := by omega
  have t₀ : t ≤ M := by omega
  have j : M ≤ M*b := Nat.le_mul_of_pos_right _ n
  have l : b*t ≤ M*b := by rw [mul_comm b t];gcongr
  have x : 4*unit k m*b ≤ 4*(3*trialRate k*(2*M))*b := by
    unfold unit
    gcongr
    omega
  have y : 100*(M+1)*(k+2)*b ≤ 100*(2*M)*(k+2)*b := by
    gcongr;omega
  have z : 4*(3*trialRate k*(2*M))*b + 100*(2*M)*(k+2)*b + 1000*(M*b) ≤
      rate k*M*b := by
    unfold rate trialRate
    ring_nf;omega
  have d : (28+28*m+12*r)+(12+16*b+(14+12*b)*t)+4+30 ≤ 1000*(M*b) := by nlinarith
  omega

theorem invoice {M m r b t k : ℕ}
    {a j d y p q : ℕ} (u : r ≤ m) (c : b+t = m) (n : 0 < b) (w : m ≤ M)
    (f : a+q+unit k m*1 ≤ p+4*unit k m*b)
    (e : j ≤ 28+28*m+12*r)
    (z : d ≤ 12+16*b+(14+12*b)*t)
    (h : y ≤ 4+100*(M+1)*(k+2)*b) :
    a+j+d+y+30+q ≤ p+rate k*M*b := by
  have v := raw_bill (k := k) u c n w
  omega

end FastLDMI.Arms.DNS
