import FastLDMI.Execution.Control.Classify
import FastLDMI.Numeric.Dynamic.Setup

/-! The dispatcher receives the actual cutoff in the setup certificate. A cubic bound covers it and every intermediate zone guard, independently of the degree. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Numeric.Dynamic Evaluation
variable {A B C : Type} {m n b a i j t u v D N R L M Q : ℕ}

open Numeric.Dynamic.Margin

def spanRoom (n : ℕ) := 40000000*(n+1)^3

theorem cutoff_bound {s : Settings} (h : Chosen n D 300 s) :
    s.2.2.2.2 ≤ spanRoom n := by
  have p := h.bound.pos
  have d := h.bound.degree
  have a := Nat.le_self_pow (by decide : 2 ≠ 0) s.1
  have e := Nat.le_self_pow (by decide : 2 ≠ 0) s.2.1
  have w : s.2.1 ≤ 16*n := by
    have := h.size
    have := h.bound.small
    omega
  have z : s.2.2.1 ≤ 600*n := by
    have := h.ratio
    have := Scaling.bits_le p
    omega
  have r : s.2.2.2.1 ≤ 2*n := by
    apply (Nat.pow_le_pow_iff_left d.ne').mp
    rw [mul_pow]
    exact h.roof.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow d.ne' _))
  rw [h.cut,threshold,stretch]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left 256
    (Nat.mul_le_mul_left 8 (Nat.mul_le_mul z r))) w).trans ?_
  unfold spanRoom
  ring_nf
  omega

theorem cutoff_zone {s : Settings} (h : Chosen n D 300 s) (r : t ≤ n) :
    Safe (spanRoom n) (Prog.makeZone n) (n,s.1,s.2.2.2.2,t) :=
  make_safe h.bound.pos h.size r (by unfold spanRoom;ring_nf;omega)
    (by unfold spanRoom;ring_nf;omega) (cutoff_bound h)

end FastLDMI.Steps.Arithmetic
