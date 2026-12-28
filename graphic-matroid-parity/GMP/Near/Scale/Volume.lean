import GMP.Near.Scale.State

/-!
# Eliminating the number of sampled vertices

The registration term pays for the part of the graph arising
from the quotient by the sampling period. The rectangle term
loses a square of the jump base.
-/

namespace GMP.Near.Scale

open GMP.Near.Bins GMP.Near.Aggregate

def resource (n R M b : ℕ) := M*Near.width n + (R+1)*b^99*jump n^2

variable {k n R M b t C : ℕ} {s : Source k} {p : Method k} {r : Aggregate.Axes}
    {N : Network} {z : Depot}

theorem sampled (hb : 0 < b) : jump n^2*b^99 ≤ period n b := by
  rw [Nat.mul_comm,period]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hb (by decide))
    (Nat.pow_le_pow_right (jump_pos _) (by decide))

theorem amortized (hb : 0 < b) (n L : ℕ) :
    (L/period n b)*jump n^2*b^99 ≤ L := by
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (sampled hb)).trans (Nat.div_mul_le_self _ _)

theorem graph_charge (hb : 0 < b)
    (h : t ≤ C*(R+M*Near.width n/period n b+1)*jump n^2) :
    t*b^99 ≤ C*resource n R M b := by
  refine (Nat.mul_le_mul_right (b^99) h).trans ?_
  rw [Nat.mul_assoc C,Nat.mul_assoc C]
  apply Nat.mul_le_mul_left
  rw [show R+M*Near.width n/period n b+1 = M*Near.width n/period n b+(R+1) by omega,
    Nat.add_mul,Nat.add_mul,resource,Nat.mul_right_comm (R+1)]
  exact Nat.add_le_add_right (amortized hb _ _) _

theorem pad (_hb : 0 < b) (n R M : ℕ) : b^99 ≤ resource n R M b := by
  have lo := Nat.le_mul_of_pos_left (b^99) (Nat.succ_pos R)
  have hi := Nat.le_mul_of_pos_right ((R+1)*b^99) (pow_pos (jump_pos n) 2)
  exact lo.trans (hi.trans (Nat.le_add_left _ _))

structure Parameters (s : Source k) (b : ℕ) : Prop where
  positive : 0 < b
  base : s.1.2.2.1 = jump s.1.1
  stride : s.1.2.2.2 = period s.1.1 b

def rowsCost (s : Source k) (b : ℕ) := resource s.1.1 s.1.2.1 s.2.2.size b

theorem Parameters.mass (h : Parameters s b) (data : Formed p C s r N)
    (fileOK : Records (feed N.g r) (file z)) :
    Scale.mass b (owners (file z)) (Bins.length z) ≤ (2*C+2)*rowsCost s b := by
  have bound := data.count
  rw [h.base,h.stride] at bound
  have first := graph_charge h.positive bound
  have second := data.registrations
  rw [Nat.mul_assoc] at second
  have third := second.trans (Nat.mul_le_mul_left C
    (show _ ≤ rowsCost s b from Nat.le_add_right _ _))
  have extra := pad h.positive s.1.1 s.1.2.1 s.2.2.size
  have size : Bins.length z = N.g.2.2.size := fileOK.length
  have len : owners (file z) = count N.g+1 := fileOK.labels.count
  simp only [Scale.mass,len,size,rowsCost,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at first third ⊢
  omega

end GMP.Near.Scale
