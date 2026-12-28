import GMP.Near.Scale.Open

/-!
# Charging the masks and the owner-specific thresholds
-/

namespace GMP.Near.Scale

def mass (b N Z : ℕ) := (N+1)*b^99+Z

variable {b N Z d k P L H : ℕ} {u : Tiny.Shape}

theorem charge (hb : 0 < b) (hk : k ≤ 99) : N*b^k ≤ mass b N Z :=
  (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right hb hk)).trans (Nat.le_add_right _ _)

theorem lower (_hb : 0 < b) : b ≤ mass b N Z :=
  (Nat.le_self_pow (by decide : (99:ℕ) ≠ 0) b).trans
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos N)).trans (Nat.le_add_right _ _))

theorem masks (hb : 0 < b) (hu : u.2 ≤ d*b) (hp : P+1 ≤ d*b)
    (hl : L ≤ d*b^17) :
    b*Tiny.rebuilding u N L P ≤ ((d+1)^6+1)*mass b N Z := by
  have x : L+1 ≤ (d+1)*b^17 := by
    have := Nat.one_le_pow 17 _ hb
    rw [Nat.succ_mul]
    omega
  have y : Tiny.cells u ≤ ((d+1)*b)^4 := by
    unfold Tiny.cells Tiny.unitSize
    exact Nat.pow_le_pow_left (by rw [Nat.succ_mul]; omega) _
  have z : P+1 ≤ (d+1)*b := hp.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  rw [Tiny.rebuilding,Nat.mul_succ,Nat.succ_mul]
  refine Nat.add_le_add ?_ (lower hb)
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ x)
    (Nat.mul_le_mul y z))).trans ?_
  rw [show b*(N*((d+1)*b^17)*(((d+1)*b)^4*((d+1)*b))) =
    (d+1)^6*(N*b^23) by ring]
  exact Nat.mul_le_mul_left _ (charge hb (by decide))

theorem lines (hb : 0 < b) (hk : k ≤ d*b) (hp : P ≤ d*b) (A : ℕ) :
    b*(A+N*k*(A+P)) ≤ (A+d*(A+d))*mass b N Z := by
  have y : A+P ≤ (A+d)*b := by
    have := Nat.le_mul_of_pos_right A hb
    rw [Nat.add_mul]
    omega
  rw [Nat.mul_add b A,Nat.add_mul A,Nat.mul_comm b A]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (lower hb)) ?_
  have w := Nat.mul_le_mul_left b (Nat.mul_le_mul (Nat.mul_le_mul_left N hk) y)
  refine w.trans ?_
  rw [show b*(N*(d*b)*((A+d)*b))=d*(A+d)*(N*b^3) by ring]
  exact Nat.mul_le_mul_left _ (charge hb (by decide))

end GMP.Near.Scale
