import NR15.Flag.Passage
import Mathlib.Tactic.Ring

/-! Integer choices and rounded estimates in LF8. No overlap, mark or
retirement counts are used to choose the multiplicative block size. -/
set_option autoImplicit false
namespace NR15.Flag
open Finset

namespace Dimensions
variable {x y n M L k p c w : ℕ}

def stride (x y M L : ℕ) := min x y / (M*L)

/-- An analysis parameter, used only in the cost bound. -/
def copies (d L c p : ℕ) := c + 1 + p / (L*d)

structure Large (x y M L : ℕ) : Prop where
  pos : 0 < M
  scale : 0 < L
  lo : M*L ≤ min x y
  hi : min x y ≤ M*M

theorem Large.positive (h : Large x y M L) : 0 < stride x y M L :=
  Nat.div_pos h.lo (Nat.mul_pos h.pos h.scale)

theorem first : M*L*stride x y M L ≤ min x y := Nat.mul_div_le _ _

theorem Large.last (h : Large x y M L) : min x y ≤ 2*M*L*stride x y M L := by
  let v := min x y
  let a := M * L
  have e := Nat.mod_add_div v a
  have e' := Nat.mod_lt v (show 0 < a from Nat.mul_pos h.pos h.scale)
  have e'' : a ≤ a*(v/a) := Nat.le_mul_of_pos_right _ h.positive
  rw [mul_assoc 2 M L, mul_assoc 2 (M*L)]
  change v ≤ 2*(a*(v/a))
  omega

theorem Large.fit (h : Large x y M L) :
    stride x y M L * stride x y M L ≤ min x y := by
  have a := Nat.le_mul_of_pos_right M h.scale
  have b : stride x y M L ≤ M := by
    refine Nat.le_of_mul_le_mul_left ?_ h.pos
    exact (Nat.mul_le_mul_right _ a).trans (first.trans h.hi)
  exact (Nat.mul_le_mul_right _ (b.trans a)).trans first

theorem rounded (hl : 0 < L) {d : ℕ} (hd : 0 < d)
    (m : L*w ≤ L*c+p) : w ≤ copies d L c p * d := by
  have a := Nat.mod_add_div p (L*d)
  have b := Nat.mod_lt p (Nat.mul_pos hl hd)
  have u : L*c ≤ L*(c*d) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hd)
  apply Nat.le_of_mul_le_mul_left _ hl
  rw [copies,add_mul,add_mul,one_mul,mul_add,mul_add,← mul_assoc L (p/(L*d)) d,
    mul_right_comm L (p/(L*d)) d]
  omega

theorem area (hx : x ≤ n) (hy : y ≤ n) : x*y ≤ n * min x y := by
  rcases le_total x y with a|a
  · rw [min_eq_left a,mul_comm x y]
    exact Nat.mul_le_mul_right _ hy
  · rw [min_eq_right a]
    exact Nat.mul_le_mul_right _ hx

theorem Large.fine (h : Large x y M L) (hx : x ≤ n) (hy : y ≤ n) :
    x*y*(p / (L*stride x y M L)) ≤ 2*n*M*p := by
  let d := stride x y M L
  let b := p / (L*d)
  calc
    _ ≤ n * min x y * b := Nat.mul_le_mul_right b (area hx hy)
    _ ≤ n * (2*M*L*d) * b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.last)
    _ = 2*n*M*(L*d*b) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

theorem Large.charge (h : Large x y M L) (hx : x ≤ n) (hy : y ≤ n) (hk : k ≤ M*L) :
    x*((copies (stride x y M L) L c p+2)*y + 2*k*stride x y M L)
      ≤ x*y*(c+5) + 2*n*M*p := by
  let d := stride x y M L
  have room : k*d ≤ y := (Nat.mul_le_mul_right _ hk).trans
    (first.trans (min_le_right _ _))
  calc
    _ = x*y*(c+3) + 2*x*(k*d) + x*y*(p/(L*d)) := by unfold copies; dsimp [d]; ring
    _ ≤ x*y*(c+3) + 2*x*y + 2*n*M*p :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ room) _) (h.fine hx hy)
    _ = _ := by ring

/-- One dot product per output entry, with lists of nonzero indices. -/
theorem direct (hx : x ≤ n) (hy : y ≤ n) (h : min x y ≤ M*L)
    (hl : 0 < L) (m : L*w ≤ L*c+p) :
    x*y*(w+1) ≤ x*y*(c+1) + n*M*p := by
  have a : L*(x*y*w) ≤ L*(x*y*c + n*M*p) := by
    calc
      _ = x*y*(L*w) := by ring
      _ ≤ x*y*(L*c+p) := Nat.mul_le_mul_left _ m
      _ = L*(x*y*c) + x*y*p := by ring
      _ ≤ L*(x*y*c) + n*(M*L)*p := Nat.add_le_add_left
        (Nat.mul_le_mul_right _ ((area hx hy).trans (Nat.mul_le_mul_left n h))) _
      _ = _ := by ring
  have b := Nat.le_of_mul_le_mul_left a hl
  rw [mul_add,mul_add,mul_one]
  omega

end Dimensions
end NR15.Flag
