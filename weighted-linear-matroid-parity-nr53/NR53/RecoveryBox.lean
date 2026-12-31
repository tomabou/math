import NR53.RecoveryArea
import NR53.PoolTags

/-! Common dimensions for a heavy child, the remaining rows and all remaining axes. The estimates leave three extra positions for a pivot and two gates. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Contacts
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq I]
  {S Y : H → Finset I} {M : Finset I} {x y : H}

variable {F : Type} [Field F] {a c d m N : ℕ}

structure Box (a c d m N : ℕ) : Prop where
  one : 0 < m
  le : m ≤ N
  rows : a ≤ m
  light : c + 1 ≤ m
  rest : d ≤ N

def areaAt (a c d N : ℕ) := a*d+(c+1)*N

omit [Fintype H] in
theorem box (M : Finset I) (S Y : H → Finset I) (x : H) :
    Box (heavy M Y x).card (light M S Y x).card (fringe S Y x).card
      (mass M) (width I) :=
  ⟨mass_pos M,ambient M,(card_le_card inter_subset_right).trans (Nat.le_succ _),
    Nat.succ_le_succ (card_le_card inter_subset_right),
    (card_le_univ _).trans (Nat.le_succ _)⟩

structure Prefix (a c d N : ℕ) (z : Force.Heavy F) : Prop where
  heavy : z.a ≤ a
  tail : z.b ≤ N
  rows : z.c ≤ c+3
  cols : z.d ≤ d+3

namespace Prefix
variable {z : Force.Heavy F} (t : Prefix a c d N z) (w : Box a c d m N)
include t w

omit [Field F] in
theorem bounds : z.a+z.c+1 ≤ 8*m ∧ 64*z.spread ≤ 640*N := by
  obtain ⟨_,_,_,_,_⟩ := w
  obtain ⟨_,_,_,_⟩ := t
  unfold Force.Heavy.spread
  omega

omit [Field F] in
theorem area : z.area ≤ 40*areaAt a c d N := by
  have h := t.rows
  have y := t.tail
  have p := t.cols
  have u := t.heavy
  obtain ⟨l,k,r,v,e⟩ := w
  have i : z.c+1 ≤ 4*(c+1) := by omega
  have j : z.b+z.c+1 ≤ 5*N := by omega
  have n : z.d+1 ≤ 5*N := by omega
  unfold Force.Heavy.area areaAt
  rw [add_assoc z.a,add_mul (z.a)]
  have x := Nat.mul_le_mul u (show z.d+1 ≤ d+4 by omega)
  have b := Nat.mul_le_mul i n
  have g := Nat.mul_le_mul j i
  nlinarith [Nat.zero_le (a*d)]

end Prefix

structure Sides (a c d N : ℕ) (l r : Substitute.Pool F) : Prop where
  same : r.n = l.n
  small : l.n ≤ 4*(c+1)
  left : l.t ≤ a+c+l.n
  right : r.t ≤ N+r.n
  onlyOne : l.t ≤ c+l.n ∨ r.t ≤ d+r.n

namespace Sides
variable {l r : Substitute.Pool F} (t : Sides a c d N l r) (w : Box a c d m N)
include t w

omit [Field F] in
theorem bounds :
    l.n + l.n ≤ 8*m ∧ l.t ≤ 8*m ∧ r.t ≤ 8*N ∧
      l.n + l.n ≤ 8*(c+1) := by
  obtain ⟨_,_,_,_,_⟩ := w
  obtain ⟨_,_,_,_,_⟩ := t
  omega

omit [Field F] in
theorem area : l.t*r.t ≤ 40*areaAt a c d N := by
  obtain ⟨p,u,q,h,s⟩ := t
  obtain ⟨_,_,_,_,_⟩ := w
  unfold areaAt
  rcases s with v|v
  · have a₁ := Nat.mul_le_mul (show l.t ≤ 5*(c+1) by omega) (show r.t ≤ 5*N by omega)
    nlinarith [Nat.zero_le (a*d)]
  · have a₁ := Nat.mul_le_mul (show l.t ≤ a+5*(c+1) by omega)
      (show r.t ≤ d+4*(c+1) by omega)
    nlinarith [Nat.zero_le (a*d)]

end Sides

end NR53.Recovery
