import NR15.Flag.ReplayWork
/-! An integer envelope for a flag sweep, before the fast
rectangular product factor. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Replay
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h K L u a b v : ℕ} {δ T : ℝ}
    {ι : Type}


def labour (r l : ℕ) := 3*((r+2)*(logFactor r+1))+(l+1)*(2*r)
def terms (j r m l u v : ℕ) :=
  j*r+m+(1+(logFactor m+1)*(m+(labour r l*m +
    (l+1)*(10*j*r+18*u*v))))

structure Bound (j r m l u v L K : ℕ) : Prop where
  length : logFactor m+1 ≤ L
  work : logFactor r+1 ≤ L
  test : l+1 ≤ L
  block : (r+2)*(m+1) ≤ K
  probe : j*r ≤ K
  debt : u*v ≤ K

namespace Bound
variable (s : Bound j r m l u v L K)
include s

theorem pos : 0 < L := (Nat.succ_pos _).trans_le s.work

theorem depth : m+1 ≤ K :=
  (Nat.le_mul_of_pos_left _ (by omega : 0 < r+2)).trans s.block

theorem core : labour r l*m ≤ 5*(L*K) := by
  calc
    _ ≤ (3*((r+2)*L)+L*(2*(r+2)))*m := by
      unfold labour
      gcongr
      · exact s.work
      · exact s.test
      · omega
    _ = 5*(L*((r+2)*m)) := by ring
    _ ≤ 5*(L*K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left _ (Nat.le_succ m)).trans s.block))

theorem inside : m+(labour r l*m+(l+1)*(10*j*r+18*u*v)) ≤ 34*(L*K) := by
  have a := s.core
  have b : m ≤ L*K := (Nat.le_of_succ_le s.depth).trans (Nat.le_mul_of_pos_left _ s.pos)
  have e : (l+1)*(10*j*r+18*u*v) ≤ 28*(L*K) := by
    rw [Nat.mul_assoc 10,Nat.mul_assoc 18,← Nat.mul_assoc 28,Nat.mul_comm 28,
      Nat.mul_assoc]
    have y := s.probe
    have z := s.debt
    apply Nat.mul_le_mul s.test;omega
  omega

theorem count : terms j r m l u v ≤ L*L*(64*K) := by
  have b := Nat.mul_le_mul s.length s.inside
  have h : K ≤ L*(L*K) := (Nat.le_mul_of_pos_left _ s.pos).trans
    (Nat.le_mul_of_pos_left _ s.pos)
  rw [Nat.mul_left_comm L 34] at b
  have y := s.probe
  have z := s.depth
  unfold terms
  rw [Nat.mul_assoc L L _,Nat.mul_left_comm L 64,Nat.mul_left_comm L 64]
  omega

end Bound
end NR15.Flag.Aux.Replay

