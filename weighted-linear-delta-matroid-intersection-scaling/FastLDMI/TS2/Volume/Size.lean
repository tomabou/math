import FastLDMI.TS2.Planner.Emit

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Volume

open Scaling Rates
variable {V : Type} [Fintype V] {C : Finset V} {N v w a E T b n d m : ℕ}

def count (a : ℕ) := 64*a*(bits a+2)

theorem charge {K : Type} [DecidableEq V] [Field K] {x : Bed V K} {P : Input V K}
    {L : Matrix V V K} (s : Surface P (Isle.inside C) x L) (h : C.card = a) :
    Ledger.charge C x.m (Small.sons C x.m) ≤ count a := by
  subst a
  exact Ledger.base s

theorem tree [DecidableEq V] (h : C.card = a) : Ledger.cost C ≤ count a := by
  subst a
  exact Ledger.tree C

theorem small (p : 0 < a) (h : a ≤ 12*N) : count a ≤ cap N a := by
  have y : a < 2^(4+bits N) := by
    rw [pow_add]
    have := bits_cover N
    omega
  have e := mt (bits_test p (4+bits N)).mpr y.not_ge
  have z : 64*(bits a+2) ≤ 1024*(depth N+1) := by
    unfold Rates.depth largeLimit
    have := bits_pos N
    omega
  rw [count,mul_right_comm]
  exact Nat.mul_le_mul z (Nat.le_succ a)

theorem short (p : 0 < a) (h : a ≤ 12*N) : count a ≤ 2^depth N := by
  have t : count a ≤ 64*(12*N)*(26*N) := by
    unfold count
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (by have := bits_le p;omega)
  have u := bits_cover N
  calc
    _ ≤ _ := t
    _ ≤ 2^15*N*N := by linarith [Nat.zero_le (N*N)]
    _ ≤ 2^15*2^bits N*2^bits N := by gcongr <;> omega
    _ = 2^(15+bits N+bits N) := by rw [pow_add, pow_add]
    _ ≤ _ := by
      exact Nat.pow_le_pow_right (by decide) (by unfold Rates.depth largeLimit; have := bits_pos N;omega)

end Volume

end
end FastLDMI.TS2
