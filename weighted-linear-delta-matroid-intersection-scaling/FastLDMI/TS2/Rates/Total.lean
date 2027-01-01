import FastLDMI.TS2.Rates.Plain

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Rates
open Numeric.Dispatch Scaling
set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {N a m h c E T n k l i b r u v f M H L C D : ℕ}
  {δ γ ε : ℝ} {q : Global.Arithmetic δ}

def layers (N : ℕ) := 100000000*(depth N+1)^2
def calls (N L : ℕ) := 10000000000000000*layers N*L
def total (N L : ℕ) := 10000001*layers N*calls N L

theorem layers_pos (N : ℕ) : 0 < layers N := by unfold layers;positivity
theorem calls_ge (N L : ℕ) : L ≤ calls N L :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (layers_pos _))

theorem plane (N v a c : ℕ) (g : L ≤ u) :
    full N v a (fee u a c) (L*span a c) ≤
      layers N*((a+1)*v+10000001*u*mass a c) := by
  change layers N*(a+1)*(v+fee u a c+L*span a c) ≤ _
  rw [mul_assoc (layers N),volume]
  apply Nat.mul_le_mul_left
  have h := Nat.mul_le_mul_left (a+1) (Nat.mul_le_mul_right (span a c) g)
  unfold fee
  linarith only [h]

theorem Account.plain (x : Account q N h C L) (m : ℕ) :
    full N (block m) (block m) (plainE L m) (plainT L m) ≤
      1000000000000000*layers N*L*mass m 0 := by
  have a : (block m+1)*block m ≤ L*mass (block m) 0 :=
    (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans ((sq (block m+1)).ge.trans
      ((area _ _).trans (Nat.le_mul_of_pos_left _ (by have := x.coins;omega))))
  refine (plane N (block m) (block m) 0 (show L ≤ 1000*L by omega)).trans ?_
  apply le_trans (b:=layers N*(10000001001*L*mass (block m) 0))
  · exact Nat.mul_le_mul_left _ (by linarith only [a])
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (block_mass m 0))).trans
  ring_nf
  omega

end Rates
end
end FastLDMI.TS2
