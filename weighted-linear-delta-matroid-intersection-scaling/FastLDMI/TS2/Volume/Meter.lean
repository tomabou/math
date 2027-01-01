import FastLDMI.TS2.Volume.Size

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Volume

open Scaling Rates
variable {V : Type} [Fintype V] {C : Finset V} {N v w a E T b n d m : ℕ}

def plan (v a : ℕ) := 10000*(v+1)*(count a+1)

def run (N a E T : ℕ) := 50*(Rates.depth N+1) + 500*(a+1)^2 +
  13+12*count a+Clock.bill (Rates.depth N) T (count a)+ Moves.fee E (count a)

def trace (N v a E T : ℕ) := 1000+plan v a+run N a E T+500*(a+1)^2

def block (d a w E T : ℕ) := (d+1)^2*(a+1)*(w+E+T)

theorem times {i j : ℕ} (h : m ≤ 1024*(d+1)*(a+1)) (pi : i ≤ d+1)
    (pj : j ≤ w+E+T) : i*j*(m+1) ≤ 1025*block d a w E T := by
  have s : m+1 ≤ 1025*(d+1)*(a+1) := by
    have t : 0 < (d+1)*(a+1) := by positivity
    rw [mul_assoc] at h ⊢
    omega
  calc
    _ ≤ (d+1)*(w+E+T)*(1025*(d+1)*(a+1)) := Nat.mul_le_mul (Nat.mul_le_mul pi pj) s
    _ = _ := by unfold block;ring

theorem small_units (h : a+2 ≤ E) :
    (d+1) * (a+1)^2 ≤ block d a w E T := by
  calc
    _ = (d+1)*(a+1)*(a+1) := by ring
    _ ≤ _ := by
      unfold block
      apply Nat.mul_le_mul
      · exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
      omega

end Volume

end
end FastLDMI.TS2
