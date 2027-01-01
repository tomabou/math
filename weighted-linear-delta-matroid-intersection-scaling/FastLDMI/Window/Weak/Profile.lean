import FastLDMI.Window.Weak.Growth

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Tier
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n m b κ : ℕ} {θ c : ℤ} {x y : Store V K} {P : Book V K} {Y : Bin V K}
  {L M : Polar.Change V K} {t : Finset V} {g : V → V} {A : Matrix V V K}

namespace Weak
open Patch Conform Tier.Sectional Total
variable {z : Store V K} {i j h : V} {W : Polar.Change V K}
  {B X : Matrix V V K} {R : V → Prop} {D : Decision V K}
  {u : ℤ} {s : Scan.State (Polar.H V) K} {a d N : ℕ} {F : Finset V}
  {v : Axis V} {β : MM.Bank} {ε γ : ℝ}

open Scaling Envelope

def multiplier (γ ε : ℝ) := ((10:ℝ)^28+1)*(2+(enhanced γ ε+1))

theorem profile (p : Flight.Fleet β ε γ) (h : 0 < N) :
    Profile (fare γ ε N) N 2 (multiplier γ ε) ε := by
  have x := p.fast.pos
  have y := p.sign
  have t := (Profile.fixed 1 N).plus (Profile.ceil h (enhanced_pos x ε).le y) h
  have s := ((Profile.fixed (10^28) N).times t h).times ((Profile.bit N).power 2) h
  have r := s.mono (enlarged x y h)
  norm_num [multiplier,max_eq_right y] at r ⊢
  exact r

theorem positive (γ ε : ℝ) (N : ℕ) : 0 < fare γ ε N := by unfold fare;omega

theorem dominates (γ ε : ℝ) (N : ℕ) : Flight.rate γ ε N ≤ fare γ ε N :=
  Nat.le_add_right _ _

end Weak

end
end FastLDMI.Gliding
