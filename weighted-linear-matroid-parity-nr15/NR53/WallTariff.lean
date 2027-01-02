import NR53.WallBoundsRead
import NR53.Charge

/-! A local bound in terms of support size, child count and physical crossing cells. The logarithm covers the scalar proportionality tests. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
open Ordinary.HI.Capture
variable {F X : Type} [Field F] [DecidableEq F] {i j k l : ℕ} {ι : Type*}
open UMP.Shell.Chain UMP.Shell.Chain.Probe
open Static Static.Records Static.Records.Plan Static.Join

open NR53.Shell (addr)
open UMP.Shell.Border

def measure (a s c e : ℕ) :=
  (a+1)*(s+1)+(a+1)*c+e
def tariff (a s c e l : ℕ) := 3000*measure a s c e*l
def sumCosts (g h u m s c x y l : ℕ) :=
  (2*m+2+s+c*(2*g+2)) +
  (x+2*m+2) + ((h+1)*(2*m+2)+y +
    (u*((2*(2*m+2)+1)*l) + 2*(2*m+2)*(u+1)))

theorem sumCosts_bound {a s c e h u m x y z l : ℕ}
    (mh : m ≤ 5*s) (xh : x ≤ 2*(25*e+3*m)) (yh : y ≤ x)
    (hh : h ≤ a) (uh : u ≤ 2*a+1) (zh : z ≤ 50*l) (lh : 1 ≤ l) :
    sumCosts a h u m s c x y z ≤ tariff a s c e l := by
  let r := a+1
  let t := s+1
  have mr : 2*m+2 ≤ 10*t := by unfold t;omega
  have l₁ : t ≤ r*t := Nat.le_mul_of_pos_left _ (by unfold r;omega)
  have l₂ : r*t ≤ r*t*l := Nat.le_mul_of_pos_right _ lh
  have l₄ : r*c ≤ r*c*l := Nat.le_mul_of_pos_right _ lh
  have l₅ : e ≤ e*l := Nat.le_mul_of_pos_right _ lh
  have m₁ : m ≤ 5*t := by unfold t;omega
  have s₁ : s ≤ t := by unfold t;omega
  have v : (h+1)*(2*m+2) ≤ 10*(r*t) := by
    refine (Nat.mul_le_mul (show h+1 ≤ r from Nat.succ_le_succ hh) mr).trans_eq ?_
    ring
  have k : u*((2*(2*m+2)+1)*z) + 2*(2*m+2)*(u+1) ≤ 2180*(r*t*l) := by
    have b : u ≤ 2*r := by unfold r;omega
    have d : u+1 ≤ 2*r := by unfold r;omega
    have f : 2*(2*m+2)+1 ≤ 21*t := by unfold t at *;omega
    calc
      _ ≤ 2*r*((21*t)*(50*l))+2*(10*t)*(2*r) :=
        Nat.add_le_add (Nat.mul_le_mul b (Nat.mul_le_mul f zh))
          (Nat.mul_le_mul (Nat.mul_le_mul_left 2 mr) d)
      _ = 2100*(r*t*l)+40*(r*t) := by ring
      _ ≤ _ := by omega
  have f : c*(2*a+2) = 2*(r*c) := by unfold r;ring
  have g : tariff a s c e l = 3000*(r*t*l+r*c*l+e*l) := by
    unfold tariff measure r t;ring
  rw [g,sumCosts,f]
  omega

end NR53.Ladder.Wall
