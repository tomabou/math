import NR53.MaskedMinimum
import NR53.LaunchCost

/-! Convert a pair of scalar price arrays to a prescribed clock.
A single scan takes the greatest positive increase, including a zero sentinel. -/
set_option autoImplicit false
namespace NR53.Ordinary
open Finset Skew Skew.Hubs Front
variable {F : Type} [Field F] [DecidableEq F] {r p m : ℕ} {I : Type*}
  {A B : Mat F r p} {L N : Prices r m} {w : Fin p → ℤ}
  {J K : Selection p} {S T : Selection r} {u v : Mem ℤ}

section

def horizon (r : ℕ) (u v : Mem ℤ) := scan 0 (fun i w => max w (v i-u i).toNat) r

def increase (r : ℕ) (u v : Mem ℤ) (M : ℕ) :=
  tab 0 r (fun i => (u i + (M:ℤ) - v i).toNat)
def climb (r : ℕ) (u v : Mem ℤ) (l : Mem Bool) (a : Key F) : PointJob F :=
  let M := horizon r u v
  (raised a.1 r l a.2 (increase r u v M),M,r)

end

end NR53.Ordinary
