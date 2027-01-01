import FastLDMI.Window.Tiles.Attach

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Tiles
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry

open Recode Cells
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {v : Axis V} {k n N κ d r : ℕ} {e : Fin k → V} {g : V → Fin k}
  {b : Axis (Fin k)} {a : V ≃ Fin n} {C D : Finset V} {i j : V}
  {P : Arbor.Input V K} {x y z : Store V K}
  {B L : Matrix V V K} {A : Matrix (Fin k) (Fin k) K}
  {c : Session.Capsule (Fin k) K}

variable {h : 0 < k} {M : Buffer k K} {f : V → K} {l : List (Fin k)}

variable {p : Ship.Packet V K} {m : ℕ} {γ ε : ℝ}
  {A₀ : Matrix (Fin p.box.n) (Fin p.box.n) K}

theorem wrap_cost (w : k+1 ≤ N) (o : n+1 ≤ N) (q : N ≤ m^2) (h : 0 < k) :
    (n/k+1)*Shelf.budget γ ε N k ≤ 6*Epoch.rate γ ε N * N * m * (k+1) := by
  calc
    _ ≤ (N/k+1)*(2*Epoch.rate γ ε N*(k+1)*(k+1)*m) := by
      exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.div_le_div_right (by omega)))
        (Ship.big w q (le_refl _))
    _ = 2*Epoch.rate γ ε N * ((N/k+1)*(k+1)) * m * (k+1) := by ring
    _ ≤ 2*Epoch.rate γ ε N * (3*N) * m * (k+1) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (div_chunk h w)))
    _ = _ := by ring

def allowance (γ ε : ℝ) (N m k : ℕ) :=
  100000*(Epoch.rate γ ε N + 1)*N*m*(k+1)

theorem bill (w : k+1 ≤ N) (o : n+1 ≤ N) (q : N ≤ m^2) (h : 0 < k) :
    5000*N*(k+1)+(n/k+1)*Shelf.budget γ ε N k + 100 ≤ allowance γ ε N m k := by
  have t := wrap_cost (γ:=γ) (ε:=ε) w o q h
  have e := Nat.mul_le_mul_right (k+1) (Nat.le_mul_of_pos_right N
    (show 0 < m by nlinarith))
  have j := Nat.le_mul_of_pos_right N (Nat.succ_pos k)
  unfold allowance
  ring_nf at t e j ⊢
  omega

theorem unit (w : k+1 ≤ N) (q : N ≤ m^2) :
    Ship.tariff γ ε N k + 100 + allowance γ ε N m k ≤ Ship.unit γ ε N m*(k+1) := by
  have t := Ship.amount (γ:=γ) (ε:=ε) w q
  unfold allowance Ship.unit
  ring_nf at t ⊢
  omega

end Tiles

end
end FastLDMI.Gliding
