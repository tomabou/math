import FastLDMI.Window.Flight.Root

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Flight
open Patch Foil DTree Total Watch Ride Canopy
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D : Decision V K} {order : List V} {κ : ℕ}
  {z₁ : Trace (H V)} {r : H V → ℕ} {α : H V}
  {E E' : Data (H V) K} {a a' : Papers (H V) K} {s s₀ : State (H V) K}
  {p : Keys (H V)} {g : Notebook (H V) K} {U : Sheet (H V) K}
  {τ τ' : Carry.Ledger V K} {β : MM.Bank} {ε γ : ℝ} {N : ℕ} {o : Setup P Y x L t c θ}
  {J₀ : Result (ResultOf V K)}

variable {y₀ y₁ : Cab V K}

variable {a₀ k₀ k₁ : ℕ} {W : Polar.Change V K}variable {u₁ u₂ : Session.Capsule V K}
variable {out out' : Output V K} {a₁ : Layering.View V K} {fee : ℕ}

def stamp (N fee : ℕ) := 10000000000000000000*(fee+(2+Nat.log 2 (4*N))^2)

def unitFee (N n b fee : ℕ) := stamp N fee * (n+1)^2 * b

theorem price_growth (n b L : ℕ) (h : 0 < b) :
    200000000000000000*(b+1+L) * ((n+1)^2*(16+L)) ≤
      5000000000000000000*(2+L)^2 * (n+1)^2 * b := by
  have v : b+1+L ≤ b*(2+L) := by
    have : L ≤ b*L := Nat.le_mul_of_pos_left _ h
    rw [Nat.mul_add];omega
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 200000000000000000 v))
  ring_nf; omega

theorem growth (n b N : ℕ) (m : n ≤ N) (h : 0 < b) :
    coefficient n b*((n+1)^2*(16+Nat.log 2 n)) ≤
      5000000000000000000*(2+Nat.log 2 (4*N))^2 * (n+1)^2 * b := by
  apply le_trans _ (price_growth n b _ h)
  unfold coefficient
  rw [Nat.log2_eq_log_two]
  gcongr <;> first | exact Nat.log_mono_right (by omega) | omega

theorem tax_bound (n b N fee : ℕ) (m : n ≤ N) (h : 0 < b) :
    4+12*(n+1)+tax n b fee+20+80 ≤ unitFee N n b fee := by
  have w : (n+1)^2 ≤ (n+1)^2*b := Nat.le_mul_of_pos_right _ h
  have a := growth n b N m h
  dsimp only [tax,Layering.allowance,budgeted,unitFee,stamp]
  ring_nf at w a ⊢
  omega

end Flight

end
end FastLDMI.Gliding
