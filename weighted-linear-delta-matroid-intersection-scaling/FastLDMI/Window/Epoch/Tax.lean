import FastLDMI.Window.Epoch.Terminal

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Epoch
open Cruise SpanRun Ride Transit Signal Load
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open DTree (Index)
open Patch Foil Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j k : V} {F J t : Finset V} {m : V → V} 
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}
variable {a : V → Star.Kind} {l : ℤ} {H' : V → Prop}

variable {E E' : Data (H V) K} {α η ξ : H V} {r₀ : H V → Record (H V)}
  {a₁ a₂ : Papers (H V) K} {C₁ C₂ : Clerk (H V) K} {p₀ : Bank (H V) K}
  {ρ : V → V → Result K}

variable {τ τ' : Carry.Ledger V K} {y₀ y₁ : Cab V K}

variable {σ : V → V} {j₀ k₀ : ℤ}

variable {o : Setup P Y x L t c θ} {s₀ : State (H V) K}
    {G : Notebook (H V) K} {p₂ : Keys (H V)} {U : Sheet (H V) K}
    {J₀ : Result (ResultOf V K)} {A₁ : Clerk (H V) K × (H V → Bool)}
    {β : MM.Bank} {ε γ : ℝ} {N : ℕ}

variable {z₂ z₃ : Trace (H V)} {A₀ B₀ : Finset (V × V)}

variable [DecidableEq K]

variable {N₁ : Polar.Change V K} {y₂ : Cab V K} {e₀ : Bool}
open Flight (Begin)

variable {d₀ : ℕ} {W : Polar.Change V K} {E₁ : Data (H V) K}

open Canopy Tier.Sectional Conform
variable {h : V} {q : V → ℤ} {C : Finset V} {p : Twig V K} {d₁ : ℕ}

open Flight (Action)
variable {a₃ : Layering.View V K} {fee : ℕ} {k₁ : ℕ}

variable {out : Output V K} {o₀ : Result (Output V K)} {u₁ : Flight.Output V K}

def tax (n b fee : ℕ) := 60*Flight.tax n b fee

theorem side (n b : ℕ) : price n b ≤ 2*coefficient n b := by
  unfold price premium Carry.price coefficient
  rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  have p : Nat.log 2 n ≤ Nat.log 2 ((n+n)+(n+n)) := Nat.log_mono_right (by omega)
  omega

theorem charge (n b r : ℕ) : budget n b r ≤ 60*budgeted n b r := by
  have g : price n b * ((n+1)^2*(397+Nat.log 2 n)) ≤
      60 * (coefficient n b * ((n+1)^2*(16+Nat.log 2 n))) := by
    apply le_trans (Nat.mul_le_mul_right _ (side n b))
    ring_nf
    omega
  unfold budget budgeted
  ring_nf at g ⊢
  omega

theorem due (n b fee : ℕ) :
    let l := Layering.allowance n b fee
    let r := fee+600
    l + budget n b r + (l+50) + 60 + 543*(r*(n+1)^2*b) ≤ tax n b fee := by
  have h := charge n b (fee+600)
  dsimp only [tax,Flight.tax]
  omega

theorem light (n b fee : ℕ) :
    let l := Layering.allowance n b fee
    let r := fee+600
    l + budgeted n b r + (l+50) + 60 + 34*(r*(n+1)^2*b) ≤ tax n b fee := by
  dsimp only [tax,Flight.tax]
  omega

theorem cheap (n b N fee : ℕ) (m : n ≤ N) (h : 0 < b) :
    4+12*(n+1)+tax n b fee+80+80 ≤ 60*Flight.unitFee N n b fee := by
  have := Flight.tax_bound n b N fee m h
  unfold tax
  omega

end Epoch

end
end FastLDMI.Gliding
