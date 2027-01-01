import FastLDMI.Window.Ride.Drive

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Ride
open Patch Foil DTree Total Watch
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

variable {a₀ k₀ k₁ : ℕ} {W : Polar.Change V K}

def fare (n b d old new stock capital cost : ℕ) : Prop :=
  cost + old + coefficient n b * stock ≤
    capital + new + coefficient n b * (Gain.limit n + d*(n+1)+(n+1)^2) + 20

theorem fare_last {n b d a l o c : ℕ}
    (h : l ≤ Gain.limit n) (j : a ≤ c + terminal (n+n) (Reporter.tariff b) + 20) :
    fare n b d o o l c a := by
  unfold fare
  rw [Nat.mul_add (coefficient n b),Nat.mul_add (coefficient n b)]
  have q := Nat.mul_le_mul_left (coefficient n b) h
  have w := term n b
  omega

theorem last_paid (v : Axis V) (a d b l : ℕ) (h :
    a ≤ capital b E y t c y₀ + terminal (Fintype.card (H V)) (Reporter.tariff b) + 20) :
    fare v.len b d l l (Gain.stock v.len F y.m) (capital b E y t c y₀) a := by
  rw [v.length_eq]
  rw [show Fintype.card (H V) = Fintype.card V + Fintype.card V by simp [H]] at h
  exact fare_last (Gain.stock_bound _ _) h

theorem fare_step {n b d a i w v s₀ s₁ c₀ c₁ r₀ r₁ r₂ : ℕ}
    (p : s₀ + w ≤ s₁)
    (q : a + i + c₁ + r₀ + 40 ≤ c₀ + r₁ + coefficient n b * (n+1+w))
    (h : fare n b d r₁ r₂ s₁ c₁ v) :
    fare n b (d+1) r₀ r₂ s₀ c₀ (a+i+v+40) := by
  have z := Nat.mul_le_mul_left (coefficient n b) p
  unfold fare at h ⊢
  rw [Nat.mul_add] at z q
  rw [Nat.succ_mul]
  rw [Nat.mul_add (coefficient n b),Nat.mul_add (coefficient n b)] at h ⊢
  rw [Nat.mul_add (coefficient n b)]
  omega

end Ride

end
end FastLDMI.Gliding
