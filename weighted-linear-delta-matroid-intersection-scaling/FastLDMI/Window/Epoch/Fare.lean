import FastLDMI.Window.Epoch.Post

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

def price (n b : ℕ) := coefficient n b + premium n b + 1400

def paid (n b d old new stock gauge capital cost : ℕ) : Prop :=
  cost + old + price n b * stock ≤ capital + new +
    price n b * (gauge + Gain.limit n + d*(n+1) + (n+1)^2) + 40

theorem price_le (n b : ℕ) : coefficient n b ≤ price n b := by
  unfold price
  omega

theorem last {r g k ℓ : ℕ} (h : ℓ ≤ Gain.limit n)
    (j : k ≤ g + terminal (n+n) (Reporter.tariff b) + 40) :
    paid n b d r r ℓ κ g k := by
  have a := Nat.mul_le_mul_left (price n b) h
  have u := (Ride.term n b).trans (Nat.mul_le_mul_right _ (price_le n b))
  unfold paid
  rw [Nat.mul_add (price n b),Nat.mul_add (price n b),Nat.mul_add (price n b)]
  omega

theorem done (v : Axis V) (r d b k : ℕ)
    (j : k ≤ capital b E y t c y₀ + terminal (Fintype.card (H V)) (Reporter.tariff b) + 40) :
    paid v.len b d r r (Gain.stock v.len F y.m) (gauge E y t F y₀.doc)
      (capital b E y t c y₀) k := by
  rw [v.length_eq]
  rw [show Fintype.card (H V) = Fintype.card V + Fintype.card V by simp [H]] at j
  exact last (Gain.stock_bound _ _) j

theorem join {n b d a i w v s₀ s₁ c₀ c₁ c₂ r₀ r₁ r₂ g₀ g₁ u k k' : ℕ}
    (p : s₀ + w ≤ s₁) (j : g₁ + i ≤ g₀)
    (q : a + k' + c₁ + r₀ + 40 ≤ c₀ + r₁ + coefficient n b * (n+1+w))
    (r : k ≤ k' + 30*(n+1))
    (f : u + c₂ ≤ c₁ + premium n b * (n+1+i) + 1040*(n+1) + 60)
    (h : paid n b d r₁ r₂ s₁ g₁ c₂ v) :
    paid n b (d+1) r₀ r₂ s₀ g₀ c₀ (a+k+u+v+80) := by
  have z := Nat.mul_le_mul_left (price n b) p
  have y := Nat.mul_le_mul_left (price n b) j
  have aw := Nat.mul_le_mul_right w (price_le n b)
  have ai := Nat.mul_le_mul_right i (show premium n b ≤ price n b from by unfold price;omega)
  unfold paid at h ⊢
  rw [Nat.succ_mul]
  rw [Nat.mul_add] at z y q f
  rw [Nat.mul_add (price n b),Nat.mul_add (price n b),Nat.mul_add (price n b)] at h ⊢
  rw [Nat.mul_add (price n b)]
  have u₁ : price n b * (n+1) =
      coefficient n b * (n+1) + premium n b * (n+1) + 1400*(n+1) := by
    unfold price
    ring
  omega

end Epoch

end
end FastLDMI.Gliding
