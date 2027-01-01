import FastLDMI.Window.Epoch.Settle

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

def budget (n b r : ℕ) := (2048+543*r)*(n+1)^2*b +
  price n b*((n+1)^2*(397+Nat.log 2 n))

theorem expenses {n b r order boot capital drive settle stock spent₀ spent₁ g : ℕ}
    (p : 0 < b) (k : g ≤ 131*n^2)
    (o : order ≤ 50*(n+1)^2) (s : boot ≤ 1200*(n+1)^2)
    (c : capital ≤ coefficient n b * (n+1)^2)
    (h : paid n b (depth n) spent₀ spent₁ stock g capital drive)
    (q : settle + spent₁ ≤ 543*(r*(n+1)^2*b) + 40*(n+1)^2 + 30) :
    order+boot+drive+settle+60 ≤ budget n b r := by
  have x : (n+1)^2 ≤ (n+1)^2*b := Nat.le_mul_of_pos_right _ p
  have a : 1 ≤ (n+1)^2 := Nat.succ_le_of_lt (by positivity)
  have y : price n b * (g + Gain.limit n + depth n*(n+1)+(n+1)^2)
      + price n b * (n+1)^2 ≤ price n b*((n+1)^2*(397+Nat.log 2 n)) := by
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    unfold Gain.limit depth
    ring_nf
    omega
  have j := c.trans (Nat.mul_le_mul_right _ (price_le n b))
  unfold paid at h
  rw [budget,show (2048+543*r)*(n+1)^2*b =
    2048*((n+1)^2*b) + 543*(r*(n+1)^2*b) by ring]
  omega

def cross (v : Axis V) (u₀ : Axis (H V)) (β : MM.Bank) (h : 0 < b) (mate : V → V)
    (t : Finset V) (c u : ℤ) (x : Store V K) (X : Matrix V V K) (order : List V) :=
  let o := Reporter.number (Index.ofAxis u₀) v.len order
  let y := boot v u₀ t x X
  let z := tripper v u₀ β h mate o.value t c u (depth v.len) 0 y.value
  let a := Ride.settle v β h z.value.2
  (⟨(z.value.1,a.value),o.cost+y.cost+z.cost+a.cost+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.mul,.add,.write,.write,.write,.write]⟩ :
      Result (ℤ × Store V K × Session.Capsule V K))

theorem cross_ok (cfg : Batched.Batch β ε γ N v.len b) (u₀ : Axis (H V))
    (e : License P Y R t c θ x L u) (p : Loaded v Y R order (depth v.len) x X)
    (g₁ : ∀ i, Canopy.Before n Y R x i 0) (h : v.len+1 ≤ b*b) :
    let z := cross v u₀ β cfg.pos P.mate t c u x X order
    let r := Session.rate γ ε N
    Completed P Y R t c θ x L u z.value.1 (543*(r*(v.len+1)^2*b)) z.value.2 ∧
      z.cost ≤ budget v.len b r := by
  obtain ⟨q,a⟩ := Reporter.number_ok (Index.ofAxis u₀) p.order_ok
  obtain ⟨w,m,g⟩ := boot_ok cfg.pos u₀ p
    (show Ride.Entry P Y R t c θ x L n 0 from ⟨e.entry.cache,e.entry.clear,e.entry.active,g₁⟩)
  obtain ⟨y,f⟩ := tripper_ok cfg u₀ p.order_ok e (begin_ok w e.positive)
  rw [sub_zero] at f
  obtain ⟨z,k⟩ := return_ok cfg y h
  dsimp only [cross]
  rw [q]
  exact ⟨z,expenses cfg.pos (by rw [v.length_eq];apply gauge_le) a m g f k⟩

end Epoch

end
end FastLDMI.Gliding
