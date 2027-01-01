import FastLDMI.Window.Ride.Settle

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

def budgeted (n b r : ℕ) := (2048+34*r)*(n+1)^2*b +
  coefficient n b*((n+1)^2*(16+Nat.log 2 n))

theorem bound_expenses {n b d r order boot capital drive settle stock spent₀ spent₁ : ℕ}
    (p : 0 < b) (k : d ≤ 10*(n+1))
    (o : order ≤ 50*(n+1)^2) (s : boot ≤ 1200*(n+1)^2)
    (c : capital ≤ coefficient n b * (n+1)^2)
    (h : fare n b d spent₀ spent₁ stock capital drive)
    (q : settle + spent₁ ≤ 34*(r*(n+1)^2*b) + 40*(n+1)^2 + 30) :
    order+boot+drive+settle+50 ≤ budgeted n b r := by
  have x : (n+1)^2 ≤ (n+1)^2*b := Nat.le_mul_of_pos_right _ p
  have a : 1 ≤ (n+1)^2 := Nat.succ_le_of_lt (by positivity)
  have y : coefficient n b * (Gain.limit n + d*(n+1)+(n+1)^2)
      + coefficient n b * (n+1)^2 ≤ coefficient n b*((n+1)^2*(16+Nat.log 2 n)) := by
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ k) _) _) _)
    unfold Gain.limit
    exact le_of_eq (by ring)
  unfold fare at h
  rw [budgeted,show (2048+34*r)*(n+1)^2*b =
    2048*((n+1)^2*b) + 34*(r*(n+1)^2*b) by ring]
  omega

def ride (v : Axis V) (u₀ : Axis (H V)) (β : MM.Bank) (h : 0 < b) (mate : V → V)
    (t : Finset V) (c : ℤ) (d : ℕ) (x : Store V K) (X : Matrix V V K) (order : List V) :=
  let o := Reporter.number (Index.ofAxis u₀) v.len order
  let y := boot v u₀ t x X
  let z := drive v u₀ β h mate o.value t d c y.value
  let a := settle v β h z.value.2
  (⟨(z.value.1,a.value),o.cost+y.cost+z.cost+a.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.write,.write,.write,.write]⟩ :
      Result (ℕ × Store V K × Session.Capsule V K))

end Ride

end
end FastLDMI.Gliding
