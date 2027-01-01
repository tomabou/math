import FastLDMI.Window.Ride.Blank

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

theorem initial_bound (n b : ℕ) :
    let r := Cost.price (Reporter.tariff b)
    r*(23*(n+n+1)^2) + r*(12*(n+n+1)*1) ≤
      coefficient n b * (n+1)^2 := by
  dsimp only [coefficient,Cost.price,Reporter.tariff,Carry.price,unit]
  ring_nf
  omega

theorem first_day (v : Axis V) (t : Finset V) (c : ℤ) (x : Store V K)
    (e : Bank (H V) K) (b : ℕ) :
    fund (display x t) (cold e) x t c (Reporter.tariff b) ≤
      coefficient v.len b * (v.len+1)^2 := by
  unfold fund credit Total.effort
  apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Bound.reserve_le _ _ _ _)) _)
  rw [Total.zero,show Fintype.card (H V) = v.len+v.len by rw [v.length_eq];simp [H]]
  exact initial_bound v.len b

def boot (v : Axis V) (u₀ : Axis (H V)) (t : Finset V)
    (x : Store V K) (X : Matrix V V K) :=
  let τ := Carry.start v X
  let j := Reporter.setup u₀ x.m x.q (τ.value.now x.m) t
  let y := blank u₀ j.value
  (⟨⟨plate x,τ.value,y.value⟩,τ.cost+j.cost+y.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.write,.write,.write,.write,.write,.write]⟩ : Result (Cab V K))

end Ride

end
end FastLDMI.Gliding
