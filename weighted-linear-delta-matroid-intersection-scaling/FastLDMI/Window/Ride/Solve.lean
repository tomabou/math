import FastLDMI.Window.Ride.Budget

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

theorem ride_ok (cfg : Batched.Batch β ε γ N v.len b) (u₀ : Axis (H V))
    (e : Permit P Y R t c θ x L n d) (p : Loaded v Y R order d x X)
    (h : d ≤ b*b) :
    let z := ride v u₀ β cfg.pos P.mate t c d x X order
    let r := Session.rate γ ε N
    Outcome P Y R t c θ x L d z.value.1 (34*(r*(v.len+1)^2*b)) z.value.2 ∧
      z.cost ≤ budgeted v.len b r := by
  obtain ⟨q,a⟩ := Reporter.number_ok (Index.ofAxis u₀) p.order_ok
  obtain ⟨w,m,g⟩ := boot_ok cfg.pos u₀ p e.entry
  obtain ⟨y,f⟩ := drive_ok cfg u₀ p.order_ok e (zero_add _) w
  rw [Nat.cast_zero,sub_zero] at y f
  obtain ⟨z,k⟩ := settle_ok cfg y h
  dsimp only [ride]
  rw [q]
  exact ⟨z,bound_expenses cfg.pos (h.trans cfg.width) a m g f k⟩

end Ride

end
end FastLDMI.Gliding
