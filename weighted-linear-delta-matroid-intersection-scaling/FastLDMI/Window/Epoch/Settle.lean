import FastLDMI.Window.Epoch.Drive
import FastLDMI.Window.Epoch.Discharge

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

structure Completed (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K)
    (u j : ℤ) (k : ℕ) (y : Store V K × Session.Capsule V K) : Prop where
  bound : j ≤ u
  end_pt : j = u ∨ ¬ Stopped y.1.m (tight y.1.q y.1.B) t
  steps : ∃ M A, Trip P Y R t c θ x L j y.1 M A ∧
    ∀ X, (y.2 X).Ensures (· = X * A⁻¹) k

theorem return_ok (cfg : Batched.Batch β ε γ N v.len b)
    (a : Ended P Y R t c θ x L u b (depth v.len) order j₀ y₀) (h : v.len+1 ≤ b*b) :
    let z := Ride.settle v β cfg.pos y₀
    let r := Session.rate γ ε N
    let w := 543*(r*(v.len+1)^2*b)
    Completed P Y R t c θ x L u j₀ w z.value ∧
      z.cost + spent v.len b r y₀ ≤ w + 40*(v.len+1)^2 + 30 := by
  obtain ⟨d,E,F,y,M,p,t₀⟩ := a.endAt
  have u₁ := p.turns
  unfold depth at u₁
  obtain ⟨g,l,o⟩ := Carry.long_finish_ok cfg p.paid (by omega) h
  obtain ⟨m,r⟩ := Layering.Tables.external_ok v y.m
    (Carry.finish v β cfg.pos y₀.ledger y.m).value.1
  dsimp only [Ride.settle,spent]
  rw [p.top,show (plate y).m = y.m from rfl]
  refine ⟨?_,?_⟩
  · rw [m,g,←p.mask]
    exact ⟨p.bound,t₀,M,_,p.trip,o⟩
  dsimp only [steps,List.length_cons,List.length_nil]
  omega

theorem begin_ok (p : Vehicle P Y R t c θ x L b order 0 (depth v.len)
    (display x t) ∅ x y₀) (e : 0 ≤ u) :
    Road P Y R t c θ x L u b (depth v.len) (depth v.len) order 0 (display x t) ∅ x L y₀ := by
  refine ⟨p.toReady,?_,by rw [p.turns,zero_add],e,fun _ => initial v⟩
  obtain ⟨M,q⟩ := p.treks
  have h : y₀.ledger.operator x.m = 1 := by
    generalize  y₀.ledger.operator x.m = A at q
    cases q
    rfl
  rw [h]
  exact .zero

end Epoch

end
end FastLDMI.Gliding
