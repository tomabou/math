import FastLDMI.Window.Epoch.Saturate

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

theorem reorient (e : Reshape P Y R x y A) (a : ∀ i, Before n Y R x i d) :
    ∃ d', ∀ i, Before n Y R y i d' := by
  induction e generalizing d with
  | same => exact ⟨d,a⟩
  | @edge x y z w C h k l f g A p q s r u ih =>
    have b : ∀ i, Before n Y R z i d := by
      intro i
      by_cases v : i ∈ C
      · exact open_next p (a h).later v (u i v)
      exact (a i).sibling p v
    obtain ⟨d',g'⟩ := ih b
    refine ⟨d'+1,fun i => ?_⟩
    by_cases v : i ∈ C
    · obtain ⟨o,w₀,l₀⟩ := s.image
      have m := q.mirror
      have z₀ := m.closed p.closed
      refine ⟨?_,fun h => (h (u i v)).elim⟩
      rw [s.area v,s.root v,w₀]
      refine .next (p.regular s m) fun j j₀ => ?_
      rw [l₀.area j₀,l₀.names _ j₀,l₀.node _ ((z₀ (m.fixed j)).mpr j₀),closed_clan z₀ j₀]
      exact (g' j).loose
    have g₀ := (g' i).later
    constructor
    · rw [s.classes v,s.root_out v,s.names _ v];exact g₀.loose
    rw [s.classes v,s.root_out v,s.names _ v]
    exact g₀.still

theorem loose (e : Trip P Y R t c θ x L j₀ y M A) (a : Tier.Normal n Y All x) :
    ∃ d', ∀ i, Before n Y R y i d' := by
  induction e with
  | zero => exact ⟨0,fun i => incoming a R i 0⟩
  | align p q ih =>
    obtain ⟨d,w⟩ := ih
    exact reorient q w
  | shift p q ih =>
    obtain ⟨d,w⟩ := ih
    exact ⟨d+1,Patch.level q.motion w q.idle⟩

end Epoch

end
end FastLDMI.Gliding
