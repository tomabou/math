import FastLDMI.TS2.Rates.Request
import FastLDMI.TS2.Genuine.Request

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Plant

open Numeric.Dispatch Scaling Rates

/-- A full forest is used in the polynomially priced recursive problem.
The ordered small-star run consumes a single physical subtree. -/
structure Code where
  ordinary : ∀ (V K : Type) [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    (N a : ℕ), Local.Desk K → Axis V → (V ≃ Fin a) → Store V K →
      Pulse (Matrix V V K × (V → Finset V))
  weighted : ∀ (V K : Type) [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    (ι : V ≃ Fin (Fintype.card V)) (N a : ℕ), Local.Desk K → Tied.Process V K a

structure Code.Valid (p : Code) : Prop where
  ordinary : ∀ (V K : Type) [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    (N a E T : ℕ) (o : Local.Desk K), 0 < N → 0 < a → a ≤ 12*N →
      Budget o false N a E T → ∀ (d : Axis V) (ρ : V ≃ Fin a)
        {P : Input V K} {x : Store V K} {L : Matrix V V K},
        Alt P.mat → Honest P → Arbor.Forest P All x L →
        (p.ordinary V K N a o d ρ x).Ensures
          (fun r => ∃ X, Genuine.Open P All x.toBed L X ∧ r = (X.grade,X.output))
          (full N a a E T)
  det : ∀ (V K : Type) [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    (ι : V ≃ Fin (Fintype.card V)) (N a : ℕ) (o : Local.Desk K), Task.Deterministic (p.weighted V K ι N a o)
  weighted : ∀ (V K : Type) [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    (ι : V ≃ Fin (Fintype.card V)) (N a E T γ c : ℕ) (o : Local.Desk K), 0 < N → a ≤ Fintype.card V →
      Fintype.card V ≤ N → Budget o true N a E T → full N N a E T ≤ Tied.due N γ c a →
      Tied.Verified (p.weighted V K ι N a o) N γ c

def Built : Prop := ∃ p : Code, p.Valid

end Plant

end
end FastLDMI.TS2
