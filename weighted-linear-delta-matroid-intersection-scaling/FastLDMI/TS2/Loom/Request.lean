import FastLDMI.TS2.Physical.State
import FastLDMI.TS2.Ambient.Count

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Loom

open Physical Small Isle
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {P : Input V K} {L : Matrix V V K} {x : Bed V K}
    {C : Finset V} {h : V} {a : ℕ} {d : Fin a → V} {γ : V → Fin a}

structure Proposal (a : ℕ) where
  n : ℕ
  m : ℕ
  plan : Place a n m

def Verified (d : Fin a → V) (C : Finset V) (x : Bed V K) (h : V) (r : Proposal a) :=
  ∃ e : Fin r.n → V, Span (inside C) e ∧ Placement d e x h r.plan ∧
    Spoke.Top C x.m (e r.plan.heavy) ∧ r.m + (part C x.m (e r.plan.heavy)).card = C.card+1

structure Code where
  prepare : ∀ (V K : Type) [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    (a : ℕ), Ambient.Layout V → (Fin a → V) → (V → Fin a) → Finset V → Bed V K → V →
      Pulse (Option (Proposal a))

def Code.Valid (p : Code) : Prop :=
  ∀ (V K : Type) [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    (a : ℕ) (v : Ambient.Layout V) {d : Fin a → V} {γ : V → Fin a} {C : Finset V}
    {P : Input V K} {x : Bed V K} {L : Matrix V V K} {h : V},
    Function.LeftInverse γ d → (∀ i ∈ C, d (γ i) = i) →
    Surface P (inside C) x L → h ∈ C →
    (p.prepare V K a v d γ C x h).Ensures
      (fun r => ∃ y, r = some y ∧ Verified d C x h y) (3000*(Fintype.card V+1))

end Loom

end
end FastLDMI.TS2
