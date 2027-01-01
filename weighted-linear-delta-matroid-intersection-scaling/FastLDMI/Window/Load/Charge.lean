import FastLDMI.Window.Load.Tight

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Load
open Cruise SpanRun Ride Transit Signal
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open DTree (Index)
open Patch Foil Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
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

variable {N₁ : Polar.Change V K}
variable (w : Departure x t s P Y L D 1 c θ)
    (e : Quiet (stage P.mate x D 1))
    (p : Accounting E (display (stage P.mate x D 1) t)
      x (move P.mate x D 1) t F D a₁ y₀.doc)
    (k₂ : Open P Y R t (c-1) (θ-1) (move P.mate x D 1) N₁ D.mode y₀.doc.trace)
    (v₀ : ∀ i, y₁.doc.clerk.burst i = false)
    (j₁ : Journey P Y R t (c-1) (θ-1) (move P.mate x D 1) N₁ D.mode f l
      (Gain.full D) b d order y₀ y M y₁)

include w e j₁ v₀

theorem weak :
    clock (display y t) y t (Gain.full D) y₁.doc ≤ clock (display (stage P.mate x D 1) t)
      (move P.mate x D 1) t (Gain.full D) y₀.doc := by
  rw [← next_table w e]
  exact unchanged v₀ j₁

include p k₂

theorem charge :
    gauge (display y t) y t (Gain.full D) y₁.doc +
      (Alarm.passed (move P.mate x D 1) D.mode l).card ≤ gauge E x t F a₁ := by
  apply travel p _ (weak w e v₀ j₁)
  rw [j₁.trace]
  exact budget (paid j₁.plain.route _) ((interior k₂.force j₁.plain.route
    j₁.plain.trip.nonneg).trans (ordinary a₁.trace p.applied)) (collision _ w e p.applied _)

end Load

end
end FastLDMI.Gliding
