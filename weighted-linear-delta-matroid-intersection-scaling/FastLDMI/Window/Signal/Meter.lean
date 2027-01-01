import FastLDMI.Window.Signal.Reckon

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Signal
open Cruise SpanRun Ride Flight Transit
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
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

open Bound Cost

/-- Positive credit pays for additions, displacements and new full arms.
Open records are debited only once per actual affected root. -/
def tag (E : Data (H V) K) (x : Store V K) (t : Finset V) (a : Papers (H V) K) :=
  tickets E a.trace + 11*(expired a.clerk a.trace).card + 2*growth E (display x t)

def clock (E : Data (H V) K) (x : Store V K) (t F : Finset V) (a : Papers (H V) K) :=
  tag E x t a + 20*(3*Fintype.card V - Gain.mass (Fintype.card V) F x.m)

theorem clock_le (E : Data (H V) K) (x : Store V K) (t F : Finset V)
    (a : Papers (H V) K) : clock E x t F a ≤ 130*Fintype.card V := by
  have u : roots E ≤ Fintype.card (H V) := card_le_univ _
  have v : roots (display x t) ≤ Fintype.card (H V) := card_le_univ _
  have j := card_le_univ (expired a.clerk a.trace)
  have z : Fintype.card (H V) = Fintype.card V + Fintype.card V := by simp [H]
  simp only [clock,tag,tickets,Bound.growth]
  omega

def lostOn (z z₁ : Trace (H V)) := (live z \ live z₁).card
def gained (E E' : Data (H V) K) (z z₁ : Trace (H V)) :=
  (solid E' z₁ \ solid E z).card

structure Accounting (E E' : Data (H V) K) (x y : Store V K) (t F : Finset V)
    (D : Decision V K) (a₁ a₂ : Papers (H V) K) : Prop where
  applied : Lowering x D a₂.trace
  growing : solid E a₁.trace ⊆ solid E' a₂.trace
  tally : lostOn a₂.trace a₁.trace + lostOn a₁.trace a₂.trace +
    gained E E' a₁.trace a₂.trace + Gain.events x y D +
    clock E' y t (Gain.full D) a₂ ≤ clock E x t F a₁

end Signal

end
end FastLDMI.Gliding
