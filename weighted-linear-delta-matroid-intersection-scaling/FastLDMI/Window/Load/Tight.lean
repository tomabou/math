import FastLDMI.Window.Load.Gauge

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

def Tight (P : Tier.Book V K) (Y : Tier.Bin V K) (t : Finset V) (c θ : ℤ)
    (x : Store V K) (L : Polar.Change V K) (E : Data (H V) K) (a₁ : Papers (H V) K) :=
  E = display x t ∧ ∃ a, InForce x a t c a₁.trace ∧
    ∀ {s D}, Departure x t s P Y L D 1 c θ → Quiet (stage P.mate x D 1) → ¬ Regular x a D

theorem tight_end (h : Open P Y R t c θ x L a y₀.doc.trace)
    (w : Alarm.Stop x a y₀.doc.trace f u l) (p : l < u)
    (j : Journey P Y R t c θ x L a f l F b d order y₀ y M y₁) :
    Tight P Y t (c-l) (θ-l) y M (display y t) y₁.doc := by
  refine ⟨rfl,a,j.now.force,?_⟩
  intro s D e z₀ q
  have k₀ := Point.noExpiry h j.plain q z₀ w.pass.pins
  have k₁ := Point.noCollision h j.plain e q w.planned
  exact p.ne (w.halt k₁ k₀)

theorem Tight.recede (v : Axis V) (k : Tight P Y t c θ x L E a₁)
    (w : Departure x t s P Y L D 1 c θ)
    (p : Accounting E (display (stage P.mate x D 1) t)
      x (move P.mate x D 1) t F D a₁ a₂)
    (n : Quiet (stage P.mate x D 1) →
      InForce (move P.mate x D 1) D.mode t (c-1) a₂.trace) :
    clock (display (stage P.mate x D 1) t) (move P.mate x D 1) t (Gain.full D) a₂ <
      clock E x t F a₁ := by
  obtain ⟨rfl,a,h,y⟩ := k
  by_contra! k
  have g := unopened w v (p.steady k).2.1
  exact y w g (restored w h g p (n g) k)

end Load

end
end FastLDMI.Gliding
