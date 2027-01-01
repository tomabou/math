import FastLDMI.Window.Load.Drop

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

def gauge (E : Data (H V) K) (x : Store V K) (t F : Finset V) (a₁ : Papers (H V) K) :=
  (pressure x a₁.trace).card + clock E x t F a₁ * Fintype.card V

theorem gauge_le (E : Data (H V) K) (x : Store V K) (t F : Finset V)
    (a₁ : Papers (H V) K) : gauge E x t F a₁ ≤ 131*(Fintype.card V)^2 :=
  (Nat.add_le_add (bound x a₁.trace)
    (Nat.mul_le_mul_right _ (clock_le E x t F a₁))).trans_eq (by ring)

theorem travel {a₃ : Papers (H V) K} {B₁ : Data (H V) K} (p : Accounting E E' x y t F D a₁ a₂)
    (h : (pressure z a₃.trace).card + κ ≤
      (pressure x a₁.trace).card + lostOn a₂.trace a₁.trace * Fintype.card V)
    (n : clock B₁ z t (Gain.full D) a₃ ≤ clock E' y t (Gain.full D) a₂) :
    gauge B₁ z t (Gain.full D) a₃ + κ ≤ gauge E x t F a₁ := by
  have u := p.tally
  have e := Nat.mul_le_mul_right (Fintype.card V)
    (show lostOn a₂.trace a₁.trace + clock B₁ z t (Gain.full D) a₃ ≤ clock E x t F a₁ by omega)
  rw [Nat.add_mul] at e
  unfold gauge;omega

theorem held (p : Accounting E E' x (move P.mate x D 1) t F D a₁ a₂) :
    gauge E' (move P.mate x D 1) t (Gain.full D) a₂ ≤ gauge E x t F a₁ := by
  have h := budget (B₀:=∅) (disjoint_empty_right _) (ordinary (mate:=P.mate) a₁.trace p.applied)
    (empty_subset _)
  simpa using travel (a₃:=a₂) (B₁:=E') p h le_rfl

theorem unchanged (none : ∀ i, y₁.doc.clerk.burst i = false)
    (p : Journey P Y R t c θ x L a f l F b d order y₀ y M y₁) :
    clock (display y t) y t F y₁.doc ≤ clock (display x t) x t F y₀.doc := by
  have n := p.plain.route.names
  have v : Bound.tickets (display y t) y₁.doc.trace =
      Bound.tickets (display x t) y₀.doc.trace := by
    have h : (display y t).hub = (display x t).hub := by simp [display,problem,n]
    simp only [Bound.tickets,p.trace,solid_eq n,Bound.roots,h]
  have e : (Bound.expired y₁.doc.clerk y₁.doc.trace).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i h
    have z := (mem_filter.mp h).2
    rw [none] at z;contradiction
  simp only [clock,tag,v,n,e,Bound.growth,tsub_self]
  omega

end Load

end
end FastLDMI.Gliding
