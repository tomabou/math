import FastLDMI.Window.Cargo.Ship

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Transit
open Cruise SpanRun Ride Flight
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

/-- A paid ordinary step may be the full output of the scanner, or an
interior step whose clear contacts have been verified by an event queue. -/
structure Step (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop) (t : Finset V)
    (c θ : ℤ) (x : Store V K) (L : Polar.Change V K) (D : Decision V K) : Prop where
  motion : Tier.Move P Y x L D 1 θ
  valid : Motion.Plan x.m x.B t x.q c D
  proper : ProperMotion P x t D
  idle : ∀ i, ¬ R i → D.mode i = .off
  district : ∀ {I : Type} {σ : V → I}, LocalTo σ (tight x.q x.B) →
    (∀ i, σ (x.m i) = σ i) → Motion.Scope x.m σ t D
  /-- A step is backed either by its closed scan or by the ordered
  reachability trace retained throughout a price interval. -/
  source : (∃ s, Departure x t s P Y L D 1 c θ) ∨
    ∃ a z f, InForce x a t c z ∧ Calm x a ∧ Glide P Y t c θ x L a f ∧ D = cruise x.m a f

theorem actual (w : Departure x t s P Y L D 1 c θ)
    (y₁ : ProperMotion P x t D) (u₁ : ∀ i, ¬ R i → D.mode i = .off) :
    Step P Y R t c θ x L D := by
  refine ⟨w.motion,w.valid,y₁,u₁,?_,.inl ⟨s,w⟩⟩
  intro I σ h g
  rw [w.reads]
  exact w.valid.input.base.scope w.stopped w.scan h g

theorem virtual (w : InForce x a t c z₁) (c₀ : Calm x a) (p : Glide P Y t c θ x L a f)
    (y₁ : ∀ i, P.mate i = i → i ∉ t → a i = .off)
    (u₁ : ∀ i, ¬ R i → a i = .off) :
    Step P Y R t c θ x L (cruise x.m a f) :=
  ⟨p.motion,p.plan,y₁,u₁,fun h u => w.district h u f,.inr ⟨a,z₁,f,w,c₀,p,rfl⟩⟩

inductive Trip (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K) :
    ℤ → Store V K → Polar.Change V K → Matrix V V K → Prop
  | zero : Trip P Y R t c θ x L 0 x L 1
  | align {j y M A z B}
      (p : Trip P Y R t c θ x L j y M A)
      (q : Canopy.Reshape P Y R y z B) :
      Trip P Y R t c θ x L j z (Polar.basis B*M) (B*A)
  | shift {j y M A D}
      (p : Trip P Y R t c θ x L j y M A)
      (w : Step P Y R t (c-j) (θ-j) y M D) :
      Trip P Y R t c θ x L (j+1) (move P.mate y D 1)
        (Tier.moved P.mate y M D 1) (Tier.combined P.mate y D 1 * A)

end Transit

end
end FastLDMI.Gliding
