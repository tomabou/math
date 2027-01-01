import FastLDMI.Window.Transit.Begin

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

structure Open (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K)
    (a : V → Star.Kind) (z₁ : Trace (H V)) : Prop where
  available : Begin P Y t c θ x L
  force : InForce x a t c z₁
  proper : ∀ i, P.mate i = i → i ∉ t → a i = .off
  idle : ∀ i, ¬ R i → a i = .off
  calm : Calm x a

def run (x : Store V K) (f : V → K) (l : ℤ) :=
  (Carry.pending x.m (Cruise.through x.m x.q f l)).forward

structure Plain (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K)
    (a : V → Star.Kind) (f : V → K) (l : ℤ) (y : Store V K) (M : Polar.Change V K) : Prop where
  route : Route P Y t c θ x a f l y M
  sailed : y = sailing P.mate x a f l
  trip : Trip P Y R t c θ x L l y M (run x f l)

theorem Open.priced (u : Open P Y R t c θ x L a z₁) : Respects (-x.q) x.q x.B :=
  u.available.cache.allowed (Span.all _)

variable (u₂ : Open P Y R t c θ x L a z₁)
    (p : Plain P Y R t c θ x L a f l y M)
include u₂

theorem first (s₀ : Schedule x.m a x.q f) : Plain P Y R t c θ x L a f 0 x L := by
  refine ⟨Route.start u₂.available u₂.force.flow s₀,by rw [sailing,if_pos rfl],?_⟩
  rw [run,s₀.zero,Decision.forward,Carry.zero_mix,add_zero]
  exact .zero

include p

theorem Plain.now : Open P Y R t (c-l) (θ-l) y M a z₁ :=
  ⟨p.route.beginAt,u₂.force.later p.route (stable p.route u₂.calm u₂.priced),
    u₂.proper,u₂.idle,SpanRun.calm p.route u₂.calm u₂.priced p.trip.nonneg⟩

theorem Plain.next (u₁ : l < θ) (t₁ : Cruise.event x a f l) (w : Pins x a (l+1)) :
    let g := cruise y.m a (instant x.m x.q f l)
    Plain P Y R t c θ x L a f (l+1) (move P.mate y g 1) (Tier.moved P.mate y M g 1) := by
  have q := p.route.step u₁ t₁
  have k := (p.route.quiet u₂.available.cache p.sailed w).quiet q
  have t₀ := p.trip.shift (virtual (p.now u₂).force (p.now u₂).calm q u₂.proper u₂.idle)
  refine ⟨p.route.next u₁ t₁ k,p.route.advance u₂.available.cache p.sailed u₁ t₁ w p.trip.nonneg,?_⟩
  rw [k.combined] at t₀
  rw [run,p.route.chosen.sum p.route.flow,add_forward p.route.flow.fixed,
    ← (p.route.chosen.now l).forward]
  have h : cruise x.m a (instant x.m x.q f l) = cruise y.m a (instant x.m x.q f l) :=
    by rw [p.route.names]
  rw [h];exact t₀

end Transit

end
end FastLDMI.Gliding
