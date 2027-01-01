import FastLDMI.Window.Transit.Plain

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

structure Interval (x : Store V K) (a : V → Star.Kind) (f : V → K) (l : ℤ) : Prop where
  timetabled : Schedule x.m a x.q f
  pins : Pins x a l
  nonneg : 0 ≤ l
  free : ∀ j : ℤ, 0 ≤ j → j < l → Cruise.event x a f j

theorem plain (u₂ : Open P Y R t c θ x L a z₁) (p : Interval x a f l) (h : l ≤ θ) :
    ∃ y M, Plain P Y R t c θ x L a f l y M := by
  suffices ∀ i : ℤ, 0 ≤ i → i ≤ l → ∃ y M, Plain P Y R t c θ x L a f i y M from
    this l p.nonneg le_rfl
  intro i v₁
  induction i,v₁ using Int.le_induction with
  | base => exact fun _ => ⟨_,_,first u₂ p.timetabled⟩
  | succ j b₀ ih =>
    intro p₀
    obtain ⟨y,M,g⟩ := ih (by omega)
    exact ⟨_,_,g.next u₂ (by omega) (p.free j b₀ (by omega)) (p.pins.lower p₀)⟩

variable [DecidableEq K]

structure Journey (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K) (a : V → Star.Kind)
    (f : V → K) (l : ℤ) (F : Finset V) (b d : ℕ) (order : List V) (y₀ : Cab V K)
    (y : Store V K) (M : Polar.Change V K) (y₁ : Cab V K) : Prop where
  plain : Plain P Y R t c θ x L a f l y M
  ready : Ready b Y R t order d y (display y t) F y₁
  trace : y₁.doc.trace = y₀.doc.trace
  now : Open P Y R t (c-l) (θ-l) y M a y₁.doc.trace
  turns : y₁.ledger.operator y.m = run x f l * y₀.ledger.operator x.m

theorem journey (v : Axis V) (u₀ : Axis (H V)) (κ : ℕ)
    (u₂ : Open P Y R t c θ x L a y₀.doc.trace)
    (p : Interval x a f l) (h : l ≤ θ)
    (j₁ : Ready b Y R t order d x (display x t) F y₀) (v₁ : ∀ i, i ∈ F ↔ a i = .full) :
    let k := Cargo.ship v u₀ P.mate t y₀ a f l
    ∃ y M, Journey P Y R t c θ x L a f l F b d order y₀ y M k.value ∧
    spent v.len b κ k.value = spent v.len b κ y₀ ∧
    k.cost + capital b (display y t) y t (c-l) k.value ≤
      1040*(v.len+1) + capital b (display x t) x t c y₀ := by
  obtain ⟨y,M,g⟩ := plain u₂ p h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Cargo.complete u₂.force g.route u₂.calm u₂.priced p.nonneg
    j₁ v₁ g.sailed v u₀ κ
  have b₁ := (Cargo.ship_ok v u₀ P.mate t j₁.top a f l).1
  refine ⟨y,M,⟨g,h₁,?_,?_,h₂⟩,h₃,h₄⟩
  · rw [b₁];rfl
  rw [b₁];exact g.now u₂

end Transit

end
end FastLDMI.Gliding
