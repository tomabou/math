import FastLDMI.Global.Logger.Main

/-! # Comparing a proof-carrying state with the physical state -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Raw
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {t m i n u p k j D N U Q f α β γ x₁ x₂ : ℕ}
    {I K X Y : Type} {E : Engine t m I K X} {G : Engine t m I K Y}
    {out : X → Y} {safe : X → Prop}
    {x y z v : Node t m X} {B : HeapTree t m} {h : X} {c a : Clock}
    {w : Window} {r : Route m} {b : Bool} {o : Option ℕ}
    {P : Numeric.Mask m} {d : Fin m → ℕ} {l : Zone} {cmd : Request (Fin t) (Fin m)}


def lower (out : X → Y) (x : Node t m X) : Node t m Y := ⟨x.tree,out x.raw⟩

/-- A command simulation carries the exact clock, never merely a bound.
Only the live bits and the two scalar answer arrays cross from the store
to the numerical interpreter. -/
structure Maps (E : Engine t m I K X) (G : Engine t m I K Y)
    (out : X → Y) (safe : X → Prop) : Prop where
  call : ∀ {x : Node t m X} {q h p}, E.call x q h p →
    G.call (lower out x) q (out h) p ∧ safe h
  live : ∀ {x : Node t m X}, safe x.raw → G.live (lower out x) = E.live x
  answer : ∀ x, G.views.answer (out x) = E.views.answer x
  sizes : ∀ x, G.views.size (out x) = E.views.size x
  data : G.data = E.data
  n : G.n = E.n
  cut : G.Q = E.Q

namespace Maps
variable (g : Maps E G out safe)
include g

theorem count (s : safe x.raw) : G.count (lower out x) = E.count x := by
  unfold Engine.count
  rw [g.live s]

theorem normalize (s : safe x.raw) : G.normalize (lower out x) = E.normalize x := by
  unfold Engine.normalize
  rw [g.live s]
  rfl

theorem pick (s : safe x.raw) : G.select (lower out x) = E.select x := by
  unfold Engine.select
  rw [g.live s,g.data]
  simp only [lower,g.sizes]

theorem next (s : safe x.raw) (d : safe y.raw) :
    G.next w (lower out x) (lower out y) = E.next w x y := by
  simp only [Engine.next,Engine.staying,g.count s,g.count d,g.data]

theorem window (s : safe x.raw) : G.window (lower out x) = E.window x := by
  unfold Engine.window Engine.classify
  rw [g.count s,g.n,g.data,g.cut]

theorem align (s : safe x.raw) (a₀ : E.Align x y a) :
    G.Align (lower out x) (lower out y) a ∧ safe y.raw := by
  cases a₀ with
  | @go h p run =>
    obtain ⟨e,b⟩ := g.call run
    rw [← g.normalize s] at e
    have t : G.alignClock (lower out x) p = E.alignClock x p := by
      unfold Engine.alignClock
      rw [g.normalize s]
    rw [← t]
    have r := Engine.Align.go e
    rw [g.normalize s] at r
    exact ⟨r,b⟩

end Maps

end
end FastLDMI.Global.Raw
