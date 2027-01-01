import FastLDMI.Global.Raw.Map

/-! # Transferring paid movement and comparison commands -/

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

namespace Maps
variable (g : Maps E G out safe)
include g


theorem ask (a₀ : E.Ask P b o x y d a) :
    G.Ask P b o (lower out x) (lower out y) d a ∧ safe y.raw := by
  cases a₀ with
  | @go _ h p run =>
    obtain ⟨e,s⟩ := g.call run
    rw [← g.answer h]
    exact ⟨.go e,s⟩

theorem up (a₀ : E.Up P b d x y a) :
    G.Up P b d (lower out x) (lower out y) a ∧ safe y.raw := by
  cases a₀ with
  | go run =>
    obtain ⟨e,s⟩ := g.call run
    exact ⟨.go e,s⟩

theorem trial (s : safe x.raw) (a₀ : E.Trial l P x y d a) :
    G.Trial l P (lower out x) (lower out y) d a ∧ safe y.raw := by
  cases a₀ with
  | unit _ top => exact ⟨.unit _ top,s⟩
  | small low cap test =>
    obtain ⟨g,t⟩ := g.ask test
    exact ⟨.small low cap g,t⟩
  | medium low cap prep test =>
    obtain ⟨h,t⟩ := g.ask test
    exact ⟨.medium low cap (g.call prep).1 h,t⟩

theorem common (s : safe x.raw) (a₀ : E.Common l P x y a) :
    G.Common l P (lower out x) (lower out y) a ∧ safe y.raw := by
  cases a₀ with
  | go test up norm =>
    obtain ⟨h,t⟩ := g.up up
    obtain ⟨j,u⟩ := g.align t norm
    exact ⟨.go (g.trial s test).1 h j,u⟩

theorem individual (a₀ : E.Individual P x y a) :
    G.Individual P (lower out x) (lower out y) a ∧ safe y.raw := by
  cases a₀ with
  | go test up max align =>
    obtain ⟨h,t⟩ := g.call max
    obtain ⟨j,u⟩ := g.align t align
    exact ⟨.go (g.ask test).1 (g.up up).1 h j,u⟩

theorem search (a₀ : E.Search l x y a) :
    G.Search l (lower out x) (lower out y) a ∧ safe y.raw := by
  cases a₀ with
  | go run norm =>
    obtain ⟨e,t⟩ := g.call run
    obtain ⟨h,s⟩ := g.align t norm
    exact ⟨.go e h,s⟩

end Maps

end
end FastLDMI.Global.Raw
