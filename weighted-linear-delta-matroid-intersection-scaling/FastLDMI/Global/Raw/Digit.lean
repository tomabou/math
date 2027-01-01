import FastLDMI.Global.Raw.Stage

/-! # Complete simulation up to the end of the digit -/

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


theorem header (s : safe x.raw) (p : ℕ) : G.header (lower out x) p = E.header x p := by
  unfold Engine.header Engine.classify
  rw [g.count s,g.data,g.n,g.cut]

theorem opening (s : safe x.raw) (a₀ : E.Opening x y a) :
    G.Opening (lower out x) (lower out y) a ∧ safe y.raw := by
  cases a₀ with
  | plain low reset =>
    obtain ⟨h,u⟩ := g.call reset
    rw [← g.header s]
    rw [← g.window s] at low
    exact ⟨.plain low h,u⟩
  | marked high reset watch =>
    obtain ⟨h,u⟩ := g.call watch
    rw [← g.header s]
    rw [← g.window s] at high
    exact ⟨.marked high (g.call reset).1 h,u⟩

theorem finish (a₀ : E.Finish r x y a) :
    G.Finish r (lower out x) (lower out y) a ∧ safe y.raw := by
  cases a₀ with
  | cut release =>
    obtain ⟨j,u⟩ := g.call release
    exact ⟨.cut j,u⟩
  | special release ind =>
    obtain ⟨j,u⟩ := g.individual ind
    exact ⟨.special (g.call release).1 j,u⟩

theorem epoch (s : safe x.raw) (a₀ : E.Epoch x y a) :
    G.Epoch (lower out x) (lower out y) a ∧ safe y.raw := by
  cases a₀ with
  | go openRun loop finish =>
    obtain ⟨h,t⟩ := g.opening s openRun
    have j := (g.loop t loop).1
    rw [← g.window s] at j
    obtain ⟨k,u⟩ := g.finish finish
    exact ⟨.go h j k,u⟩

theorem checks (s : safe x.raw) : G.checks (lower out x) = E.checks x := by
  unfold Engine.checks
  rw [g.count s]

theorem rounds (s : safe x.raw) (a₀ : E.Rounds x y a) :
    G.Rounds (lower out x) (lower out y) a ∧ safe y.raw := by
  induction a₀ with
  | done _ e =>
    rw [← g.checks s]
    rw [← g.count s] at e
    exact ⟨.done _ e,s⟩
  | more h a _ ih =>
    obtain ⟨j,u⟩ := g.epoch s a
    obtain ⟨q,t⟩ := ih u
    rw [← g.checks s]
    rw [← g.count s] at h
    exact ⟨.more h j q,t⟩

theorem digit (s : safe x.raw) (a₀ : E.Digit x y a) :
    G.Digit (lower out x) (lower out y) a ∧ safe y.raw := by
  cases a₀ with
  | go a b =>
    obtain ⟨j,u⟩ := g.align s a
    obtain ⟨q,t⟩ := g.rounds u b
    exact ⟨.go j q,t⟩

end Maps

end
end FastLDMI.Global.Raw
