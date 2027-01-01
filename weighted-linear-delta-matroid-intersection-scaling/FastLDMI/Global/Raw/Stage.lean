import FastLDMI.Global.Raw.Trial

/-! # The route and both clocks are preserved by a simulation -/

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


theorem selection (s : safe x.raw) (p : ℕ) :
    G.selectionClock (lower out x) p = E.selectionClock x p := by
  unfold Engine.selectionClock
  rw [g.pick s]

theorem pick_run (a₀ : E.Pick l x y r a) :
    G.Pick l (lower out x) (lower out y) r a ∧ safe y.raw := by
  cases a₀ with
  | @special v p q tag =>
    obtain ⟨h,t⟩ := g.call q
    have eq := g.pick (x:=⟨x.tree,v⟩) t
    rw [← eq] at tag
    rw [← eq,← g.selection (x:=⟨x.tree,v⟩) t]
    exact ⟨.special h tag,t⟩
  | @common v _ _ _ q tag run =>
    obtain ⟨h,t⟩ := g.call q
    have eq := g.pick (x:=⟨x.tree,v⟩) t
    obtain ⟨j,u⟩ := g.common t run
    rw [← eq] at tag j
    rw [← g.selection (x:=⟨x.tree,v⟩) t]
    exact ⟨.common h tag j,u⟩

theorem after {k : Choice} (s : safe x.raw) (a₀ : E.After l x k y r a) :
    G.After l (lower out x) k (lower out y) r a ∧ safe y.raw := by
  cases a₀ with
  | cut => exact ⟨.cut,s⟩
  | retry => exact ⟨.retry,s⟩
  | choose run =>
    obtain ⟨j,u⟩ := g.pick_run run
    exact ⟨.choose j,u⟩

theorem stage (s : safe x.raw) (a₀ : E.Stage w x y r a) :
    G.Stage w (lower out x) (lower out y) r a ∧ safe y.raw := by
  cases a₀ with
  | go a b =>
    obtain ⟨j,u⟩ := g.search a
    obtain ⟨q,t⟩ := g.after u b
    rw [← g.next s u] at q ⊢
    exact ⟨.go j q,t⟩

theorem loop (s : safe x.raw) (a₀ : E.Loop w x y r a) :
    G.Loop w (lower out x) (lower out y) r a ∧ safe y.raw := by
  induction a₀ with
  | stop a b =>
    obtain ⟨j,u⟩ := g.stage s a
    exact ⟨.stop j b,u⟩
  | next a _ ih =>
    obtain ⟨j,u⟩ := g.stage s a
    obtain ⟨q,t⟩ := ih u
    exact ⟨.next j q,t⟩

end Maps

end
end FastLDMI.Global.Raw
