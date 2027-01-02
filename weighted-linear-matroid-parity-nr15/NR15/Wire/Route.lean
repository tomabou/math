import NR15.Wire.Section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {e : Meter F X} {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}


theorem fixed_load (sens : Sensor F X) :
    Fixed F (fun a : Card F X P × ℕ => load sens a.1 a.2) := by
  unfold load Robot.loc Pass.pack
  simp only [Front.robot,Back.robot,Stack.repr]
  circuit

def Routed (sys : Net F S g) (k : ℕ) (sens : Sensor F X) (core : Kernel F P)
    (c : Card F X P) (d : ℕ) (slack : 0 < ε) :=
  ∀ i < 8, Socket sys (k+i) (router sens core d slack) (load sens c i)

theorem Routed.block
    (v : Routed sys k sens core (card J front table driver) d slack) :
    Block sys k sens core driver J front table d slack := by
  have h (i) (x : i < 8) := v i x
  simp only [router,load_eq,inputAt] at h
  exact ⟨(h 0 (by decide)).left.left,
    ⟨(h 1 (by decide)).right.left,(h 2 (by decide)).right.right⟩,
    (h 3 (by decide)).left.right,
    ⟨(h 4 (by decide)).right.left,(h 5 (by decide)).right.right⟩,
    ⟨(h 6 (by decide)).right.left,(h 7 (by decide)).right.right⟩⟩

end Wire
end NR15.WP
