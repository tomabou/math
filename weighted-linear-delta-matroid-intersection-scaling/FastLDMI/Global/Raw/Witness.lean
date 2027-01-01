import FastLDMI.Global.Raw.Digit

/-! # Witnesses used only to justify the simulation -/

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


/-- This predicate is not tested by the program. It marks nodes in a
proof of existence of an execution. -/
def Guard (E : Engine t m I K X) (x : X) := ∃ B, E.views.ok B x

def restrict (E : Engine t m I K X) : Engine t m I K X :=
  { E with op := fun i y p => E.op i y p ∧ Guard E y }

theorem single (d : Numeric.Deterministic E.op) : Numeric.Deterministic (restrict E).op :=
  fun a b => d a.1 b.1

theorem forget (E : Engine t m I K X) :
    Maps (restrict E) E id (Guard E) where
  call a := ⟨a.1,a.2⟩
  live _ := rfl
  answer _ := rfl
  sizes _ := rfl
  data := rfl
  n := rfl
  cut := rfl

variable [Fintype I] [DecidableEq I] [Field K]
    {A : Mat (Axes (Fin t) I) K} {cost : I → ℤ}

theorem dims (d : E.Dimensions) : (restrict E).Dimensions :=
  ⟨d.four,d.layout,d.positive,d.terms,d.storage,d.pairs,d.cover,d.square⟩

theorem restore (d : (restrict E).Good x A cost) : E.Good x A cost :=
  ⟨d.stored,d.valid⟩

theorem restore_norm (d : (restrict E).Normal x A cost) : E.Normal x A cost :=
  ⟨restore d.toGood,d.positive,d.reduced⟩

end
end FastLDMI.Global.Raw
