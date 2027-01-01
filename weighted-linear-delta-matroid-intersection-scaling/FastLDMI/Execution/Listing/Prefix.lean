import FastLDMI.Execution.Listing.Operand

/-! # Binding records the prefix once and passes its returned value onward -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Listing
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

def later {X : Type} : Command X → Command (Option X)
  | .unit e => .unit e
  | .feed x => .feed (some x)

def dispatch (p : Pulse U) (act : X → CallTree.Payment) : Option X → CallTree.Payment
  | none => ⟨_,p⟩
  | some x => act x

def prepend (l : Script X) : Script (Option X) :=
  .feed none :: .unit .store :: l.map later

theorem prepend_eq (p : Pulse U) (act : X → CallTree.Payment) (l : Script X) :
    project (dispatch p act) (prepend l) =
      Subcalls.eval p ++ units [.store] ++ project act l := by
  have h : observe (dispatch p act) ∘ later = observe act := by
    funext x; cases x <;> rfl
  simp only [project,prepend,List.map_cons,List.map_map,h]
  rfl

def bind (p : Pulse U) (k : Body A B) : Body A B where
  Arg := Option k.Arg
  act := dispatch p k.act
  run x y l := ∃ u, k.run x y u ∧ l = prepend u

theorem Covers.bind (p : Pulse U) {k : Body A B} {r : Routine A B} (h : Covers k r) :
    Covers (Listing.bind p k) (load p r) := by
  constructor
  · rintro x y l ⟨u,d,e⟩
    exact ⟨_,h.forward d,by rw [e];exact prepend_eq p k.act u⟩
  · rintro x y t ⟨u,d,e⟩
    obtain ⟨l,v,g⟩ := h.backward d
    refine ⟨prepend l,⟨l,v,rfl⟩,?_⟩
    change project (dispatch p k.act) (prepend l) = t
    rw [prepend_eq,g,e]
  · rintro x y z l s ⟨u,a,e⟩ ⟨v,b,f⟩
    obtain ⟨d,h⟩ := h.single a b
    exact ⟨d,by rw [e,f,h]⟩

end
end FastLDMI.Listing
