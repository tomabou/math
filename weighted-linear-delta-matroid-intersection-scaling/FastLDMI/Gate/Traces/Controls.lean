import FastLDMI.Gate.Traces.Code

/-! # Only the selected branch contributes events -/
open Matrix LDMI
namespace FastLDMI.Gate.Traces
open Global Global.Finder Polar Bundle Arms Arbor Small Redo
open Platter.Concrete (Settings)
open Gate.View (Flow)
noncomputable section
set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 380000
set_option linter.unusedSectionVars false

variable {V K A B : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {d : Settings V K}

namespace Code

def lead (p : Code d A) (c : Control) (flow : Flow A)
    (law : flow.run = Flow.shift c.ticks p.flow.run) : Code d A where
  flow := flow
  emits v l := ∃ q, p.emits v q ∧ l = .control c :: q
  sound := by
    rintro v _ ⟨q,e,rfl⟩
    obtain ⟨r,u⟩ := p.sound e
    rw [law,bill_cons]
    exact ⟨⟨_,r,rfl⟩,u.cons _⟩
  full := by
    intro v t h
    rw [law] at h
    obtain ⟨k,r,_⟩ := h
    obtain ⟨q,e⟩ := p.full r
    exact ⟨_,q,e,rfl⟩
  det := by
    rintro v _ w _ ⟨q,e,rfl⟩ ⟨r,u,rfl⟩
    obtain ⟨rfl,rfl⟩ := p.det e u
    exact ⟨rfl,rfl⟩

def test (b : Bool) (l r : Unit → Code d A) : Code d A :=
  lead (if b then l () else r ()) (.test b)
    (Flow.test b (fun x => (l x).flow) (fun x => (r x).flow)) (by cases b <;> rfl)

def inspect (l : List A) (nil : Unit → Code d B)
    (cons : A → List A → Code d B) : Code d B :=
  lead (match l with | [] => nil () | i::is => cons i is)
    (match l with | [] => .empty | _::_ => .cons)
    (Flow.inspect l (fun x => (nil x).flow) (fun i is => (cons i is).flow))
      (by cases l <;> rfl)

end Code

end
end FastLDMI.Gate.Traces
