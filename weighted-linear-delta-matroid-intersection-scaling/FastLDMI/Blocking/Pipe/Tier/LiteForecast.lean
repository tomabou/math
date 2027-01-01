import FastLDMI.Blocking.Pipe.Tier.LiteGuard

/-! All provisional classes remain unions of complete fibers. The two local probes emit only indices of the current slab. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable {sl : Lane I K} {r : ContextA I K} {s : Front I X K}
    {w : Zone I X K} {m : ActiveTape X I K} {p : TaskB I X K}
    {f : Face I X K} {h : TrailB I X K} {tk : Chit I X K} {z : Shipment I X K}
    {v : Cursor I X K} {l : Packet I X K}

def Admissible {I P Q R : Type} (accept : P → Prop) (offer : Q → Prop)
    (safe : R → Prop) : Act I P Q R → Prop
  | .need f => ∀ x, accept x → safe (f x)
  | .give e s => safe s ∧ ∀ y ∈ e.message, offer y

theorem causal {I P Q R : Type} {p : Driver I P Q R}
    {a : P → Prop} {b : Q → Prop} {d : R → Prop}
    (h : ∀ s, d s → Admissible a b d (p s)) : Causal p a b d :=
  by
    constructor
    · intro s f u e;have g := h s u;rw [e] at g;exact g
    intro s x t u e;have g := h s u;rw [e] at g;exact g

theorem local_ink (H : Finset I) (φ : I → I) (g : Local H tk) :
    ∀ y ∈ (ink (toll φ) tk).message, Local H y := by
  intro y h
  cases h;exact g

theorem forecast [Fintype I] (A B : I → I → K) (T : Finset I) (c : Machine I X) :
    Causal (inspect B T c) Any (Local c.H) (Accurate T c.H A) := by
  apply causal
  intro s u
  cases s with
  | idle => exact fun _ _ => u
  | notify =>
    rw [inspect]
    split <;> exact ⟨u,local_ink _ _ trivial⟩
  | root =>
    rw [inspect]
    split
    · exact ⟨⟨u,.empty,trivial⟩,local_ink _ _ trivial⟩
    next k h =>
      have m := probe_here h
      exact ⟨⟨u,.start ..,m⟩,local_ink _ _ m⟩
  | look =>
    obtain ⟨g,p,v⟩ := u
    rw [inspect]
    split
    · exact ⟨⟨g,p.seats,v⟩,local_ink _ _ trivial⟩
    next k h =>
      have m := probe_here h
      exact ⟨⟨g,p.first ..,m,p,v⟩,local_ink _ _ m⟩
  | back φ z U h =>
    obtain ⟨g,l,v⟩ := u
    cases h with
    | stop => exact ⟨g.merge l,by simp [pause]⟩
    | root => exact ⟨⟨g,⟨.empty,l⟩,trivial⟩,by simp [pause]⟩
    | left =>
      obtain ⟨_,a,b⟩ := v
      exact ⟨⟨g,a.second l ..,a,b⟩,by simp [pause]⟩
    | right =>
      obtain ⟨a,b⟩ := v
      exact ⟨⟨g,a.seats.union l,b⟩,by simp [pause]⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

