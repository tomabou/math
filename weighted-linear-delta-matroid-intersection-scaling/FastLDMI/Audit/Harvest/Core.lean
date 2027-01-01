import FastLDMI.Execution.Steps.Events
import FastLDMI.Pulse.Index

/-!
# Scalar replay of the forest export handler

The executable component of a replay is an evaluation. A pulse appears
only as the specification of the return and of the number of events.
The list of labels is an observation, never a runtime argument.

At a binding, the local receiving a value can be a field of the
destination record. Thus, for instance, when forming a triple from
three local handles, the three stores occur at the preceding binds.
Selecting the resulting header has no traversal. The calls to
`reference` in the concrete handler below are loads of existing
scalars, tags, fields or headers. Literals are distinguished.
-/

namespace FastLDMI.Audit.HarvestTrace
open Steps
noncomputable section

structure Replay {A : Type} (p : Pulse A) where
  act : Evaluation A
  ok : act.Emits p.val p.time

variable {A B C : Type}

def reference (x : A) : Replay (Pulse.ref x) :=
  ⟨⟨x,[.load]⟩,rfl,rfl⟩

def literal (x : A) : Replay (Pulse.ref x) :=
  ⟨⟨x,[.literal]⟩,rfl,rfl⟩

def retag (x : A) : Replay (Pulse.ref x) :=
  ⟨⟨x,[.tag]⟩,rfl,rfl⟩

def link {p : Pulse A} {f : A → Pulse B} (u : Replay p) (v : ∀ a, Replay (f a)) :
    Replay (p >>= f) :=
  ⟨⟨(v u.act.value).act.value,u.act.events ++ [.store] ++ (v u.act.value).act.events⟩,
    by
      constructor
      · exact (v _).ok.1.trans (congrArg (fun a => (f a).val) u.ok.1)
      · have t := (v u.act.value).ok.2.trans (congrArg (fun a => (f a).time) u.ok.1)
        simp only [u.ok.2,t,List.length_append,List.length_cons,List.length_nil,
          Pulse.bind_time]⟩

def verified {P : A → Prop} {p : Pulse A} {h : P p.val} {f : ∀ a, P a → Pulse B}
    (u : Replay p) (v : ∀ a e, Replay (f a e)) : Replay (Pulse.verified p h f) := by
  rcases u with ⟨⟨a,s⟩,ok⟩
  change a = p.val ∧ s.length = p.time at ok
  obtain ⟨rfl,e⟩ := ok
  refine ⟨⟨(v p.val h).act.value,s ++ [.store] ++ (v p.val h).act.events⟩,
    (v p.val h).ok.1,?_⟩
  simp only [List.length_append,List.length_cons,List.length_nil,e,(v p.val h).ok.2,
    Pulse.verified_time]

def pair (x : A) (y : B) : Replay (Pulse.join x y) :=
  ⟨⟨(x,y),[.load,.load,.store,.store]⟩,rfl,rfl⟩

def first (x : A × B) : Replay (Pulse.fst x) :=
  ⟨⟨x.1,[.load,.fetch]⟩,rfl,rfl⟩

def second (x : A × B) : Replay (Pulse.snd x) :=
  ⟨⟨x.2,[.load,.fetch]⟩,rfl,rfl⟩

def prepend (x : A) (l : List A) : Replay (Pulse.cons x l) :=
  ⟨⟨x::l,[.load,.load,.allocate,.store,.store]⟩,rfl,rfl⟩

end
end FastLDMI.Audit.HarvestTrace
