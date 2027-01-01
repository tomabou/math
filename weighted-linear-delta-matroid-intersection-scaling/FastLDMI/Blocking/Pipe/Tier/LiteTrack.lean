import FastLDMI.Blocking.Pipe.Tier.LiteCentral

/-! Permanent publication of every earlier ordinary name rules out screening a nonlocal mask. New names can be speculative and can even repeat. -/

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

variable [Fintype I] [Fintype X]

def Forward (c : Machine I X) (T : Finset I) (m : ActiveTape X I K) :=
  (T \ c.H).image c.ord ⊆ m.listed

theorem Forward.tie (q : Forward c T m) (a b : X) : Forward c T (Conveyor.tie m a b) := q

theorem Forward.write (q : Forward c T m) (a : X) (ls : List X) (x : I → K)
    (flag : Bool) : Forward c T (m.write a ls x flag) := by
  cases flag
  · exact q
  exact q.trans (subset_insert ..)

theorem Forward.admit (q : Forward c T m) (a : X) (x : I → K) :
    Forward c T (m.admit a x) := by
  rw [Tape.admit]
  split
  · exact q
  exact q 

theorem Forward.packet (q : Forward c T m) (l : Packet I X K) :
    Forward c T (l.start m) :=
  (q.admit l.a _).admit l.b _

theorem Forward.load (q : Forward c T m) (a b e : X) (ls : List X) :
    Forward c T (c.load m a b e ls) := by
  simp only [Machine.load]
  split <;> exact q.trans (subset_insert e _)

def Bounded (H : Finset I) : Face I X K → Prop
  | .root _ => True
  | .inner l _ => l.r ⊆ H

theorem Forward.bound (g : Scheme T c.H φ A) (q : Forward c T m)
    (u : Balanced T f) (h : c.proxy m (f.right c) = none) :
    Bounded c.H f := by
  cases f with
  | root => trivial
  | inner l a =>
    have t : Central T l := u
    have s := t.right t.early.1
    have e : l.j ∈ c.H := by
      by_contra e
      have b := q (mem_image_of_mem c.ord (mem_sdiff.mpr ⟨s,e⟩))
      exact find_empty h _ b rfl
    exact fun _ b => g.final _ e _ (t.right b) (t.early.2 _ b)

def Track (T H : Finset I) : TrailB I X K → Prop
  | .stop => True
  | .first f k _ h => Balanced T f ∧ k ∈ H ∧ Track T H h
  | .second f k _ U h => Balanced T f ∧ k ∈ H ∧ U ⊆ H ∧ Track T H h

structure Mobile (c : Machine I X) (T : Finset I) (A : I → I → K) (q : TaskB I X K) :
    Prop where
  scheme : Scheme T c.H q.φ A
  face : Balanced T q.face
  tail : Track T c.H q.tail

def Care (c : Machine I X) (T : Finset I) (A : I → I → K) : Cursor I X K → Prop
  | .idle φ m => Forward c T m ∧ Scheme T c.H φ A
  | .start q m | .flat q m _ _ | .walk q m _ _ _ _ _ | .pop q m _ _ _ =>
      Forward c T m ∧ Mobile c T A q
  | .read q m | .bottom q m => Forward c T m ∧ Mobile c T A q ∧ Bounded c.H q.face
  | .branch q m k => Forward c T m ∧ Mobile c T A q ∧ Bounded c.H q.face ∧ k ∈ c.H
  | .swallow q m _ U | .confirm q m U => Forward c T m ∧ Mobile c T A q ∧ U ⊆ c.H
  | .back φ m h U => Forward c T m ∧ Scheme T c.H φ A ∧ Track T c.H h ∧ U ⊆ c.H

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

