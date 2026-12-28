import GMP.Queries.Schedule.Parameters

/-!
# A mathematical description of a tour at any retained date

The picture is used only in invariants. The routine never receives
a function of all the rows. The admissible set for the starting
date may contain rows that have since been removed.
-/

namespace GMP.Queries.Schedule

open Levels Channels
open Epoch (Protocol)
open Anchor (Guide Item Tuple Entry Cuts Request Within tokens)
open Keys (Bit)

structure Picture (R V : Type) (v : Kind) where
  valid : V → ℕ → Item R → Prop
  label : V → ℕ → Item R → Tuple (v.d+1)
  cuts : V → ℕ → Cuts

variable {R V Z : Type} {v : Kind} {s : Frame} {L h a M j m t c : ℕ}
  {q : Picture R V v} {u : V} {P : Item R → Prop}

def Picture.seed (q : Picture R V v) (u : V) (t : ℕ) (r : Entry R v.d) :=
  q.valid u t r.2.1 ∧ r.2.2 = q.label u t r.2.1

def Picture.guide (q : Picture R V v) (s : Frame) (L j : ℕ) (date : V → ℕ)
    (u : V) : Guide R v.d :=
  let w := s.W v j
  let t := refDate v w (date u)
  ⟨s.C,L,s.H v w,s.K v,q.seed u t,q.cuts u t,fuel w (date u) (s.D v)⟩

def Ordered : (v : Kind) → Multiset (Entry R v.d) → Prop
  | .short,x => Anchor.Laminar x
  | .pair,_ => True
  | .upper,_ => True
  | .lower,_ => True

theorem order_space {x : Multiset (Entry R v.d)} (a : Ordered v x) :
    Anchor.Space (s.names v (s.W v j)) s.C L (s.H v (s.W v j)) (s.K v) x := by
  cases v
  · exact Anchor.Laminar.space a le_rfl
  · exact Anchor.space le_rfl
  · exact Anchor.space le_rfl
  · exact Anchor.space le_rfl

structure ViewAt (q : Picture R V v) (u : V) (t C L : ℕ) (P : Item R → Prop) : Prop where
  accept : ∀ x, P x → q.valid u t x
  bound : ∀ x, P x → x.1 < C ∧ Within (v.d+1) (q.label u t x) L
  order : ∀ x, (∀ i ∈ x, q.seed u t i) → Ordered v x

def Picture.items (q : Picture R V v) (u : V) (t c : ℕ) (x : R) :=
  tokens (v.d+1) (q.label u t (c,x))

theorem ViewAt.recall {date : V → ℕ} (r : Parameters s L h M a)
    (x : ViewAt q u (refDate v (s.W v j) (date u)) s.C L P) (c : ℕ) :
    Recall (q.guide s L j date u) P h c (q.items u (refDate v (s.W v j) (date u)) c) := by
  constructor
  · exact fun i _ ok => (x.bound _ ok).1.trans_le r.channels
  · intro i e ok
    rw [e.2]
    exact (x.bound _ ok).2
  · exact r.span
  · intro i e _ h'
    rw [e.2]
    unfold Picture.items
    rw [← h']

theorem ViewAt.accepted {date : V → ℕ} (r : Parameters s L h M a)
    (fit : m ≤ M)
    (x : ViewAt q u (refDate v (s.W v j) (date u)) s.C L P) :
    Supply.Admissible (s.layout v (s.W v j) m h).E (q.guide s L j date u) P
      (q.label u (refDate v (s.W v j) (date u))) :=
  ⟨r.space fit v j,r.positive v j,fun _ _ i ok => ⟨x.accept i ok,rfl⟩,x.bound,
    fun y hy => order_space (x.order y hy)⟩

end GMP.Queries.Schedule
