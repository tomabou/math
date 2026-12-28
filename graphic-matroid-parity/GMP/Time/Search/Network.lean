import GMP.Time.Search.Priority

/-!
# Paths in a growing directed contact graph

Use completed paths only as witnesses. Every occurrence of an arc in a
path between old terminals must already have existed when the latter
terminal arrived. We verify this directly using the
orientations of the two sets of gates, allowing duplicate routes.
This formulation works on every prefix, even if later additions are not
known to the algorithm.
-/

namespace GMP.Search

open Position

/-- The terminal relations are partial, since not all positions are
present at a given prefix. Terminal paths have positive length. -/
structure Network (V : Type*) where
  arc : V → V → Prop
  source : Position → V → Prop
  sink : Position → V → Prop
  source_unique : ∀ {x z u}, source x u → source z u → x = z
  sink_unique : ∀ {y z v}, sink y v → sink z v → y = z
  noIncoming : ∀ {u v x}, source x v → ¬arc u v
  noOutgoing : ∀ {u v y}, sink y u → ¬arc u v
  disjoint : ∀ {u x y}, source x u → ¬sink y u

namespace Network

variable {V : Type*} (D : Network V)

/-- A source reaches a vertex. -/
inductive From (x : Position) : V → Prop
  | start {v} : D.source x v → From x v
  | step {u v} : From x u → D.arc u v → From x v

/-- A vertex can see a sink. -/
inductive To : V → Position → Prop
  | stop {v y} : D.sink y v → To v y
  | step {u v y} : D.arc u v → To v y → To u y

def Assigned (x y : Position) := ∃ u, D.From x u ∧ D.To u y

/-- Explicit paths record their arcs in order. -/
inductive Path : V → V → List (V × V) → Prop
  | nil {u} : Path u u []
  | cons {u v w es} : D.arc u v → Path v w es → Path u w ((u,v) :: es)

def Route (x y : Position) (es : List (V × V)) : Prop :=
  ∃ a b, D.source x a ∧ D.Path a b es ∧ D.sink y b

def Unique : Prop :=
  ∀ ⦃x y p q⦄, D.Route x y p → D.Route x y q → p = q

variable {D} {u v w : V} {x y : Position} {p q : List (V × V)}

theorem Path.append (a : D.Path u v p) (b : D.Path v w q) : D.Path u w (p ++ q) := by
  induction a with
  | nil => exact b
  | cons he _ ih => exact .cons he (ih b)

theorem From.path (a : D.From x v) : ∃ u p, D.source x u ∧ D.Path u v p := by
  induction a with
  | start h => exact ⟨_,[],h,.nil⟩
  | @step u v _ e ih =>
    obtain ⟨s,p,hs,hp⟩ := ih
    exact ⟨s,p ++ [(u,v)],hs,hp.append (.cons e .nil)⟩

theorem To.path (a : D.To u y) : ∃ v p, D.Path u v p ∧ D.sink y v := by
  induction a with
  | stop h => exact ⟨_,[],.nil,h⟩
  | @step u v y e _ ih =>
    obtain ⟨s,p,hp,hs⟩ := ih
    exact ⟨s,(u,v) :: p,.cons e hp,hs⟩

theorem To.prepend (a : D.To v y) (h : D.Path u v p) : D.To u y := by
  induction h with
  | nil => exact a
  | cons he _ ih => exact .step he (ih a)

theorem From.source (a : D.From x v) {z : Position} (h : D.source z v) : z = x := by
  cases a with
  | start hx => exact D.source_unique h hx
  | step _ he => exact (D.noIncoming h he).elim

theorem To.sink (a : D.To u y) {z : Position} (h : D.sink z u) : z = y := by
  cases a with
  | stop hy => exact D.sink_unique h hy
  | step he _ => exact (D.noOutgoing h he).elim

/-- A source makes the continuation of any path from a reachable
vertex to a given sink unique. -/
theorem Unique.continuation (one : D.Unique) (ha : D.From x u)
    (hp : D.Path u v p) (hv : D.sink y v)
    (hq : D.Path u w q) (hw : D.sink y w) : p = q := by
  obtain ⟨a,r,hs,hr⟩ := ha.path
  exact List.append_cancel_left (one (x := x) (y := y)
    ⟨a,v,hs,hr.append hp,hv⟩ ⟨a,w,hs,hr.append hq,hw⟩)

/-- Grow activating the low side of level i finishes before the
first high turn on day 2i+1. Within Grow the low key breaks ties. -/
def activation (y : Position) : Turn := toLex (2 * level y + 1, atSlot 0 0)

theorem activation_mono : Monotone activation := by
  intro y z hy
  have := level_mono hy
  exact Prod.Lex.toLex_le_toLex'.mpr
    ⟨show 2 * level y + 1 ≤ 2 * level z + 1 by omega, fun _ => le_rfl⟩

theorem activation_le_turn (hy : level y < level x) : activation y ≤ turn x y := by
  exact Prod.Lex.toLex_le_toLex'.mpr
    ⟨show 2 * level y + 1 ≤ level x + level y by omega, fun _ => Prod.Lex.toLex_le_toLex'.mpr ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩⟩

variable (D)

/-- Each edge is retained once born. The aging clause says an arc on a
terminal path was present by the later birth of its tail and final sink.
The ready clause expresses the no-past-contact invariant on terminals. -/
structure History where
  born : V → Turn
  inserted : V → V → Turn
  added : Position → Turn
  endpoints : ∀ {u v}, D.arc u v → max (born u) (born v) ≤ inserted u v
  source : ∀ {x u}, D.source x u → born u = added x
  sink : ∀ {y v}, D.sink y v → born v = added y
  arc_old : ∀ {x u v y}, D.From x u → D.arc u v → D.To v y →
    inserted u v ≤ max (born u) (added y)
  activation : ∀ {y v}, D.sink y v → added y ≤ Network.activation y
  ready : ∀ {x y}, D.Assigned x y → level y < level x → added x ≤ turn x y

namespace History

variable {D} (H : D.History)

theorem low_ready (hb : D.To v y) : H.added y ≤ Network.activation y := by
  obtain ⟨_,_,_,h⟩ := hb.path
  exact H.activation h

theorem vertex_ready (ha : D.From x u) (hb : D.To u y) (hy : level y < level x) :
    H.born u ≤ turn x y := by
  induction ha with
  | start h =>
    rw [H.source h]
    exact H.ready ⟨_,.start h,hb⟩ hy
  | step hx e ih =>
    exact (le_max_right _ _).trans ((H.endpoints e).trans
      ((H.arc_old hx e hb).trans (max_le (ih (.step e hb))
        ((H.low_ready hb).trans (activation_le_turn hy)))))

theorem arc_ready (ha : D.From x u) (e : D.arc u v) (hb : D.To v y)
    (hy : level y < level x) : H.inserted u v ≤ turn x y :=
  (H.arc_old ha e hb).trans (max_le (H.vertex_ready ha (.step e hb) hy)
    ((H.low_ready hb).trans (activation_le_turn hy)))

end History
end Network
end GMP.Search
