import FastLDMI.Scan.Facts
import FastLDMI.Star.Frame

/-!
# State of the deterministic first-contact scan

The source has rank one. Other directions are indexed by their leading
coordinate. Rank zero means not confirmed. A group is named by its
passive coordinate, and its parent is the first direction touching that
coordinate. That first direction is also recorded on inactive axes.

A candidate is corrected against its own parent before scanning the
other directions. A merge discards this temporary candidate. There
are only linearly many merges, so a complete rescan then is affordable.
-/
open LDMI Matrix
open scoped Matrix
namespace FastLDMI.Scan
open Star

structure State (V K : Type) where
  tag : V → V
  kind : V → Kind
  stamp : V → ℕ
  side : V → V
  coeff : V → K
  seen : V → Bool
  first : V → Option V
  last : ℕ

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  (D : Data V K) (s : State V K)

def col (i b : V) (r : K) : V → K := unitVec K i - r • unitVec K b

omit [DecidableEq V] in
def initial [DecidableEq K] : State V K where
  tag := D.hub
  kind := fun _ => .off
  stamp := fun _ => 0
  side := id
  coeff := fun _ => 0
  seen i := decide (D.c i ≠ 0)
  first := fun _ => none
  last := 1

namespace State
def rank : Option V → ℕ
  | none => 1
  | some i => s.stamp i

def known (a : Option V) := 0 < s.rank a
def mode (i : V) := s.kind (s.tag i)
def active (i : V) := s.mode i ≠ .off
def parent (i : V) := s.first (s.tag i)
def born (i : V) := s.rank (s.parent i)

def vector (i : V) := col i (s.side i) (s.coeff i)

def row : Option V → V → K
  | none => D.c
  | some i => D.B *ᵥ s.vector i

def outside (i : V) : Option V → Prop
  | none => True
  | some j => s.tag j ≠ s.tag i

def free (D : Data V K) (i : V) : Prop :=
  (s.mode i = .pin ∧ D.hub i = i) ∨ (s.mode i = .full ∧ s.tag i ≠ i)

def starts (i : V) : Prop := s.mode i = .off ∧ s.seen i = true
def waits (D : Data V K) (i : V) : Prop := s.stamp i = 0 ∧ s.free D i

def ratio (i : V) := s.row D (s.parent i) i / s.row D (s.parent i) (s.tag i)
def trial (i : V) := col i (s.tag i) (s.ratio D i)
def hit (i : V) (a : Option V) := s.row D a ⬝ᵥ s.trial D i

def clash (i : V) (a : Option V) := s.known a ∧ s.outside i a ∧ s.hit D i a ≠ 0
def earliest (i : V) (a : Option V) :=
  s.clash D i a ∧ ∀ b, s.clash D i b → s.rank a ≤ s.rank b

def wake (D : Data V K) (i : V) : State V K :=
  let h := D.hub i
  let b := if s.seen h then h else i
  { s with
    tag := fun j => if D.hub j = h then b else s.tag j
    kind := fun j => if j = b then (if s.seen h then .full else .pin) else s.kind j }

def join (fromKey toKey : V) : State V K :=
  { s with
    tag := fun j => if s.tag j = fromKey then toKey else s.tag j
    kind := fun j => if j = toKey then .full else s.kind j }

def commit [DecidableEq K] (D : Data V K) (i : V) : State V K :=
  let fresh := fun j => decide ((D.B *ᵥ s.trial D i) j ≠ 0)
  { s with
    stamp := fun j => if j = i then s.last+1 else s.stamp j
    side := fun j => if j = i then s.tag i else s.side j
    coeff := fun j => if j = i then s.ratio D i else s.coeff j
    seen := fun j => s.seen j || fresh j
    first := fun j => if s.seen j || !fresh j then s.first j else some i
    last := s.last+1 }

def todo := (Finset.univ : Finset V).filter (fun i => s.stamp i = 0)
def asleep := (Finset.univ : Finset V).filter (fun i => s.mode i = .off)
def groups := (Finset.univ : Finset V).image s.tag
def fuel := s.todo.card + s.asleep.card + s.groups.card

end State
end FastLDMI.Scan
